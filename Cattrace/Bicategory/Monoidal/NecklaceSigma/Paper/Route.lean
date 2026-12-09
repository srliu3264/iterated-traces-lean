import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.Spelling
import Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence

/-!
# The core-instance encoding kit, layer R: routes and the A3 corollary (node `lem_necklace_sigma_core_instance_kit`)

A ROUTE between two spellings is a sequence of Σ-steps (a swap window of the carrier at an admissible position, its cell the
core's landed Σ-cell), same-order casts (the cores' `eqToHom` segments, absorbed into the next window by `transportOfEq`), and an
END that may re-spell: the carrier's `GalleryEval.nil sp sp' h` (the orders are propositionally equal: both routes of a core end
at the same word, typed by two different swap chains). `route_coherence` is `sigma_gallery_coherence` applied; `core_eq_of_routes`
is the reusable A3 clause every core closes with. Written against G2's nil-set Formal (`GalleryEval.nil sp sp' (h : ℓ = ℓ')`,
`Spelling.eval_eq_of_order_eq`); contract kit/INTERFACE.md v4.1 + V4_2_NOTES item 3.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- A route from the spelling `sp` to the spelling `sp'`: Σ-steps, same-order casts, and the re-spelling end. The end carries the
order equality `hℓ` (closed, `by decide`) AND the 1-cell equality `h` (from `Spelling.ofPaper_eval` on both sides), so that
`Route.eval` needs no postponed proof and the carrier's `GalleryEval.nil` gets what it asks for. -/
inductive Route (I : Interp r B) : {ℓ ℓ' : Order n} → Spelling I ℓ → Spelling I ℓ' → Type (max u v w)
  | nil {ℓ ℓ' : Order n} (sp : Spelling I ℓ) (sp' : Spelling I ℓ') (hℓ : ℓ = ℓ') (h : sp.eval = sp'.eval) : Route I sp sp'
  | sigma {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} (i : Pos n) (hi : Admissible r ℓ i)
      {sp₁ : Spelling I (swapPos ℓ i)} (W : SwapWindow sp i sp₁) {θ : sp.eval ⟶ sp₁.eval} (hθ : θ = swapCellSp W)
      (R : Route I sp₁ sp') : Route I sp sp'
  | cast {ℓ ℓ' : Order n} {sp sq : Spelling I ℓ} {sp' : Spelling I ℓ'} (h : sp.eval = sq.eval) (R : Route I sq sp') : Route I sp sp'

/-- The 2-cell of a route: its Σ-cells and casts composed. -/
def Route.eval {I : Interp r B} : ∀ {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'}, Route I sp sp' → (sp.eval ⟶ sp'.eval)
  | _, _, _, _, .nil _ _ _ h => eqToHom h
  | _, _, _, _, .sigma _ _ _ (θ := θ) _ R => θ ≫ R.eval
  | _, _, _, _, .cast h R => eqToHom h ≫ R.eval

/-- The gallery of a route: its positions in order. -/
def Route.gallery {I : Interp r B} : ∀ {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'}, Route I sp sp' → Gallery n
  | _, _, _, _, .nil _ _ _ _ => []
  | _, _, _, _, .sigma i _ _ _ R => i :: R.gallery
  | _, _, _, _, .cast _ R => R.gallery

@[simp] theorem Route.eval_nil {I : Interp r B} {ℓ ℓ' : Order n} (sp : Spelling I ℓ) (sp' : Spelling I ℓ') (hℓ : ℓ = ℓ')
    (h : sp.eval = sp'.eval) : (Route.nil sp sp' hℓ h).eval = eqToHom h := rfl
@[simp] theorem Route.eval_sigma {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} (i : Pos n)
    (hi : Admissible r ℓ i) {sp₁ : Spelling I (swapPos ℓ i)} (W : SwapWindow sp i sp₁) {θ : sp.eval ⟶ sp₁.eval} (hθ : θ = swapCellSp W)
    (R : Route I sp₁ sp') : (Route.sigma i hi W hθ R).eval = θ ≫ R.eval := rfl
@[simp] theorem Route.eval_cast {I : Interp r B} {ℓ ℓ' : Order n} {sp sq : Spelling I ℓ} {sp' : Spelling I ℓ'} (h : sp.eval = sq.eval)
    (R : Route I sq sp') : (Route.cast h R).eval = eqToHom h ≫ R.eval := rfl

/-- The gallery evaluation of a route, with an accumulated same-order cast `h` in front: a cast is absorbed into the next window
by `SwapWindow.transportOfEq`, or into the end. -/
def Route.toGalleryEvalAux {I : Interp r B} : ∀ {ℓ ℓ' : Order n} {sp sq : Spelling I ℓ} {sp' : Spelling I ℓ'} (_h : sp.eval = sq.eval)
    (R : Route I sq sp'), GalleryEval sp R.gallery sp'
  | _, _, sp, _, _, _, .nil _ sp' hℓ _ => .nil sp sp' hℓ
  | _, _, sp, _, _, h, .sigma i hi W _ R => .cons i hi (W.transportOfEq sp _ h rfl) (Route.toGalleryEvalAux rfl R)
  | _, _, _, _, _, h, .cast h' R => Route.toGalleryEvalAux (h.trans h') R

/-- The gallery evaluation of a route. -/
def Route.toGalleryEval {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} (R : Route I sp sp') :
    GalleryEval sp R.gallery sp' := Route.toGalleryEvalAux rfl R

theorem Route.toGalleryEvalAux_eval {I : Interp r B} : ∀ {ℓ ℓ' : Order n} {sp sq : Spelling I ℓ} {sp' : Spelling I ℓ'}
    (h : sp.eval = sq.eval) (R : Route I sq sp'), (Route.toGalleryEvalAux h R).eval = eqToHom h ≫ R.eval
  | _, _, _, _, _, h, .nil _ _ _ _ => by
    rw [Route.toGalleryEvalAux]
    simp only [GalleryEval.eval, Route.eval_nil, eqToHom_trans]
  | _, _, _, _, _, h, .sigma i hi W hθ R => by
    rw [Route.toGalleryEvalAux]
    simp only [GalleryEval.eval, Route.eval_sigma, swapCellSp_transportOfEq, Route.toGalleryEvalAux_eval rfl R, eqToHom_refl,
      Category.comp_id, Category.id_comp, Category.assoc, hθ]
  | _, _, _, _, _, h, .cast h' R =>
    (Route.toGalleryEvalAux_eval (h.trans h') R).trans (by rw [Route.eval_cast, ← Category.assoc, eqToHom_trans])

/-- A route evaluates as its gallery evaluation. -/
theorem Route.eval_toGalleryEval {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} (R : Route I sp sp') :
    R.toGalleryEval.eval = R.eval := by
  rw [Route.toGalleryEval, Route.toGalleryEvalAux_eval, eqToHom_refl, Category.id_comp]

/-- THE A3 CLAUSE, reusable: two routes between the same two spellings have the same 2-cell (`sigma_gallery_coherence`). -/
theorem route_coherence {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} (R R' : Route I sp sp') :
    R.eval = R'.eval := by
  rw [← Route.eval_toGalleryEval R, ← Route.eval_toGalleryEval R']
  exact sigma_gallery_coherence _ _

/-- A core closes with it: its two sides, each the 2-cell of a route between the start and end spellings up to the casts of its
boundary words, are equal. -/
theorem core_eq_of_routes {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'}
    {u v : tensorStrands I.obj r.wordIn ⟶ tensorStrands I.obj r.wordOut} (lhs rhs : u ⟶ v) (R R' : Route I sp sp')
    (h₀ : u = sp.eval) (h₁ : v = sp'.eval)
    (hL : lhs = eqToHom h₀ ≫ R.eval ≫ eqToHom h₁.symm) (hR : rhs = eqToHom h₀ ≫ R'.eval ≫ eqToHom h₁.symm) : lhs = rhs := by
  rw [hL, hR, route_coherence R R']

/-- `core_eq_of_routes` with the boundary OBJECTS cast as well (the core's words live on `paperObj`, the spellings on
`tensorStrands`): the routes' 2-cells whiskered by the object casts. -/
theorem core_eq_of_routes' {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} {X Y : B}
    (hX : X = tensorStrands I.obj r.wordIn) (hY : Y = tensorStrands I.obj r.wordOut) {u v : X ⟶ Y} (lhs rhs : u ⟶ v)
    (R R' : Route I sp sp') (h₀ : u = eqToHom hX ≫ sp.eval ≫ eqToHom hY.symm) (h₁ : v = eqToHom hX ≫ sp'.eval ≫ eqToHom hY.symm)
    (hL : lhs = eqToHom h₀ ≫ (eqToHom hX ◁ (R.eval ▷ eqToHom hY.symm)) ≫ eqToHom h₁.symm)
    (hR : rhs = eqToHom h₀ ≫ (eqToHom hX ◁ (R'.eval ▷ eqToHom hY.symm)) ≫ eqToHom h₁.symm) : lhs = rhs := by
  rw [hL, hR, route_coherence R R']

/-- **The A3 clause in `HEq` form** (V4_2_NOTES item 29): a core's two sides live on the paper words' 1-cells, the routes' 2-cells on the
spellings'; each side heterogeneously equal to its route's 2-cell, the sides are equal. -/
theorem core_eq_of_routes_heq {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} {X Y : B} {u v : X ⟶ Y}
    (lhs rhs : u ⟶ v) (R R' : Route I sp sp') (hL : HEq lhs R.eval) (hR : HEq rhs R'.eval) : lhs = rhs :=
  eq_of_heq (hL.trans ((heq_of_eq (route_coherence R R')).trans hR.symm))

/-- A Σ step of a route from a kit step: the window and the carrier's own cell (`Sigma.ofKit` of INTERFACE §W in `HEq` form: the core's
cell is related to `R.eval` by `HEq`, outside the route). -/
abbrev Route.sigmaOfKit {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} (i : Pos n) (hi : Admissible r ℓ i)
    {sp₁ : Spelling I (swapPos ℓ i)} (W : SwapWindow sp i sp₁) (R : Route I sp₁ sp') : Route I sp sp' :=
  Route.sigma i hi W rfl R

@[simp] theorem Route.eval_sigmaOfKit {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {sp' : Spelling I ℓ'} (i : Pos n)
    (hi : Admissible r ℓ i) {sp₁ : Spelling I (swapPos ℓ i)} (W : SwapWindow sp i sp₁) (R : Route I sp₁ sp') :
    (Route.sigmaOfKit i hi W R).eval = swapCellSp W ≫ R.eval := rfl

/-- Routes compose: the first route's end is absorbed as a cast (its order equality is substituted). -/
def Route.append {I : Interp r B} : ∀ {ℓ ℓ₁ ℓ' : Order n} {sp : Spelling I ℓ} {sq : Spelling I ℓ₁} {sp' : Spelling I ℓ'},
    Route I sp sq → Route I sq sp' → Route I sp sp'
  | _, _, _, _, _, _, .nil _ _ hℓ h, R₂ => by subst hℓ; exact .cast h R₂
  | _, _, _, _, _, _, .sigma i hi W hθ R₁, R₂ => .sigma i hi W hθ (R₁.append R₂)
  | _, _, _, _, _, _, .cast h R₁, R₂ => .cast h (R₁.append R₂)

theorem Route.eval_append {I : Interp r B} : ∀ {ℓ ℓ₁ ℓ' : Order n} {sp : Spelling I ℓ} {sq : Spelling I ℓ₁} {sp' : Spelling I ℓ'}
    (R₁ : Route I sp sq) (R₂ : Route I sq sp'), (R₁.append R₂).eval = R₁.eval ≫ R₂.eval
  | _, _, _, _, _, _, .nil _ _ hℓ h, R₂ => by subst hℓ; rfl
  | _, _, _, _, _, _, .sigma i hi W hθ R₁, R₂ => by
    rw [Route.append, Route.eval_sigma, Route.eval_sigma, Route.eval_append, Category.assoc]
  | _, _, _, _, _, _, .cast h R₁, R₂ => by rw [Route.append, Route.eval_cast, Route.eval_cast, Route.eval_append, Category.assoc]

/-- The closing segment of a core's route (V4_2_NOTES item 3): the route's last word, typed by the swap chain, re-spelled at the core's
end order `ℓ₁`: `hℓ` by `decide`, `he` from `Spelling.ofPaper_eval` on both sides. -/
abbrev Route.endAt {I : Interp r B} {ℓ ℓ₁ : Order n} (sp : Spelling I ℓ) (sp₁ : Spelling I ℓ₁) (hℓ : ℓ = ℓ₁) (he : sp.eval = sp₁.eval) :
    Route I sp sp₁ := Route.nil sp sp₁ hℓ he

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
