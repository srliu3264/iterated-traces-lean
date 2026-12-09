import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.SigmaStd
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.SigmaNest
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TransportBraidCell

/-!
# The core-instance encoding kit, layer W (module 4c): the per-kind lemmas (W4) — WORK IN PROGRESS, text only (G4 cone 23:35Z–green)

Each landed Σ brick, in the shape the cores land it, is the window cell of its step: stated as `HEq` (V4_2_NOTES item 29), no object cast
in a statement. First the blockInterchange kind at the standard layout. Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### HEq bookkeeping of the strict structure: casts, associators and object-cast whiskers vanish under `HEq`.
The congruences are the library's (`heq_comp_congr`, `heq_whiskerLeft_congr`, `heq_whiskerRight_congr`, `CastConj.of_heq`,
`heq_tensorHom_id_congr`, `heq_id_tensorHom_congr` — NecklaceSigma/HEqTransport; `tbc_heq_tensorHom` — SlotUnitForms/TransportBraidCell; `heq_of_castConj` — SinkSlide; `heq_of_eq_conj` —
SlotUnitForms/XiRebrConjCastIc). -/

/-- Conjugation by casts in one hom-category is invisible to `HEq` (Mathlib's `conj_eqToHom_iff_heq`). -/
theorem heq_eqToHom_conj_cells {X Y : B} {u v u' v' : X ⟶ Y} (p : u' = u) (q : v = v') (θ : u ⟶ v) :
    HEq (eqToHom p ≫ θ ≫ eqToHom q) θ := by
  subst p q
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Cast 2-cells between heterogeneously equal 1-cells agree. -/
theorem heq_eqToHom_cells {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {u v : X ⟶ Y} {u' v' : X' ⟶ Y'} (hu : HEq u u') (hv : HEq v v')
    (p : u = v) (p' : u' = v') : HEq (eqToHom p) (eqToHom p') := by
  subst hX hY
  obtain rfl := eq_of_heq hu; obtain rfl := eq_of_heq hv
  rfl

/-- An object cast whiskered on the left of a 2-cell does not change it (the strict unitors are casts). -/
theorem heq_eqToHom_whiskerLeft_cells {X Y Z : B} (h : X = Y) {u v : Y ⟶ Z} (θ : u ⟶ v) : HEq (eqToHom h ◁ θ) θ := by
  subst h
  simp only [eqToHom_refl, Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  exact heq_eqToHom_conj_cells _ _ θ

/-- A 2-cell between two object casts (the shape of `SwapWindow.cellAt` and of `standardSwap`'s middle) is itself under `HEq`. The
one-sided right strip is the same fact as G1 RS's `Cattrace.RSCore.rs_heq_whiskerRight_eqToHom` (StraighteningCore, RS/Core/Ins.lean) in
the core layer; the kit states the two-sided form it uses. -/
theorem heq_eqToHom_whisker_cells {X Y Z W : B} (h₁ : X = Y) (h₂ : Z = W) {u v : Y ⟶ Z} (θ : u ⟶ v) :
    HEq (eqToHom h₁ ◁ (θ ▷ eqToHom h₂)) θ := by
  subst h₁ h₂
  simp only [eqToHom_refl, Bicategory.whiskerRight_id, Bicategory.whiskerLeft_comp, Bicategory.id_whiskerLeft,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]
  exact heq_eqToHom_conj_cells _ _ θ

/-- A 1-cell conjugated by casts in the strict bicategory is heterogeneously equal to the 1-cell (the library's `heq_of_eq_conj` with
the casts in the kit's orientation). -/
theorem heq_of_eq_conj_hom {X Y X' Y' : B} (hX : X' = X) (hY : Y = Y') {u : X ⟶ Y} {u' : X' ⟶ Y'}
    (h : u' = eqToHom hX ≫ u ≫ eqToHom hY) : HEq u u' := by
  subst hX hY
  rw [h, eqToHom_refl, eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

/-- The strict associators around a 2-cell are invisible to `HEq`. -/
theorem heq_assoc_conj_cells {X Y Z W Y' Z' : B} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {f' : X ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ W}
    (θ : (f ≫ g) ≫ h ⟶ (f' ≫ g') ≫ h') : HEq ((α_ f g h).inv ≫ θ ≫ (α_ f' g' h').hom) θ := by
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom]
  exact heq_eqToHom_conj_cells _ _ θ

/-- `(f ≫ g) ◁ θ` is `f ◁ (g ◁ θ)` under `HEq`. -/
theorem heq_comp_whiskerLeft_cells {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z) {u v : Z ⟶ W} (θ : u ⟶ v) :
    HEq ((f ≫ g) ◁ θ) (f ◁ (g ◁ θ)) := by
  simp only [Bicategory.comp_whiskerLeft, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  exact heq_eqToHom_conj_cells _ _ _

/-- `θ ▷ (g ≫ h)` is `(θ ▷ g) ▷ h` under `HEq`. -/
theorem heq_whiskerRight_comp_cells {X Y Z W : B} {u v : X ⟶ Y} (θ : u ⟶ v) (g : Y ⟶ Z) (h : Z ⟶ W) :
    HEq (θ ▷ (g ≫ h)) ((θ ▷ g) ▷ h) := by
  simp only [Bicategory.whiskerRight_comp, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  exact heq_eqToHom_conj_cells _ _ _

/-- `(f ◁ θ) ▷ h` is `f ◁ (θ ▷ h)` under `HEq`. -/
theorem heq_whisker_assoc_cells {X Y Z W : B} (f : X ⟶ Y) {u v : Y ⟶ Z} (θ : u ⟶ v) (h : Z ⟶ W) :
    HEq ((f ◁ θ) ▷ h) (f ◁ (θ ▷ h)) := by
  simp only [Bicategory.whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  exact heq_eqToHom_conj_cells _ _ _

/-- A cast 1-cell in front of (behind) a heterogeneously equal 1-cell. -/
theorem heq_eqToHom_comp_hom {X X' Y X₀ Y₀ : B} (hX : X = X₀) (hY : Y = Y₀) (h : X' = X₀) {u : X ⟶ Y} {u' : X₀ ⟶ Y₀} (hu : HEq u u') :
    HEq u (eqToHom h ≫ u') := by
  subst hX hY h; cases eq_of_heq hu; rw [eqToHom_refl, Bicategory.Strict.id_comp]

theorem heq_comp_eqToHom_hom {X Y Y' X₀ Y₀ : B} (hX : X = X₀) (hY : Y = Y₀) (h : Y₀ = Y') {u : X ⟶ Y} {u' : X₀ ⟶ Y₀} (hu : HEq u u') :
    HEq u (u' ≫ eqToHom h) := by
  subst hX hY h; cases eq_of_heq hu; rw [eqToHom_refl, Bicategory.Strict.comp_id]

/-- `HEq` congruence for `(blockInterchange f g).inv`. -/
theorem blockInterchange_inv_congr_heq {X X₀ X' X₀' Y Y₀ Y' Y₀' : B} (hX : X = X₀) (hX' : X' = X₀') (hY : Y = Y₀) (hY' : Y' = Y₀')
    {f : X ⟶ X'} {f₀ : X₀ ⟶ X₀'} {g : Y ⟶ Y'} {g₀ : Y₀ ⟶ Y₀'} (hf : HEq f f₀) (hg : HEq g g₀) :
    HEq (blockInterchange f g).inv (blockInterchange f₀ g₀).inv := by
  subst hX hX' hY hY'; cases eq_of_heq hf; cases eq_of_heq hg; rfl

/-- The gap form with no gap is the `placedCell`. -/
theorem gapForm_nil (obj : Strand m → B) {ins outs : List (Strand m)} (c : paperObj obj ins ⟶ paperObj obj outs) (ρ₀ : List (Strand m)) :
    gapForm obj [] c ρ₀ = placedCell obj c ρ₀ := by
  show 𝟙 _ ≫ placedCell obj c ρ₀ ≫ 𝟙 _ = placedCell obj c ρ₀
  rw [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

/-- **The emitter's `hg`**: a letter at depth 0 (no strand below, `l.lower = []`) is the carrier's `placed` of its event on its upper strands,
under `HEq` (`Letter.eval_eq_gapForm`, `gapForm_nil`, `placed_toInterp`). -/
theorem Letter.heq_placed_of_lower_nil {J : PaperInterp r B} {e : Ev n} {σ τ : List (Strand m)}
    (l : Letter J.obj (r.inputs e) (r.outputs e) (J.pcell e) σ τ) (hl : l.lower = []) : HEq l.eval (placed J.toInterp e l.upper) := by
  have h₀ : HEq (gapForm J.obj l.lower (J.pcell e) l.upper) l.eval := heq_of_eq_conj_hom _ _ (Letter.eval_eq_gapForm l)
  have h₁ : HEq (gapForm J.obj l.lower (J.pcell e) l.upper) (gapForm J.obj [] (J.pcell e) l.upper) :=
    congr_arg_heq (fun L => gapForm J.obj L (J.pcell e) l.upper) hl
  rw [placed_toInterp, ← gapForm_nil]
  exact h₀.symm.trans h₁

/-- A paper word's 1-cell is its spelling's 1-cell under `HEq` (`Spelling.ofPaper_eval`): the boundary of a core's side against its route's. -/
theorem Spelling.ofPaper_heq {J : PaperInterp r B} {ℓ : Order n} (w : PWord J r.wordIn r.wordOut) (h : w.events = orderList ℓ)
    (hn : ∀ s ∈ w.stacks, List.Nodup s) : HEq w.eval (Spelling.ofPaper w h hn).eval :=
  heq_of_eq_conj_hom (paperObj_eq_tensorStrands J.obj _).symm (paperObj_eq_tensorStrands J.obj _) (Spelling.ofPaper_eval w h hn)

/-- **W5, the route-level assembly**: two consecutive step cells of a core's side, each `HEq` to its route cell, compose to `HEq` composites;
the boundaries are the words' 1-cells against their spellings' (`Spelling.ofPaper_heq`). The core's side is typed on `w.eval`s (its text
equations applied), the route's on `(Spelling.ofPaper w h hn).eval`s. -/
theorem heq_vcomp_words {J : PaperInterp r B} {ℓ₁ ℓ₂ ℓ₃ : Order n} {w₁ w₂ w₃ : PWord J r.wordIn r.wordOut}
    {h₁ : w₁.events = orderList ℓ₁} {hn₁ : ∀ s ∈ w₁.stacks, List.Nodup s} {h₂ : w₂.events = orderList ℓ₂} {hn₂ : ∀ s ∈ w₂.stacks, List.Nodup s}
    {h₃ : w₃.events = orderList ℓ₃} {hn₃ : ∀ s ∈ w₃.stacks, List.Nodup s}
    {θ₁ : w₁.eval ⟶ w₂.eval} {θ₂ : w₂.eval ⟶ w₃.eval}
    {θ₁' : (Spelling.ofPaper w₁ h₁ hn₁).eval ⟶ (Spelling.ofPaper w₂ h₂ hn₂).eval}
    {θ₂' : (Spelling.ofPaper w₂ h₂ hn₂).eval ⟶ (Spelling.ofPaper w₃ h₃ hn₃).eval}
    (e₁ : HEq θ₁ θ₁') (e₂ : HEq θ₂ θ₂') : HEq (θ₁ ≫ θ₂) (θ₁' ≫ θ₂') :=
  Cattrace.heq_vcomp (paperObj_eq_tensorStrands J.obj _) (paperObj_eq_tensorStrands J.obj _) (Spelling.ofPaper_heq w₁ h₁ hn₁)
    (Spelling.ofPaper_heq w₂ h₂ hn₂) (Spelling.ofPaper_heq w₃ h₃ hn₃) e₁ e₂

/-- **W5, a cast segment**: a core's cast between two words' 1-cells against the route's `Route.cast` (`eqToHom` between the spellings'). -/
theorem heq_cast_words {J : PaperInterp r B} {ℓ₁ ℓ₂ : Order n} {w₁ w₂ : PWord J r.wordIn r.wordOut}
    (h₁ : w₁.events = orderList ℓ₁) (hn₁ : ∀ s ∈ w₁.stacks, List.Nodup s) (h₂ : w₂.events = orderList ℓ₂) (hn₂ : ∀ s ∈ w₂.stacks, List.Nodup s)
    (t : w₁.eval = w₂.eval) (t' : (Spelling.ofPaper w₁ h₁ hn₁).eval = (Spelling.ofPaper w₂ h₂ hn₂).eval) :
    HEq (eqToHom t) (eqToHom t') :=
  heq_eqToHom_cells (paperObj_eq_tensorStrands J.obj _) (paperObj_eq_tensorStrands J.obj _) (Spelling.ofPaper_heq w₁ h₁ hn₁)
    (Spelling.ofPaper_heq w₂ h₂ hn₂) t t'

/-- **Σ-std in `HEq` form**: the window cell of a Σ step is `((toChain p).eval ≫ β) ◁ (standardSwap ▷ (β' ≫ (toChain q).eval))` for ANY braid
words `β`, `β'` onto and from the standard layout (`Window.ofWords_cellAt_castConj` at the trivial object casts). -/
theorem swapCellSp_ofWords_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₁) (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₁ ω)
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₂) (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hα : α.Perm (windowIn (r := r) e₁ e₂ ρ)) (hω : ω.Perm (windowOut (r := r) e₁ e₂ ρ))
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    {β : tensorStrands J.toInterp.obj α ⟶ tensorStrands J.toInterp.obj (windowIn (r := r) e₁ e₂ ρ)} (hβ : IsBraidWord J.toInterp.obj β)
    {β' : tensorStrands J.toInterp.obj (windowOut (r := r) e₁ e₂ ρ) ⟶ tensorStrands J.toInterp.obj ω} (hβ' : IsBraidWord J.toInterp.obj β') :
    HEq (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂))
      ((((PWord.toChain p).eval ≫ β) ◁ (standardSwap J.toInterp e₁ e₂ ρ ▷ (β' ≫ (PWord.toChain q).eval)))) := by
  have h₀ := heq_of_castConj (Window.ofWords_cellAt_castConj p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂
    rfl rfl hβ hβ')
  unfold SwapWindow.cellAt at h₀
  exact (heq_eqToHom_whisker_cells rfl rfl _).symm.trans (h₀.trans (heq_eqToHom_whisker_cells rfl rfl _))

/-! ### The blockInterchange kind at the standard layout (`.inv`: the lower letter first in the route-source word) -/

/-- **blockInterchange, standard layout, `.inv`.** The route-source word is `p ++ [l₁, l₂] ++ q` with the LOWER letter `l₁` first
(the box `c₁` on the strand `x`, the upper letter `g` under it), the target word `p ++ [l₂', l₁'] ++ q` with the upper letter first; no
strand below the pair, no gap (`hs : α = windowIn e₁ e₂ ρ`,
`ht : ω = windowOut e₁ e₂ ρ`): the core's step `p.eval ◁ ((α_).inv ≫ ((blockInterchange c₁ g).inv ▷ q.eval) ≫ (α_).hom)` is the window cell.
`hc`/`hg` tie the two cells to the carrier's: `hc := heq_of_eq_conj_hom _ _ rfl` (`toInterp.cell` is `pcell` between the paper/strand casts),
`hg := Letter.heq_placed_of_lower_nil l₂⁰ rfl` for the upper letter at depth 0. The letters' evals
never enter: the window is built from the carrier's cells, so the equation holds for any letters of the right types (the core's step cell
is compared with the window cell under `HEq`, not with the words' 1-cells). -/
theorem blockInterchange_inv_std_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n} {x x' r₁ r' : Strand m}
    {ρ₁ ρ' : List (Strand m)} (p : PWord J r.wordIn (x :: r₁ :: ρ₁))
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) (x :: r₁ :: ρ₁) (x' :: r₁ :: ρ₁))
    (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) (x' :: r₁ :: ρ₁) (x' :: r' :: ρ'))
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) (x :: r₁ :: ρ₁) (x :: r' :: ρ'))
    (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) (x :: r' :: ρ') (x' :: r' :: ρ'))
    (q : PWord J (x' :: r' :: ρ') r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hs : x :: r₁ :: ρ₁ = windowIn (r := r) e₁ e₂ ρ) (ht : x' :: r' :: ρ' = windowOut (r := r) e₁ e₂ ρ)
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    (c₁ : J.obj x ⟶ J.obj x') (g : paperObj J.obj (r₁ :: ρ₁) ⟶ paperObj J.obj (r' :: ρ'))
    (hx : r.inputs e₁ = [x]) (hx' : r.outputs e₁ = [x'])
    (hc : HEq c₁ (J.toInterp.cell e₁)) (hg : HEq g (placed J.toInterp e₂ ρ)) :
    HEq (p.eval ◁ ((α_ _ _ _).inv ≫ ((blockInterchange c₁ g).inv ▷ q.eval) ≫ (α_ _ _ _).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ (hs ▸ List.Perm.refl _) (ht ▸ List.Perm.refl _) hin hout
        disj₁ disj₂)) := by
  -- PROOF PLAN (V4_2_NOTES item 30; compiles after the nil build): (A) `swapCellSp_ofWords_heq` with the cast braid words
  -- `β := eqToHom (congrArg tS hs)`, `β' := eqToHom (congrArg tS ht.symm)` (`IsBraidWord.cast`); (B) `standardSwap` unfolds to
  -- `eqToHom ≫ (eqToHom ◁ ((blockInterchange (cell e₁) (placed e₂ ρ)).inv ▷ eqToHom)) ≫ eqToHom`: `heq_eqToHom_conj_cells`,
  -- `heq_eqToHom_whiskerLeft_cells`, `heq_whiskerRight_eqToHom_cells`; (C) `blockInterchange_inv_congr_heq` with `hc`, `hg` and the
  -- object equalities from `hx hx' hs`; (D) the strict associators by `heq_assoc_conj_cells`, the prefix/suffix by `heq_of_eq_conj`
  -- (XiRebrConjCastIc) on `PWord.toChain_eval`, assembled by `heq_whiskerLeft_congr`/`heq_whiskerRight_congr` (HEqTransport) with the
  -- boundary 1-cells by `heq_comp_congr`, `heq_tensorHom_id_congr`, `heq_id_tensorHom_congr`.
  have hW := swapCellSp_ofWords_heq p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ (hs ▸ List.Perm.refl _) (ht ▸ List.Perm.refl _) hin hout
    disj₁ disj₂ (IsBraidWord.cast J.toInterp.obj hs) (IsBraidWord.cast J.toInterp.obj ht.symm)
  refine HEq.trans ?_ hW.symm
  -- the object equalities: paper objects vs strand objects, the box footprint, the standard layout
  have hXin : paperObj J.obj r.wordIn = tensorStrands J.toInterp.obj r.wordIn := paperObj_eq_tensorStrands J.obj _
  have hXout : paperObj J.obj r.wordOut = tensorStrands J.toInterp.obj r.wordOut := paperObj_eq_tensorStrands J.obj _
  have hα : paperObj J.obj (x :: r₁ :: ρ₁) = tensorStrands J.toInterp.obj (windowIn (r := r) e₁ e₂ ρ) :=
    (paperObj_eq_tensorStrands J.obj _).trans (congrArg _ hs)
  have hω : paperObj J.obj (x' :: r' :: ρ') = tensorStrands J.toInterp.obj (windowOut (r := r) e₁ e₂ ρ) :=
    (paperObj_eq_tensorStrands J.obj _).trans (congrArg _ ht)
  have hx₀ : J.obj x = tensorStrands J.toInterp.obj (r.inputs e₁) := by rw [hx]; exact paperObj_eq_tensorStrands J.obj [x]
  have hx₀' : J.obj x' = tensorStrands J.toInterp.obj (r.outputs e₁) := by rw [hx']; exact paperObj_eq_tensorStrands J.obj [x']
  have hins : r.inputs e₂ ++ ρ = r₁ :: ρ₁ := by
    have := hs; unfold windowIn at this; rw [hx] at this; exact (List.cons.inj this).2.symm
  have houts : r.outputs e₂ ++ ρ = r' :: ρ' := by
    have := ht; unfold windowOut at this; rw [hx'] at this; exact (List.cons.inj this).2.symm
  have hY : paperObj J.obj (r₁ :: ρ₁) = tensorStrands J.toInterp.obj (r.inputs e₂ ++ ρ) := by
    rw [hins]; exact paperObj_eq_tensorStrands J.obj _
  have hY' : paperObj J.obj (r' :: ρ') = tensorStrands J.toInterp.obj (r.outputs e₂ ++ ρ) := by
    rw [houts]; exact paperObj_eq_tensorStrands J.obj _
  -- (C) the brick is the standard swap's middle
  have hbrick : HEq (blockInterchange c₁ g).inv (blockInterchange (J.toInterp.cell e₁) (placed J.toInterp e₂ ρ)).inv :=
    blockInterchange_inv_congr_heq hx₀ hx₀' hY hY' hc hg
  -- (B) the standard swap is its middle under `HEq`
  have hstd : HEq (blockInterchange (J.toInterp.cell e₁) (placed J.toInterp e₂ ρ)).inv (standardSwap J.toInterp e₁ e₂ ρ) := by
    unfold standardSwap
    exact ((heq_eqToHom_conj_cells _ _ _).trans (heq_eqToHom_whisker_cells _ _ _)).symm
  -- (D) the prefix, the suffix and the two boundary 1-cells
  have hP₀ : HEq p.eval (PWord.toChain p).eval :=
    heq_of_eq_conj_hom (paperObj_eq_tensorStrands J.obj _).symm (paperObj_eq_tensorStrands J.obj _) (PWord.toChain_eval p)
  have hQ₀ : HEq q.eval (PWord.toChain q).eval :=
    heq_of_eq_conj_hom (paperObj_eq_tensorStrands J.obj _).symm (paperObj_eq_tensorStrands J.obj _) (PWord.toChain_eval q)
  have hP : HEq p.eval ((PWord.toChain p).eval ≫ eqToHom (congrArg (tensorStrands J.toInterp.obj) hs)) :=
    heq_comp_eqToHom_hom hXin (paperObj_eq_tensorStrands J.obj _) _ hP₀
  have hQ : HEq q.eval (eqToHom (congrArg (tensorStrands J.toInterp.obj) ht.symm) ≫ (PWord.toChain q).eval) :=
    heq_eqToHom_comp_hom (paperObj_eq_tensorStrands J.obj _) hXout _ hQ₀
  -- the boundary 1-cells of the brick against `windowFirst`/`windowSecond` (object by object, factor by factor)
  have hXα : paperObj J.obj (x :: r₁ :: ρ₁) =
      tensorStrands J.toInterp.obj (r.inputs e₁) ⊗ tensorStrands J.toInterp.obj (r.inputs e₂ ++ ρ) := by
    show J.obj x ⊗ paperObj J.obj (r₁ :: ρ₁) = _; rw [hx₀, hY]
  have hXmid : J.obj x' ⊗ paperObj J.obj (r₁ :: ρ₁) =
      tensorStrands J.toInterp.obj (r.outputs e₁) ⊗ tensorStrands J.toInterp.obj (r.inputs e₂ ++ ρ) := by rw [hx₀', hY]
  have hXmid' : J.obj x ⊗ paperObj J.obj (r' :: ρ') =
      tensorStrands J.toInterp.obj (r.inputs e₁) ⊗ tensorStrands J.toInterp.obj (r.outputs e₂ ++ ρ) := by rw [hx₀, hY']
  have hXω : paperObj J.obj (x' :: r' :: ρ') =
      tensorStrands J.toInterp.obj (r.outputs e₁) ⊗ tensorStrands J.toInterp.obj (r.outputs e₂ ++ ρ) := by
    show J.obj x' ⊗ paperObj J.obj (r' :: ρ') = _; rw [hx₀', hY']
  have hA : HEq ((c₁ ⊗ₘ 𝟙 (paperObj J.obj (r₁ :: ρ₁))) ≫ (𝟙 (J.obj x') ⊗ₘ g)) (windowFirst J.toInterp e₁ e₂ ρ) :=
    heq_eqToHom_comp_hom hXα hω _
      (heq_comp_congr hXα hXmid hω (Cattrace.BraidedMonoidalBicategory.tbc_heq_tensorHom hx₀ hx₀' hY hY hc (congr_arg_heq (fun Z : B => (𝟙 Z : Z ⟶ Z)) hY))
        (heq_comp_eqToHom_hom hXmid hXω _ (Cattrace.BraidedMonoidalBicategory.tbc_heq_tensorHom hx₀' hx₀' hY hY' (congr_arg_heq (fun Z : B => (𝟙 Z : Z ⟶ Z)) hx₀') hg)))
  have hA' : HEq ((𝟙 (J.obj x) ⊗ₘ g) ≫ (c₁ ⊗ₘ 𝟙 (paperObj J.obj (r' :: ρ')))) (windowSecond J.toInterp e₁ e₂ ρ) :=
    heq_eqToHom_comp_hom hXα hω _
      (heq_comp_congr hXα hXmid' hω (Cattrace.BraidedMonoidalBicategory.tbc_heq_tensorHom hx₀ hx₀ hY hY' (congr_arg_heq (fun Z : B => (𝟙 Z : Z ⟶ Z)) hx₀) hg)
        (heq_comp_eqToHom_hom hXmid' hXω _ (Cattrace.BraidedMonoidalBicategory.tbc_heq_tensorHom hx₀ hx₀' hY' hY' hc (congr_arg_heq (fun Z : B => (𝟙 Z : Z ⟶ Z)) hY'))))
  -- the inner 2-cell (the strict associators vanish), then the whiskers
  have hθ : HEq ((α_ _ _ _).inv ≫ ((blockInterchange c₁ g).inv ▷ q.eval) ≫ (α_ _ _ _).hom)
      (standardSwap J.toInterp e₁ e₂ ρ ▷ (eqToHom (congrArg (tensorStrands J.toInterp.obj) ht.symm) ≫ (PWord.toChain q).eval)) :=
    (heq_assoc_conj_cells _).trans (heq_whiskerRight_congr hα hω hXout hA hA' (hbrick.trans hstd) hQ)
  have hf := heq_comp_congr hα hω hXout hA hQ
  have hg' := heq_comp_congr hα hω hXout hA' hQ
  rw [Bicategory.Strict.assoc] at hf hg'
  exact heq_whiskerLeft_congr hXin hα hXout hP hf hg' hθ


end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
