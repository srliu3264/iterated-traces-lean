import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.PaperDepth
import Mathlib.Data.List.NodupEquivFin

/-!
# The core-instance encoding kit, layer P (module 4): orders and spellings of paper words (P5)

`Order.ofList` (computable), `Spelling.ofPaper` with `Spelling.ofPaper_eval`: a core's word, read as a spelling of the carrier
at the order whose event list is the word's (`h : w.events = orderList ℓ` by `rfl`), evaluates to the word's text between the
inner-unit casts. Node `lem_necklace_sigma_core_instance_kit`; contract kit/INTERFACE.md v4.1.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The order of a core's word from its event list, COMPUTABLE: `ℓ i = l[i]`, the inverse by `List.idxOf` — so that
`orderList (Order.ofList l …)` and `swapPos (Order.ofList l …) i` evaluate, and the emitters' `pw.events = orderList ℓ` are `rfl`.
The three facts are closed and decided (`by decide`). -/
def Order.ofList (l : List (Ev n)) (hnd : l.Nodup) (hlen : l.length = n + 1) (hall : ∀ e, e ∈ l) : Order n :=
  (finCongr hlen.symm).trans (List.Nodup.getEquivOfForallMemList l hnd hall)

/-- A chain cast along an equality of its event list. -/
def chainCastEvents {I : Interp r B} {es es' : List (Ev n)} {σ τ : List (Strand m)} (h : es = es') (c : Chain I es σ τ) :
    Chain I es' σ τ := h ▸ c

theorem chainCastEvents_wf {I : Interp r B} {es es' : List (Ev n)} {σ τ : List (Strand m)} (h : es = es') (c : Chain I es σ τ)
    (hc : c.WF) : (chainCastEvents h c).WF := by subst h; exact hc

theorem chainCastEvents_nodup {I : Interp r B} {es es' : List (Ev n)} {σ τ : List (Strand m)} (h : es = es') (c : Chain I es σ τ)
    (hc : c.Nodup) : (chainCastEvents h c).Nodup := by subst h; exact hc

theorem chainCastEvents_eval {I : Interp r B} {es es' : List (Ev n)} {σ τ : List (Strand m)} (h : es = es') (c : Chain I es σ τ) :
    (chainCastEvents h c).eval = c.eval := by subst h; rfl

/-- P5: the spelling of a paper word — its chain (P1), well-formed (P2) and nodup (P3), at the order `ℓ` whose event list is the
word's. A core writes `Spelling.ofPaper pw rfl (of_decide_eq_true rfl)`. -/
def Spelling.ofPaper {J : PaperInterp r B} {ℓ : Order n} (w : PWord J r.wordIn r.wordOut) (h : w.events = orderList ℓ)
    (hn : ∀ s ∈ w.stacks, List.Nodup s) : Spelling J.toInterp ℓ where
  chain := chainCastEvents h w.toChain
  wf := chainCastEvents_wf h _ w.toChain_wf
  nodup := chainCastEvents_nodup h _ (w.toChain_nodup hn)

/-- The spelling of a paper word evaluates to the word's text between the inner-unit casts (P4 through P5). -/
theorem Spelling.ofPaper_eval {J : PaperInterp r B} {ℓ : Order n} (w : PWord J r.wordIn r.wordOut) (h : w.events = orderList ℓ)
    (hn : ∀ s ∈ w.stacks, List.Nodup s) :
    (Spelling.ofPaper w h hn).eval =
      eqToHom (paperObj_eq_tensorStrands J.obj r.wordIn).symm ≫ w.eval ≫ eqToHom (paperObj_eq_tensorStrands J.obj r.wordOut) := by
  show (chainCastEvents h w.toChain).eval = _
  rw [chainCastEvents_eval, PWord.toChain_eval]

/-- The inner-unit cast of the empty stacking is the identity (closed words: both ends `[]`). -/
@[simp] theorem eqToHom_paperObj_nil (obj : Strand m → B) :
    eqToHom (paperObj_eq_tensorStrands obj []) = 𝟙 (unitObj B) := eqToHom_refl _ _

@[simp] theorem eqToHom_paperObj_nil_symm (obj : Strand m → B) :
    eqToHom (paperObj_eq_tensorStrands obj []).symm = 𝟙 (unitObj B) := eqToHom_refl _ _


/-- The same casts, typed at the paper's empty word (the form `w.eval`'s type shows). -/
@[simp] theorem eqToHom_paperObj_nil' (obj : Strand m → B) :
    eqToHom (paperObj_eq_tensorStrands obj []) = 𝟙 (paperObj obj []) := eqToHom_refl _ _

@[simp] theorem eqToHom_paperObj_nil_symm' (obj : Strand m → B) :
    eqToHom (paperObj_eq_tensorStrands obj []).symm = 𝟙 (paperObj obj []) := eqToHom_refl _ _

/-- `ofPaper_closed`: closes `(Spelling.ofPaper w h hn).eval = w.eval` (or `kXWord = (Spelling.ofPaper …).eval` after `rw`) for a core whose
`wordIn`/`wordOut` reduce to `[]`: `ofPaper_eval`, the unit casts erased, the identities removed (`erw`: the seams `paperObj obj []` /
`unitObj B` / `tensorStrands obj []` are definitional, not syntactic). -/
macro "ofPaper_closed" : tactic =>
  `(tactic| (erw [Spelling.ofPaper_eval]
             repeat erw [eqToHom_paperObj_nil']
             repeat erw [eqToHom_paperObj_nil_symm']
             repeat erw [Category.id_comp]
             repeat erw [Category.comp_id]))

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
