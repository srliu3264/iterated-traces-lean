import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift

/-!
# The head square of the cell (k1) of `κ` at the inner source with a scalar head

Eleven theorems, proved (by SHEAF G4 hand N3C, 2026-12-02; the text is generated, by the script
`lean/.sandbox/G4/scalar_tail_N3C/gen/gen_split_lo.py`). The head is

* `ShadowEvents.scalarHeadSplitSquareLo dR dS s M N : ScalarHeadSplitSquareLo dR dS s M N`

— the proposition `ScalarHeadSplitSquareLo` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner`, one of the four named squares
of the ladder of `κ_{R,S}(M, N)` at the scalar-headed inner source `s ⊙ C_S`. In the declaration docstrings (k1) is the cell
`k1 dR dS M N` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`): six inverse tensorators splitting
`(M ⊙ Z_S ⊙ N) ⊗ U_{R'}` into its seven factors under `− ⊗ U_{R'}`; and (C_h) is the square `KappaInnerHeadSquareSnd`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`) which the four named squares give. With the source `s ⊙ C_S` inside the zigzag
`Z_S`, the carrier `scHd` takes the scalar out of the box slot by a 2-cell from `M ⊙ Z(s ⊙ C_S, E_S) ⊙ N` to
`scalarBoxL s ⊙ (M ⊙ Z_S ⊙ N)` (`zigScalarHead`, then the left box past `M` by the inverse of `scalarBoxLNat M s`), splits the box off
the head and lets it leave through the source `C_R` (`boxExitHeadLo`). The square says that (k1) at `s ⊙ C_S`, followed by the carrier at
the second source word (`innerHeadLo₂`: `toBoxLHeadR`, `boxLNatHeadR`, `boxExitHeadLo` on the first three factors), is `scHd` followed
by `s ◁` (k1).

The generic part (any 1-cells; the lift of a 2-cell under `− ⊗ U_W` is `⊗` applied to it and the identity of `U_W`; the tensorator of
`− ⊗ U_W` is `tensorRightComp`):
* `tensorRight_map₂_whiskerRight_headOut` — for a 2-cell `η : g ⟶ c ⊙ g'` that lets a box `c` out in front, whiskered by `f` on the right:
  its lift, split into the letters of `c`, `g'`, `f`, is the split of `g ⊙ f` followed by the lift of `η` in front of the letter of `f`.
* `tensorRight_map₂_whiskerLeft_headPass` — the same for `h ◁ η` followed by a passage `σ : h ⊙ c ⟶ c' ⊙ h'` of the box to the left.
* `tensorRight_map₂_headPair_out`, `tensorRight_headPair_split_out` — a box let out in front of the head pair of a word `p ⊙ q ⊙ r`
  (`η : p ⊙ q ⟶ c ⊙ (u ⊙ v)`), the second with the rest `r` split further by any 2-cell `θ`.
* `tensorRight_splitHead_headOut` — the seven-factor split against the box-slot 2-cell: for such `η`, `θ` and a passage
  `σ : M ⊙ c ⟶ c' ⊙ M'`, the lift of the 2-cell `M ⊙ (p ⊙ q ⊙ r) ⊙ N ⟶ c' ⊙ (M' ⊙ (u ⊙ v ⊙ r) ⊙ N)` they make, followed by the split of the
  box off the head and of the word behind it, is the split of the source word followed by the slot forms of `η` and of `σ` on the first
  three factors.
* `zigScalarHead_hom_eq_toBoxLHead c e s` — `zigScalarHead c e s` is `toBoxLHead A c s` whiskered by the tail of the lower zigzag, between
  associators.

The part at the raw events (`dR : ShadowEvents R`, `dS : ShadowEvents S`, `s : I ⟶ I`, `M : R ⟶ S`, `N : S ⟶ R`; no shadow datum, no
triangle 2-cell):
* `k1_hom_split`, `k1_withSource_scalar_hom_split` — (k1) at `C_S` and at `s ⊙ C_S` unfolded into the six inverse tensorators, by `rfl`;
* `k1_scalarHead` — (k1) against the box-slot 2-cell: the lift of the box-slot 2-cell, followed by the split of the box
  `scalarBoxL s ⊗ U_{R'}` off the head and by (k1) at `C_S`, is (k1) at `s ⊙ C_S` followed by `toBoxLHeadR R' S C_S s` and
  `boxLNatHeadR R' M s` on the first three factors — `tensorRight_splitHead_headOut` at the letters of (k1);
* `scHd_hom_eq` — the carrier `scHd dR dS s M N` written out: the lift of the box-slot 2-cell, the split of the box off the head, the
  exit `boxExitHeadLo dR s`.

**Proof of the head.** `scHd_hom_eq`, `k1_scalarHead`, and one interchange of (k1) with the exit `boxExitHeadLo dR s`, which is common
to the carrier `scHd` and to `innerHeadLo₂`; coherence.

**The class.** The generic part is typed over and binds `MonoidalBicategoryWeak`; the part at the events binds
`SymmetricMonoidalBicategoryWeak`, the class of the proposition proved.

**The landed facts used.** `tensorRight_map₂_associator` and `tensorRight_map₂_associator_inv`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`); `tensorRight_map₂_whiskerLeft_weak` and
`tensorRight_map₂_whiskerRight_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift`); `tensorRightComp` and
`tensorFun` (`Cattrace.Bicategory.Monoidal.Struct`). The cells of the route: `zigScalarHead`, `scalarBoxL` and `scalarBoxLNat`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `toBoxLHead`, `toBoxLHeadR`, `boxLNatHeadR` and `innerHeadLo₂`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells`); `scHd`, `scBoxHeadLo` and `boxExitHeadLo`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`); `innerHeadCarrier₂`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.KappaInner`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- A 2-cell `η : g ⟶ c ⊙ g'` letting a box `c` out in front, whiskered by `f` on the right: its lift under `− ⊗ U_W`, split into
`[c] [g'] [f]`, is the split of `g ⊙ f` followed by the lift of `η` in front of `[f]`. -/
theorem tensorRight_map₂_whiskerRight_headOut (W : B) {X₀ X₁ X₂ X₃ : B} {g : X₀ ⟶ X₂} {c : X₀ ⟶ X₁} {g' : X₁ ⟶ X₂}
    (η : g ⟶ c ≫ g') (f : X₂ ⟶ X₃) :
    (tensorFun B).map₂ ((η ▷ f ≫ (α_ c g' f).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (g' ≫ f) W).inv ≫
        (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp g' f W).inv =
      (tensorRightComp g f W).inv ≫
        ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c g' W).inv) ▷ (f ⊗ₘ 𝟙 W) ≫
        (α_ (c ⊗ₘ 𝟙 W) (g' ⊗ₘ 𝟙 W) (f ⊗ₘ 𝟙 W)).hom := by
  rw [← map₂_mkHom_comp_id_assoc, tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator]
  simp

/-- A 2-cell `η : g ⟶ c ⊙ g'` letting a box `c` out in front, whiskered by `h` on the left and followed by a passage
`σ : h ⊙ c ⟶ c' ⊙ h'` of the box to the left: its lift under `− ⊗ U_W`, split into `[c'] [h'] [g']`, is the split of `h ⊙ g`, the
lift of `η` behind `[h]` and the slot form of `σ` in front of `[g']`. -/
theorem tensorRight_map₂_whiskerLeft_headPass (W : B) {X₀ X₁ X₂ X₃ X₄ : B} {h : X₀ ⟶ X₁} {c : X₁ ⟶ X₃} {c' : X₀ ⟶ X₂}
    {h' : X₂ ⟶ X₃} (σ : h ≫ c ⟶ c' ≫ h') {g : X₁ ⟶ X₄} {g' : X₃ ⟶ X₄} (η : g ⟶ c ≫ g') :
    (tensorFun B).map₂ ((h ◁ η ≫ (α_ h c g').inv ≫ σ ▷ g' ≫ (α_ c' h' g').hom) ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp c' (h' ≫ g') W).inv ≫ (c' ⊗ₘ 𝟙 W) ◁ (tensorRightComp h' g' W).inv =
      (tensorRightComp h g W).inv ≫
        (h ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c g' W).inv) ≫
        (α_ (h ⊗ₘ 𝟙 W) (c ⊗ₘ 𝟙 W) (g' ⊗ₘ 𝟙 W)).inv ≫
        ((tensorRightComp h c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' h' W).inv) ▷ (g' ⊗ₘ 𝟙 W) ≫
        (α_ (c' ⊗ₘ 𝟙 W) (h' ⊗ₘ 𝟙 W) (g' ⊗ₘ 𝟙 W)).hom := by
  rw [← map₂_mkHom_comp_id_assoc, ← map₂_mkHom_comp_id_assoc, ← map₂_mkHom_comp_id_assoc,
    tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak,
    tensorRight_map₂_associator]
  simp

/-- A 2-cell `η : p ⊙ q ⟶ c ⊙ (u ⊙ v)` letting a box `c` out in FRONT of a pair, on the head of a word `p ⊙ q ⊙ r`: the lift
under `− ⊗ U_W` of `α⁻¹ ; (η ▷ r) ; α ; (c ◁ α)`, split into `[c] [u] [v ⊙ r]`, is the split `[p] [q] [r]` followed by the slot
form `χ_{p,q} ; ⊗.map₂ (𝟙, η) ; χ⁻¹_{c,u⊙v} ; ([c] ◁ χ⁻¹_{u,v})` of `η` in front of `[r]`. -/
theorem tensorRight_map₂_headPair_out (W : B) {X₀ X₁ X₂ X₃ Y₁ Y₂ : B} {p : X₀ ⟶ Y₁} {q : Y₁ ⟶ X₂} {c : X₀ ⟶ X₁}
    {u : X₁ ⟶ Y₂} {v : Y₂ ⟶ X₂} (η : p ≫ q ⟶ c ≫ (u ≫ v)) (r : X₂ ⟶ X₃) :
    (tensorFun B).map₂ (((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v ≫ r) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ (tensorRightComp v r W).inv) =
      ((tensorRightComp p (q ≫ r) W).inv ≫ (p ⊗ₘ 𝟙 W) ◁ (tensorRightComp q r W).inv) ≫ (α_ (p ⊗ₘ 𝟙 W) (q ⊗ₘ 𝟙 W) (r ⊗ₘ 𝟙 W)).inv ≫ ((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ (r ⊗ₘ 𝟙 W) ≫ (α_ (c ⊗ₘ 𝟙 W) ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) (r ⊗ₘ 𝟙 W)).hom ≫ (c ⊗ₘ 𝟙 W) ◁ (α_ (u ⊗ₘ 𝟙 W) (v ⊗ₘ 𝟙 W) (r ⊗ₘ 𝟙 W)).hom := by
  rw [← map₂_mkHom_comp_id_assoc, ← map₂_mkHom_comp_id_assoc, ← map₂_mkHom_comp_id_assoc,
    tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator,
    tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_associator]
  simp

/-- `tensorRight_map₂_headPair_out` with the rest `[r]` split further by any 2-cell `θ : [r] ⟶ rr` (one interchange): the
lift of the 2-cell that lets the box out in front of the head pair, split into `[c] [u] [v] rr`, is the split `[p] [q] rr`
followed by the slot form of `η` in front of `rr`. -/
theorem tensorRight_headPair_split_out (W : B) {X₀ X₁ X₂ X₃ Y₁ Y₂ : B} {p : X₀ ⟶ Y₁} {q : Y₁ ⟶ X₂} {c : X₀ ⟶ X₁}
    {u : X₁ ⟶ Y₂} {v : Y₂ ⟶ X₂} (η : p ≫ q ⟶ c ≫ (u ≫ v)) (r : X₂ ⟶ X₃) {rr : X₂ ⊗ W ⟶ X₃ ⊗ W}
    (θ : (r ⊗ₘ 𝟙 W) ⟶ rr) :
    (tensorFun B).map₂ (((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v ≫ r) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ)) =
      ((tensorRightComp p (q ≫ r) W).inv ≫ (p ⊗ₘ 𝟙 W) ◁ ((tensorRightComp q r W).inv ≫ (q ⊗ₘ 𝟙 W) ◁ θ)) ⊗≫ ((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ rr ⊗≫ 𝟙 ((c ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) := by
  have h3 := tensorRight_map₂_headPair_out W η r
  have hex : ((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ (r ⊗ₘ 𝟙 W) ≫ ((c ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W))) ◁ θ =
      ((p ⊗ₘ 𝟙 W) ≫ (q ⊗ₘ 𝟙 W)) ◁ θ ≫ ((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ rr := (whisker_exchange _ _).symm
  calc _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂ (((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v ≫ r) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ (tensorRightComp v r W).inv)) ⊗≫ (c ⊗ₘ 𝟙 W) ◁ (u ⊗ₘ 𝟙 W) ◁ (v ⊗ₘ 𝟙 W) ◁ θ ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((tensorRightComp p (q ≫ r) W).inv ≫ (p ⊗ₘ 𝟙 W) ◁ (tensorRightComp q r W).inv) ≫ (α_ (p ⊗ₘ 𝟙 W) (q ⊗ₘ 𝟙 W) (r ⊗ₘ 𝟙 W)).inv ≫ ((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ (r ⊗ₘ 𝟙 W) ≫ (α_ (c ⊗ₘ 𝟙 W) ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) (r ⊗ₘ 𝟙 W)).hom ≫ (c ⊗ₘ 𝟙 W) ◁ (α_ (u ⊗ₘ 𝟙 W) (v ⊗ₘ 𝟙 W) (r ⊗ₘ 𝟙 W)).hom) ⊗≫ (c ⊗ₘ 𝟙 W) ◁ (u ⊗ₘ 𝟙 W) ◁ (v ⊗ₘ 𝟙 W) ◁ θ ⊗≫ 𝟙 _ := by
        rw [h3]
    _ = 𝟙 _ ⊗≫ ((tensorRightComp p (q ≫ r) W).inv ≫ (p ⊗ₘ 𝟙 W) ◁ (tensorRightComp q r W).inv) ⊗≫ (((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ (r ⊗ₘ 𝟙 W) ≫ ((c ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W))) ◁ θ) ⊗≫ 𝟙 ((c ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightComp p (q ≫ r) W).inv ≫ (p ⊗ₘ 𝟙 W) ◁ (tensorRightComp q r W).inv) ⊗≫ (((p ⊗ₘ 𝟙 W) ≫ (q ⊗ₘ 𝟙 W)) ◁ θ ≫ ((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ rr) ⊗≫ 𝟙 ((c ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) := by
        rw [hex]
    _ = _ := by
        bicategory

/-- **The seven-factor split against the box-slot 2-cell, HEAD form.** For `η : p ⊙ q ⟶ c ⊙ (u ⊙ v)` (a box `c` let out in
front of the head pair of the word `p ⊙ q ⊙ r`), `θ : [r] ⟶ rr` (the split of the rest) and `σ : M ⊙ c ⟶ c' ⊙ M'` (the box
passes `M` to the left): the lift under `− ⊗ U_W` of the 2-cell `M ⊙ (p ⊙ q ⊙ r) ⊙ N ⟶ c' ⊙ (M' ⊙ (u ⊙ v ⊙ r) ⊙ N)` they make,
followed by the split of the box `[c']` off the head and the tensorators splitting the word behind it, is the tensorators at
`(p, q)` followed by the slot forms of `η` and of `σ` on the first three factors. From
`tensorRight_map₂_whiskerLeft_headPass` at `M`, `tensorRight_map₂_whiskerRight_headOut` at `N`, `tensorRight_headPair_split_out` and one
interchange. The HEAD form of the seven-factor split of the scalar-tail ladder at the inner sink (a later module). -/
theorem tensorRight_splitHead_headOut (W : B) {A₀ A₁ A₂ A₃ A₄ A₅ A₆ Y₁ Y₂ : B} (M : A₀ ⟶ A₁) {p : A₁ ⟶ Y₁} {q : Y₁ ⟶ A₃}
    {c : A₁ ⟶ A₂} {u : A₂ ⟶ Y₂} {v : Y₂ ⟶ A₃} (η : p ≫ q ⟶ c ≫ (u ≫ v)) (r : A₃ ⟶ A₄) {rr : A₃ ⊗ W ⟶ A₄ ⊗ W}
    (θ : (r ⊗ₘ 𝟙 W) ⟶ rr) (N : A₄ ⟶ A₅) {c' : A₀ ⟶ A₆} {M' : A₆ ⟶ A₂} (σ : M ≫ c ⟶ c' ≫ M') :
    (tensorFun B).map₂ ((M ◁ (((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ▷ N ≫ (α_ c (u ≫ v ≫ r) N).hom) ≫ (α_ M c ((u ≫ v ≫ r) ≫ N)).inv ≫ σ ▷ ((u ≫ v ≫ r) ≫ N) ≫ (α_ c' M' ((u ≫ v ≫ r) ≫ N)).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' (M' ≫ (u ≫ v ≫ r) ≫ N) W).inv ≫ (c' ⊗ₘ 𝟙 W) ◁ ((tensorRightComp M' ((u ≫ v ≫ r) ≫ N) W).inv ≫ (M' ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (u ≫ v ≫ r) N W).inv ≫ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ)) ▷ (N ⊗ₘ 𝟙 W))) =
      ((tensorRightComp M ((p ≫ q ≫ r) ≫ N) W).inv ≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (p ≫ q ≫ r) N W).inv ≫ ((tensorRightComp p (q ≫ r) W).inv ≫ (p ⊗ₘ 𝟙 W) ◁ ((tensorRightComp q r W).inv ≫ (q ⊗ₘ 𝟙 W) ◁ θ)) ▷ (N ⊗ₘ 𝟙 W))) ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ (rr ≫ (N ⊗ₘ 𝟙 W))) ⊗≫ ((tensorRightComp M c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' M' W).inv) ▷ (((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((c' ⊗ₘ 𝟙 W) ≫ ((M' ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W))) := by
  have g1 := tensorRight_map₂_whiskerLeft_headPass W σ (((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ▷ N ≫ (α_ c (u ≫ v ≫ r) N).hom)
  have g2 := tensorRight_map₂_whiskerRight_headOut W ((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) N
  have g3 := tensorRight_headPair_split_out W η r θ
  have hex : ((tensorRightComp M c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' M' W).inv) ▷ (((u ≫ v ≫ r) ≫ N) ⊗ₘ 𝟙 W) ≫ ((c' ⊗ₘ 𝟙 W) ≫ (M' ⊗ₘ 𝟙 W)) ◁ ((tensorRightComp (u ≫ v ≫ r) N W).inv ≫ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ)) ▷ (N ⊗ₘ 𝟙 W)) =
      ((M ⊗ₘ 𝟙 W) ≫ (c ⊗ₘ 𝟙 W)) ◁ ((tensorRightComp (u ≫ v ≫ r) N W).inv ≫ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ)) ▷ (N ⊗ₘ 𝟙 W)) ≫ ((tensorRightComp M c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' M' W).inv) ▷ (((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W)) := (whisker_exchange _ _).symm
  calc _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂ ((M ◁ (((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ▷ N ≫ (α_ c (u ≫ v ≫ r) N).hom) ≫ (α_ M c ((u ≫ v ≫ r) ≫ N)).inv ≫ σ ▷ ((u ≫ v ≫ r) ≫ N) ≫ (α_ c' M' ((u ≫ v ≫ r) ≫ N)).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' (M' ≫ (u ≫ v ≫ r) ≫ N) W).inv ≫ (c' ⊗ₘ 𝟙 W) ◁ (tensorRightComp M' ((u ≫ v ≫ r) ≫ N) W).inv) ⊗≫ (c' ⊗ₘ 𝟙 W) ◁ (M' ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (u ≫ v ≫ r) N W).inv ≫ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ)) ▷ (N ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightComp M ((p ≫ q ≫ r) ≫ N) W).inv ≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ▷ N ≫ (α_ c (u ≫ v ≫ r) N).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c ((u ≫ v ≫ r) ≫ N) W).inv) ≫ (α_ (M ⊗ₘ 𝟙 W) (c ⊗ₘ 𝟙 W) (((u ≫ v ≫ r) ≫ N) ⊗ₘ 𝟙 W)).inv ≫ ((tensorRightComp M c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' M' W).inv) ▷ (((u ≫ v ≫ r) ≫ N) ⊗ₘ 𝟙 W) ≫ (α_ (c' ⊗ₘ 𝟙 W) (M' ⊗ₘ 𝟙 W) (((u ≫ v ≫ r) ≫ N) ⊗ₘ 𝟙 W)).hom) ⊗≫ (c' ⊗ₘ 𝟙 W) ◁ (M' ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (u ≫ v ≫ r) N W).inv ≫ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ)) ▷ (N ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 _ := by
        rw [g1]
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((p ≫ q ≫ r) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ▷ N ≫ (α_ c (u ≫ v ≫ r) N).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c ((u ≫ v ≫ r) ≫ N) W).inv) ⊗≫ (((tensorRightComp M c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' M' W).inv) ▷ (((u ≫ v ≫ r) ≫ N) ⊗ₘ 𝟙 W) ≫ ((c' ⊗ₘ 𝟙 W) ≫ (M' ⊗ₘ 𝟙 W)) ◁ ((tensorRightComp (u ≫ v ≫ r) N W).inv ≫ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ)) ▷ (N ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 ((c' ⊗ₘ 𝟙 W) ≫ ((M' ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((p ≫ q ≫ r) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ▷ N ≫ (α_ c (u ≫ v ≫ r) N).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c ((u ≫ v ≫ r) ≫ N) W).inv) ⊗≫ (((M ⊗ₘ 𝟙 W) ≫ (c ⊗ₘ 𝟙 W)) ◁ ((tensorRightComp (u ≫ v ≫ r) N W).inv ≫ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ)) ▷ (N ⊗ₘ 𝟙 W)) ≫ ((tensorRightComp M c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' M' W).inv) ▷ (((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 ((c' ⊗ₘ 𝟙 W) ≫ ((M' ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W))) := by
        rw [hex]
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((p ≫ q ≫ r) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ▷ N ≫ (α_ c (u ≫ v ≫ r) N).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c ((u ≫ v ≫ r) ≫ N) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp (u ≫ v ≫ r) N W).inv) ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (c ⊗ₘ 𝟙 W) ◁ (((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ)) ▷ (N ⊗ₘ 𝟙 W)) ⊗≫ ((tensorRightComp M c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' M' W).inv) ▷ (((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((c' ⊗ₘ 𝟙 W) ≫ ((M' ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((p ≫ q ≫ r) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (p ≫ q ≫ r) N W).inv ≫ ((tensorFun B).map₂ (((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v ≫ r) W).inv) ▷ (N ⊗ₘ 𝟙 W) ≫ (α_ (c ⊗ₘ 𝟙 W) ((u ≫ v ≫ r) ⊗ₘ 𝟙 W) (N ⊗ₘ 𝟙 W)).hom) ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (c ⊗ₘ 𝟙 W) ◁ (((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ)) ▷ (N ⊗ₘ 𝟙 W)) ⊗≫ ((tensorRightComp M c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' M' W).inv) ▷ (((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((c' ⊗ₘ 𝟙 W) ≫ ((M' ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W))) := by
        rw [g2]
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((p ≫ q ≫ r) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (tensorRightComp (p ≫ q ≫ r) N W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (((tensorFun B).map₂ (((α_ p q r).inv ≫ η ▷ r ≫ (α_ c (u ≫ v) r).hom ≫ c ◁ (α_ u v r).hom) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v ≫ r) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ ((tensorRightComp u (v ≫ r) W).inv ≫ (u ⊗ₘ 𝟙 W) ◁ ((tensorRightComp v r W).inv ≫ (v ⊗ₘ 𝟙 W) ◁ θ))) ▷ (N ⊗ₘ 𝟙 W)) ⊗≫ ((tensorRightComp M c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' M' W).inv) ▷ (((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((c' ⊗ₘ 𝟙 W) ≫ ((M' ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((p ≫ q ≫ r) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (tensorRightComp (p ≫ q ≫ r) N W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((((tensorRightComp p (q ≫ r) W).inv ≫ (p ⊗ₘ 𝟙 W) ◁ ((tensorRightComp q r W).inv ≫ (q ⊗ₘ 𝟙 W) ◁ θ)) ⊗≫ ((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c (u ≫ v) W).inv ≫ (c ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ rr ⊗≫ 𝟙 ((c ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr)) ▷ (N ⊗ₘ 𝟙 W)) ⊗≫ ((tensorRightComp M c W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp c' M' W).inv) ▷ (((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 ((c' ⊗ₘ 𝟙 W) ≫ ((M' ⊗ₘ 𝟙 W) ≫ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W) ≫ rr) ≫ (N ⊗ₘ 𝟙 W))) := by
        rw [g3]
    _ = _ := by
        bicategory

/-- `zigScalarHead` in the letters of `toBoxLHead`: the left box in front of `L•_A`, whiskered by the tail `a ⊙ (U_A ⊗ e) ⊙ R_A` of
the lower zigzag. -/
theorem zigScalarHead_hom_eq_toBoxLHead {A A' : B} (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B) :
    (zigScalarHead c e s).hom =
      ((α_ (lunitInv A) ((s ≫ c) ⊗ₘ 𝟙 A) (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)).inv ≫ (toBoxLHead A c s).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) ≫ (α_ (scalarBoxL (X := A) s) ((lunitInv A) ≫ (c ⊗ₘ 𝟙 A)) (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)).hom ≫ (scalarBoxL (X := A) s) ◁ (α_ (lunitInv A) (c ⊗ₘ 𝟙 A) (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)).hom) := by
  simp only [zigScalarHead, toBoxLHead, boxOfLunitInv, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- `(k1)`, unfolded: the six tensorators, in the bracketing of the definition. -/
theorem k1_hom_split :
    (k1 dR dS M N).hom =
      ((tensorRightComp M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv ≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N dR.dual).inv ≫ ((tensorRightComp (lunitInv S) ((dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) dR.dual).inv ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (dS.coev ⊗ₘ 𝟙 S) (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).inv ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).inv ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).inv))) ▷ (N ⊗ₘ 𝟙 dR.dual))) ⊗≫ 𝟙 ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) := rfl

/-- `(k1)` at the inner source `s ≫ C_S`, unfolded. -/
theorem k1_withSource_scalar_hom_split :
    (k1 dR (dS.withSource (s ≫ dS.coev)) M N).hom =
      ((tensorRightComp M (((lunitInv S) ≫ ((s ≫ dS.coev) ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv ≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp ((lunitInv S) ≫ ((s ≫ dS.coev) ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N dR.dual).inv ≫ ((tensorRightComp (lunitInv S) (((s ≫ dS.coev) ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) dR.dual).inv ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp ((s ≫ dS.coev) ⊗ₘ 𝟙 S) (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).inv ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).inv ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).inv))) ▷ (N ⊗ₘ 𝟙 dR.dual))) ⊗≫ 𝟙 ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) := rfl

/-- **`(k1)` against the box-slot 2-cell**: the lift of the box-slot 2-cell (`zigScalarHead` in the box, then the left box past
`M`), followed by the split of the box `[s]_L ⊗ U` off the head and `(k1)` at `C_S`, is `(k1)` at `s ≫ C_S` followed by
`toBoxLHeadR` and `boxLNatHeadR` on the first three factors — `tensorRight_splitHead_headOut` at the letters of `(k1)`. -/
theorem k1_scalarHead :
    (tensorFun B).map₂ ((M ◁ ((zigScalarHead dS.coev dS.ev s).hom ▷ N ≫ (α_ (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N).hom) ≫ (α_ M (scalarBoxL (X := S) s) (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).inv ≫ (scalarBoxLNat M s).inv ▷ (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ≫ (α_ (scalarBoxL (X := R) s) M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := R) s) (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv ≫ ((scalarBoxL (X := R) s) ⊗ₘ 𝟙 dR.dual) ◁ (k1 dR dS M N).hom =
      (k1 dR (dS.withSource (s ≫ dS.coev)) M N).hom ⊗≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((toBoxLHeadR dR.dual S dS.coev s).hom ▷ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (N ⊗ₘ 𝟙 dR.dual))) ⊗≫ (boxLNatHeadR dR.dual M s).hom ▷ ((((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual))) ≫ (N ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 (((scalarBoxL (X := R) s) ⊗ₘ 𝟙 dR.dual) ≫ ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) := by
  have hg := tensorRight_splitHead_headOut dR.dual M (toBoxLHead S dS.coev s).hom (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S) ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).inv ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).inv) N (scalarBoxLNat M s).inv
  have hz := zigScalarHead_hom_eq_toBoxLHead dS.coev dS.ev s
  have htb : (toBoxLHeadR dR.dual S dS.coev s).hom =
      ((tensorRightComp (lunitInv S) ((s ≫ dS.coev) ⊗ₘ 𝟙 S) dR.dual).hom ≫ (tensorFun B).map₂ ((toBoxLHead S dS.coev s).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S)) dR.dual).inv ≫ ((scalarBoxL (X := S) s) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (lunitInv S) (dS.coev ⊗ₘ 𝟙 S) dR.dual).inv) := rfl
  have hbn : (boxLNatHeadR dR.dual M s).hom =
      ((tensorRightComp M (scalarBoxL (X := S) s) dR.dual).hom ≫ (tensorFun B).map₂ ((scalarBoxLNat M s).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := R) s) M dR.dual).inv) := rfl
  rw [k1_hom_split dR dS M N, k1_withSource_scalar_hom_split dR dS s M N, hz, htb, hbn]
  calc _ = ((tensorFun B).map₂ ((M ◁ (((α_ (lunitInv S) ((s ≫ dS.coev) ⊗ₘ 𝟙 S) (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)).inv ≫ (toBoxLHead S dS.coev s).hom ▷ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S) ≫ (α_ (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S)) (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)).hom ≫ (scalarBoxL (X := S) s) ◁ (α_ (lunitInv S) (dS.coev ⊗ₘ 𝟙 S) (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)).hom) ▷ N ≫ (α_ (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N).hom) ≫ (α_ M (scalarBoxL (X := S) s) (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).inv ≫ (scalarBoxLNat M s).inv ▷ (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ≫ (α_ (scalarBoxL (X := R) s) M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := R) s) (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv ≫ ((scalarBoxL (X := R) s) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv ≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N dR.dual).inv ≫ ((tensorRightComp (lunitInv S) ((dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) dR.dual).inv ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (dS.coev ⊗ₘ 𝟙 S) (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).inv ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).inv ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).inv))) ▷ (N ⊗ₘ 𝟙 dR.dual)))) ⊗≫ 𝟙 (((scalarBoxL (X := R) s) ⊗ₘ 𝟙 dR.dual) ≫ ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) := by
        bicategory
    _ = (((tensorRightComp M (((lunitInv S) ≫ ((s ≫ dS.coev) ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv ≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp ((lunitInv S) ≫ ((s ≫ dS.coev) ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N dR.dual).inv ≫ ((tensorRightComp (lunitInv S) (((s ≫ dS.coev) ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) dR.dual).inv ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp ((s ≫ dS.coev) ⊗ₘ 𝟙 S) (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).inv ≫ (((s ≫ dS.coev) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).inv ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).inv))) ▷ (N ⊗ₘ 𝟙 dR.dual))) ⊗≫ (M ⊗ₘ 𝟙 dR.dual) ◁ (((tensorRightComp (lunitInv S) ((s ≫ dS.coev) ⊗ₘ 𝟙 S) dR.dual).hom ≫ (tensorFun B).map₂ ((toBoxLHead S dS.coev s).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S)) dR.dual).inv ≫ ((scalarBoxL (X := S) s) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (lunitInv S) (dS.coev ⊗ₘ 𝟙 S) dR.dual).inv) ▷ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (N ⊗ₘ 𝟙 dR.dual))) ⊗≫ ((tensorRightComp M (scalarBoxL (X := S) s) dR.dual).hom ≫ (tensorFun B).map₂ ((scalarBoxLNat M s).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := R) s) M dR.dual).inv) ▷ ((((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual))) ≫ (N ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 (((scalarBoxL (X := R) s) ⊗ₘ 𝟙 dR.dual) ≫ ((M ⊗ₘ 𝟙 dR.dual) ≫ (((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual))) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ⊗≫ 𝟙 (((scalarBoxL (X := R) s) ⊗ₘ 𝟙 dR.dual) ≫ ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) := by
        rw [hg]
    _ = _ := by
        bicategory

/-- The carrier `scHd` (the head extraction) in the letters of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.InnerCells`: the box-slot
2-cell under `− ⊗ U`, the split of the box `[s]_L ⊗ U` off the head, and its exit `boxExitHeadLo` through the source. -/
theorem scHd_hom_eq :
    (scHd dR dS s M N).hom =
      dR.coev ◁ (((tensorFun B).map₂ ((M ◁ ((zigScalarHead dS.coev dS.ev s).hom ▷ N ≫ (α_ (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N).hom) ≫ (α_ M (scalarBoxL (X := S) s) (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).inv ≫ (scalarBoxLNat M s).inv ▷ (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ≫ (α_ (scalarBoxL (X := R) s) M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := R) s) (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (boxExitHeadLo dR s).hom ▷ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫
        𝟙 (s ≫ dR.coev ≫ ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) := by
  have hsc : (scHd dR dS s M N).hom =
      dR.coev ◁ ((tensorFun B).map₂ ((M ◁ ((zigScalarHead dS.coev dS.ev s).hom ▷ N ≫ (α_ (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N).hom)) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev)) ≫ dR.coev ◁ ((tensorFun B).map₂ (((α_ M (scalarBoxL (X := S) s) (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).inv ≫ (scalarBoxLNat M s).inv ▷ (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ≫ (α_ (scalarBoxL (X := R) s) M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev)) ≫
        (scBoxHeadLo dR s (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom := rfl
  have he : (scBoxHeadLo dR s (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom =
      dR.coev ◁ ((tensorRightComp (scalarBoxL (X := R) s) (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (boxExitHeadLo dR s).hom ▷ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 (s ≫ dR.coev ≫ ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) := rfl
  rw [hsc, he]
  calc _ = 𝟙 _ ⊗≫ dR.coev ◁ (((tensorFun B).map₂ ((M ◁ ((zigScalarHead dS.coev dS.ev s).hom ▷ N ≫ (α_ (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N).hom)) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorFun B).map₂ (((α_ M (scalarBoxL (X := S) s) (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).inv ≫ (scalarBoxLNat M s).inv ▷ (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ≫ (α_ (scalarBoxL (X := R) s) M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := R) s) (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (boxExitHeadLo dR s).hom ▷ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫
          𝟙 (s ≫ dR.coev ≫ ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ dR.coev ◁ (((tensorFun B).map₂ ((M ◁ ((zigScalarHead dS.coev dS.ev s).hom ▷ N ≫ (α_ (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N).hom) ≫ (α_ M (scalarBoxL (X := S) s) (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).inv ≫ (scalarBoxLNat M s).inv ▷ (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ≫ (α_ (scalarBoxL (X := R) s) M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := R) s) (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (boxExitHeadLo dR s).hom ▷ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫
          𝟙 (s ≫ dR.coev ≫ ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) := by
        rw [map₂_mkHom_comp_id_assoc]
    _ = _ := by
        bicategory

/-- **Square SPLIT of (C_h), `(k1)`, the head square**: `ScalarHeadSplitSquareLo dR dS s M N` — `scHd_hom_eq`,
`k1_scalarHead`, and one interchange of `(k1)` with the exit `boxExitHeadLo`, common to the carrier `scHd` and to the
carrier `innerHeadLo₂`. -/
theorem scalarHeadSplitSquareLo : ScalarHeadSplitSquareLo dR dS s M N := by
  have key := k1_scalarHead dR dS s M N
  have e1 : (innerHeadCarrier₂ dR dS s M N).hom =
      𝟙 _ ⊗≫ (innerHeadLo₂ dR dS s M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫ 𝟙 _ := rfl
  have e2 : (innerHeadLo₂ dR dS s M).hom =
      𝟙 _ ⊗≫ dR.coev ◁ ((M ⊗ₘ 𝟙 dR.dual) ◁ (toBoxLHeadR dR.dual S dS.coev s).hom) ⊗≫ dR.coev ◁ ((boxLNatHeadR dR.dual M s).hom ▷ (((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual))) ⊗≫
        (boxExitHeadLo dR s).hom ▷ ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 _ := rfl
  have hex : (dR.coev ≫ ((scalarBoxL (X := R) s) ⊗ₘ 𝟙 dR.dual)) ◁ ((k1 dR dS M N).hom ▷ (braid R dR.dual ≫ dR.ev)) ≫ (boxExitHeadLo dR s).hom ▷ (((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) =
      (boxExitHeadLo dR s).hom ▷ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≫ (s ≫ dR.coev) ◁ ((k1 dR dS M N).hom ▷ (braid R dR.dual ≫ dR.ev)) := whisker_exchange _ _
  unfold ScalarHeadSplitSquareLo
  rw [e1, e2, scHd_hom_eq]
  calc _ = 𝟙 _ ⊗≫ dR.coev ◁ (((k1 dR (dS.withSource (s ≫ dS.coev)) M N).hom ⊗≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((toBoxLHeadR dR.dual S dS.coev s).hom ▷ (((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual)) ≫ (N ⊗ₘ 𝟙 dR.dual))) ⊗≫ (boxLNatHeadR dR.dual M s).hom ▷ ((((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual))) ≫ (N ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 (((scalarBoxL (X := R) s) ⊗ₘ 𝟙 dR.dual) ≫ ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (boxExitHeadLo dR s).hom ▷ (((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ dR.coev ◁ (((tensorFun B).map₂ ((M ◁ ((zigScalarHead dS.coev dS.ev s).hom ▷ N ≫ (α_ (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N).hom) ≫ (α_ M (scalarBoxL (X := S) s) (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).inv ≫ (scalarBoxLNat M s).inv ▷ (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ≫ (α_ (scalarBoxL (X := R) s) M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := R) s) (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv ≫ ((scalarBoxL (X := R) s) ⊗ₘ 𝟙 dR.dual) ◁ (k1 dR dS M N).hom) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫ (boxExitHeadLo dR s).hom ▷ (((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev)) ⊗≫ 𝟙 _ := by
        rw [← key]
    _ = 𝟙 _ ⊗≫ dR.coev ◁ (((tensorFun B).map₂ ((M ◁ ((zigScalarHead dS.coev dS.ev s).hom ▷ N ≫ (α_ (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N).hom) ≫ (α_ M (scalarBoxL (X := S) s) (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).inv ≫ (scalarBoxLNat M s).inv ▷ (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ≫ (α_ (scalarBoxL (X := R) s) M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := R) s) (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
          ((dR.coev ≫ ((scalarBoxL (X := R) s) ⊗ₘ 𝟙 dR.dual)) ◁ ((k1 dR dS M N).hom ▷ (braid R dR.dual ≫ dR.ev)) ≫ (boxExitHeadLo dR s).hom ▷ (((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ (braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ dR.coev ◁ (((tensorFun B).map₂ ((M ◁ ((zigScalarHead dS.coev dS.ev s).hom ▷ N ≫ (α_ (scalarBoxL (X := S) s) ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) N).hom) ≫ (α_ M (scalarBoxL (X := S) s) (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).inv ≫ (scalarBoxLNat M s).inv ▷ (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ≫ (α_ (scalarBoxL (X := R) s) M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N)).hom) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (scalarBoxL (X := R) s) (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
          ((boxExitHeadLo dR s).hom ▷ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ (𝟙 S ⊗ₘ dS.ev) ≫ runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) ≫ (s ≫ dR.coev) ◁ ((k1 dR dS M N).hom ▷ (braid R dR.dual ≫ dR.ev))) ⊗≫ 𝟙 _ := by
        rw [hex]
    _ = _ := by
        bicategory

end Cattrace.ShadowEvents
