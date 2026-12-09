import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaInner
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift

/-!
# The head square of the cell (k1) of `κ` at the inner sink with a scalar tail

`scalarOutHeadSquare : ScalarOutHeadSquare dR dS s M N` — the proposition of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaInner`, proved, for events `dR : ShadowEvents R`, `dS : ShadowEvents S`, 1-cells
`M : R ⟶ S`, `N : S ⟶ R` and a scalar `s : I ⟶ I`. The cell (k1), the first of the twenty cells of `κ_{R,S}(M, N)`, splits
`(M ≫ dS.T ≫ N) ⊗ U` into its seven factors under `− ⊗ U` by six tensorators (`U` the identity 1-cell of `dR.dual`). With the sink
`dS.ev ≫ s` inside the zigzag box `dS.T`, the extraction `sc` of `Cattrace.Bicategory.Monoidal.ScalarBox` carries the scalar out
of the box slot by a 2-cell `M ≫ dS.T[dS.ev ≫ s] ≫ N ⟶ (M ≫ dS.T ≫ N) ≫ [s]` (the scalar box `[s] = scalarBox s` behind `R_S` by
`zigScalar`, then past `N` by `scalarBoxNat N s`), splits the box off and lets it leave across the seam and through the sink
(`scBoxEnd`). The head square says that after the six tensorators this is the local carrier `scalarOutBox` of
`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells` on the last three factors (`toBoxR`, `boxNatR`, `boxExitR`). (Typed and proved
by SHEAF G4 hand N3B, 2026-12-02; the text is generated, by the script `lean/.sandbox/G4/scalar_tail_N3B/gen/gen_head.py`.)

GENERIC PART — any 0-cells and 1-cells, over `[MonoidalBicategoryWeak B]`, namespace `Cattrace.MonoidalBicategory`; `[x] = x ⊗ U_W`.
Each lemma is a fact about the pseudofunctor `− ⊗ U_W`, from the landed laws `tensorRight_map₂_whiskerLeft_weak`,
`tensorRight_map₂_whiskerRight_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift`),
`tensorRight_map₂_associator`, `tensorRight_map₂_associator_inv` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`):
* `tensorRight_map₂_whiskerLeft_out` — a 2-cell `η : g ⟶ g' ≫ c` that lets a box `c` out, whiskered by `f` on the left: its lift,
  split into `[f] [g'] [c]`, is the split of `f ≫ g` followed by the lift of `η` behind `[f]`;
* `tensorRight_map₂_whiskerRight_pass` — the same for `η ▷ h` followed by a passage `σ : c ≫ h ⟶ h' ≫ c'` of the box;
* `tensorRight_split₃_out` — three steps of the first lemma, and the split of the last two factors;
* `tensorRight_splitHead_out` — the seven-factor split against the box-slot 2-cell made of `η` and `σ`, from the three lemmas above
  and one interchange.

SPECIFIC PART:
* `zigScalar_hom_eq_toBox` (over `[MonoidalBicategoryWeak B]`) — the cell `zigScalar` is `toBox` (the box behind `R_A`), whiskered by
  the head of the zigzag; `scBoxEnd_hom_eq_boxExitR` (over `[SymmetricMonoidalBicategoryWeak B]`, namespace
  `Cattrace.BraidedMonoidalBicategory`) — the cell `scBoxEnd` is the split of the box followed by `boxExitR`;
* over `[SymmetricMonoidalBicategoryWeak B]`, namespace `Cattrace.ShadowEvents`: `k1_hom_eq`, `k1_withSink_scalar_hom_eq` — (k1) at
  `dS.ev` and at `dS.ev ≫ s`, unfolded into the six tensorators; `k1_scalarOut` — (k1) against the box-slot 2-cell:
  `tensorRight_splitHead_out` at the letters of (k1); `sc_hom_eq` — `sc` written with the box-slot 2-cell under `− ⊗ U`, the split of
  the box and `boxExitR` (it uses the landed `tensorRightComp_inv_natural_left`,
  `Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`);
* `scalarOutHeadSquare` — from `sc_hom_eq`, `k1_scalarOut` and one interchange of (k1) with the exit `boxExitR`, which the
  extraction and the carrier `scalarOutBox` have in common.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- A 2-cell `η : g ⟶ g' ⊙ c` letting a box `c` out, whiskered by `f` on the left: its lift under `− ⊗ U_W`, split into
`[f] [g'] [c]`, is the split of `f ⊙ g` followed by the lift of `η` behind `[f]`. -/
theorem tensorRight_map₂_whiskerLeft_out {X₀ X₁ X₂ X₃ : B} (f : X₀ ⟶ X₁) {g : X₁ ⟶ X₃} {g' : X₁ ⟶ X₂} {c : X₂ ⟶ X₃}
    (η : g ⟶ g' ≫ c) (W : B) :
    (tensorFun B).map₂ ((f ◁ η ≫ (α_ f g' c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (f ≫ g') c W).inv ≫
        (tensorRightComp f g' W).inv ▷ (c ⊗ₘ 𝟙 W) =
      (tensorRightComp f g W).inv ≫
        (f ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp g' c W).inv) ≫
        (α_ (f ⊗ₘ 𝟙 W) (g' ⊗ₘ 𝟙 W) (c ⊗ₘ 𝟙 W)).inv := by
  rw [← map₂_mkHom_comp_id_assoc, tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_associator_inv]
  simp

/-- A 2-cell `η : g ⟶ g' ⊙ c` letting a box `c` out, whiskered by `h` on the right and followed by a passage
`σ : c ⊙ h ⟶ h' ⊙ c'` of the box: its lift under `− ⊗ U_W`, split into `[g'] [h'] [c']`, is the split of `g ⊙ h`, the lift of `η`
before `[h]` and the slot form of `σ` behind `[g']`. -/
theorem tensorRight_map₂_whiskerRight_pass {X₀ X₁ X₂ X₃ X₄ : B} {g : X₀ ⟶ X₂} {g' : X₀ ⟶ X₁} {c : X₁ ⟶ X₂}
    (η : g ⟶ g' ≫ c) {h : X₂ ⟶ X₄} {h' : X₁ ⟶ X₃} {c' : X₃ ⟶ X₄} (σ : c ≫ h ⟶ h' ≫ c') (W : B) :
    (tensorFun B).map₂ ((η ▷ h ≫ (α_ g' c h).hom ≫ g' ◁ σ ≫ (α_ g' h' c').inv) ×ₘ 𝟙 (𝟙 W)) ≫
        (tensorRightComp (g' ≫ h') c' W).inv ≫ (tensorRightComp g' h' W).inv ▷ (c' ⊗ₘ 𝟙 W) =
      (tensorRightComp g h W).inv ≫
        ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp g' c W).inv) ▷ (h ⊗ₘ 𝟙 W) ≫
        (α_ (g' ⊗ₘ 𝟙 W) (c ⊗ₘ 𝟙 W) (h ⊗ₘ 𝟙 W)).hom ≫
        (g' ⊗ₘ 𝟙 W) ◁ ((tensorRightComp c h W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫
          (tensorRightComp h' c' W).inv) ≫
        (α_ (g' ⊗ₘ 𝟙 W) (h' ⊗ₘ 𝟙 W) (c' ⊗ₘ 𝟙 W)).inv := by
  rw [← map₂_mkHom_comp_id_assoc, ← map₂_mkHom_comp_id_assoc, ← map₂_mkHom_comp_id_assoc,
    tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_associator, tensorRight_map₂_whiskerLeft_weak,
    tensorRight_map₂_associator_inv]
  simp

/-- Three steps of `tensorRight_map₂_whiskerLeft_out` and the split of the last two factors: the lift of
`l ◁ k ◁ a ◁ η` (with its associators), split into `[l] [k] [a] [u] [v] [c]`, is the split into `[l] [k] [a] [p] [q]` followed by
the slot form `χ_{p,q} ; ⊗.map₂ (η, 𝟙) ; χ⁻¹_{u⊙v,c} ; (χ⁻¹_{u,v} ▷ [c])` of `η` behind `[l] [k] [a]`. -/
theorem tensorRight_split₃_out {X₀ X₁ X₂ X₃ X₄ X₅ Y₁ Y₂ : B} (l : X₀ ⟶ X₁) (k : X₁ ⟶ X₂) (a : X₂ ⟶ X₃)
    {p : X₃ ⟶ Y₁} {q : Y₁ ⟶ X₅} {u : X₃ ⟶ Y₂} {v : Y₂ ⟶ X₄} {c : X₄ ⟶ X₅} (η : p ≫ q ⟶ (u ≫ v) ≫ c) (W : B) :
    (tensorFun B).map₂ ((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (l ≫ k ≫ a ≫ u ≫ v) c W).inv ≫ ((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ (c ⊗ₘ 𝟙 W) =
      ((tensorRightComp l (k ≫ a ≫ p ≫ q) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ p ≫ q) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (p ≫ q) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp p q W).inv))) ≫ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ (a ⊗ₘ 𝟙 W) ◁ ((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (u ≫ v) c W).inv ≫ (tensorRightComp u v W).inv ▷ (c ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 (((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ≫ (c ⊗ₘ 𝟙 W)) := by
  have h1 := tensorRight_map₂_whiskerLeft_out l (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) W
  have h2 := tensorRight_map₂_whiskerLeft_out k (a ◁ η ≫ (α_ a (u ≫ v) c).inv) W
  have h3 := tensorRight_map₂_whiskerLeft_out a η W
  have hc : (tensorRightComp p q W).inv ≫ (tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (u ≫ v) c W).inv ≫ (tensorRightComp u v W).inv ▷ (c ⊗ₘ 𝟙 W) =
      (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (u ≫ v) c W).inv ≫ (tensorRightComp u v W).inv ▷ (c ⊗ₘ 𝟙 W) := Iso.inv_hom_id_assoc _ _
  calc _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂ ((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (l ≫ k ≫ a ≫ u ≫ v) c W).inv ≫ (tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ▷ (c ⊗ₘ 𝟙 W)) ⊗≫ ((l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ (c ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightComp l (k ≫ a ≫ p ≫ q) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (k ≫ a ≫ u ≫ v) c W).inv) ≫ (α_ (l ⊗ₘ 𝟙 W) ((k ≫ a ≫ u ≫ v) ⊗ₘ 𝟙 W) (c ⊗ₘ 𝟙 W)).inv) ⊗≫ ((l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ (c ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        rw [h1]
    _ = 𝟙 _ ⊗≫ (tensorRightComp l (k ≫ a ≫ p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (k ≫ a ≫ u ≫ v) c W).inv ≫ (tensorRightComp k (a ≫ u ≫ v) W).inv ▷ (c ⊗ₘ 𝟙 W)) ⊗≫ (l ⊗ₘ 𝟙 W) ◁ ((k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv)) ▷ (c ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp l (k ≫ a ≫ p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ p ≫ q) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((a ◁ η ≫ (α_ a (u ≫ v) c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (a ≫ u ≫ v) c W).inv) ≫ (α_ (k ⊗ₘ 𝟙 W) ((a ≫ u ≫ v) ⊗ₘ 𝟙 W) (c ⊗ₘ 𝟙 W)).inv) ⊗≫ (l ⊗ₘ 𝟙 W) ◁ ((k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv)) ▷ (c ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        rw [h2]
    _ = 𝟙 _ ⊗≫ (tensorRightComp l (k ≫ a ≫ p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (tensorRightComp k (a ≫ p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((a ◁ η ≫ (α_ a (u ≫ v) c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (a ≫ u ≫ v) c W).inv ≫ (tensorRightComp a (u ≫ v) W).inv ▷ (c ⊗ₘ 𝟙 W)) ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ ((a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ (c ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp l (k ≫ a ≫ p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (tensorRightComp k (a ≫ p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (p ≫ q) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (u ≫ v) c W).inv) ≫ (α_ (a ⊗ₘ 𝟙 W) ((u ≫ v) ⊗ₘ 𝟙 W) (c ⊗ₘ 𝟙 W)).inv) ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ ((a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv) ▷ (c ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        rw [h3]
    _ = 𝟙 _ ⊗≫ (tensorRightComp l (k ≫ a ≫ p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (tensorRightComp k (a ≫ p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ (tensorRightComp a (p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ (a ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (u ≫ v) c W).inv ≫ (tensorRightComp u v W).inv ▷ (c ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 (((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ≫ (c ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp l (k ≫ a ≫ p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (tensorRightComp k (a ≫ p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ (tensorRightComp a (p ≫ q) W).inv ⊗≫ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ (a ⊗ₘ 𝟙 W) ◁ ((tensorRightComp p q W).inv ≫ (tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (u ≫ v) c W).inv ≫ (tensorRightComp u v W).inv ▷ (c ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 (((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ≫ (c ⊗ₘ 𝟙 W)) := by
        rw [hc]
    _ = _ := by
        bicategory

/-- **The seven-factor split against the box-slot 2-cell.** For `η : p ⊙ q ⟶ (u ⊙ v) ⊙ c` (a box `c` let out behind the pair)
and `σ : c ⊙ N ⟶ N' ⊙ c'` (the box passes `N`): the lift under `− ⊗ U_W` of the 2-cell
`M ⊙ (l ⊙ k ⊙ a ⊙ p ⊙ q) ⊙ N ⟶ (M ⊙ (l ⊙ k ⊙ a ⊙ u ⊙ v) ⊙ N') ⊙ c'` they make, followed by the split of the box `[c']` and the
six tensorators splitting the word before it, is the six tensorators at `(p, q, N)` followed by the slot forms of `η` and of `σ`
on the last factors. From `tensorRight_map₂_whiskerLeft_out` at `M`, `tensorRight_map₂_whiskerRight_pass`,
`tensorRight_split₃_out` and one interchange. -/
theorem tensorRight_splitHead_out {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ Y₁ Y₂ : B} (M : X₀ ⟶ X₁) (l : X₁ ⟶ X₂) (k : X₂ ⟶ X₃)
    (a : X₃ ⟶ X₄) {p : X₄ ⟶ Y₁} {q : Y₁ ⟶ X₆} {u : X₄ ⟶ Y₂} {v : Y₂ ⟶ X₅} {c : X₅ ⟶ X₆}
    (η : p ≫ q ⟶ (u ≫ v) ≫ c) {N : X₆ ⟶ X₈} {N' : X₅ ⟶ X₇} {c' : X₇ ⟶ X₈} (σ : c ≫ N ⟶ N' ≫ c') (W : B) :
    (tensorFun B).map₂ ((M ◁ ((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ▷ N ≫ (α_ (l ≫ k ≫ a ≫ u ≫ v) c N).hom ≫ (l ≫ k ≫ a ≫ u ≫ v) ◁ σ ≫ (α_ (l ≫ k ≫ a ≫ u ≫ v) N' c').inv) ≫ (α_ M ((l ≫ k ≫ a ≫ u ≫ v) ≫ N') c').inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (M ≫ (l ≫ k ≫ a ≫ u ≫ v) ≫ N') c' W).inv ≫ ((tensorRightComp M ((l ≫ k ≫ a ≫ u ≫ v) ≫ N') W).inv ≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (l ≫ k ≫ a ≫ u ≫ v) N' W).inv ≫ ((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ (N' ⊗ₘ 𝟙 W))) ▷ (c' ⊗ₘ 𝟙 W) =
      ((tensorRightComp M ((l ≫ k ≫ a ≫ p ≫ q) ≫ N) W).inv ≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (l ≫ k ≫ a ≫ p ≫ q) N W).inv ≫ ((tensorRightComp l (k ≫ a ≫ p ≫ q) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ p ≫ q) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (p ≫ q) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp p q W).inv))) ▷ (N ⊗ₘ 𝟙 W))) ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ (a ⊗ₘ 𝟙 W) ◁ (((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (u ≫ v) c W).inv ≫ (tensorRightComp u v W).inv ▷ (c ⊗ₘ 𝟙 W)) ▷ (N ⊗ₘ 𝟙 W) ≫ (α_ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) (c ⊗ₘ 𝟙 W) (N ⊗ₘ 𝟙 W)).hom ≫ ((u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ◁ ((tensorRightComp c N W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp N' c' W).inv)) ⊗≫ 𝟙 (((M ⊗ₘ 𝟙 W) ≫ ((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ≫ (N' ⊗ₘ 𝟙 W)) ≫ (c' ⊗ₘ 𝟙 W)) := by
  have g1 := tensorRight_map₂_whiskerLeft_out M ((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ▷ N ≫ (α_ (l ≫ k ≫ a ≫ u ≫ v) c N).hom ≫ (l ≫ k ≫ a ≫ u ≫ v) ◁ σ ≫ (α_ (l ≫ k ≫ a ≫ u ≫ v) N' c').inv) W
  have g2 := tensorRight_map₂_whiskerRight_pass (l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) σ W
  have g3 := tensorRight_split₃_out l k a η W
  have hex : ((l ≫ k ≫ a ≫ u ≫ v) ⊗ₘ 𝟙 W) ◁ ((tensorRightComp c N W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp N' c' W).inv) ≫ ((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ ((N' ⊗ₘ 𝟙 W) ≫ (c' ⊗ₘ 𝟙 W)) =
      ((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ ((c ⊗ₘ 𝟙 W) ≫ (N ⊗ₘ 𝟙 W)) ≫ ((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ◁ ((tensorRightComp c N W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp N' c' W).inv) := whisker_exchange _ _
  calc _ = 𝟙 _ ⊗≫ ((tensorFun B).map₂ ((M ◁ ((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ▷ N ≫ (α_ (l ≫ k ≫ a ≫ u ≫ v) c N).hom ≫ (l ≫ k ≫ a ≫ u ≫ v) ◁ σ ≫ (α_ (l ≫ k ≫ a ≫ u ≫ v) N' c').inv) ≫ (α_ M ((l ≫ k ≫ a ≫ u ≫ v) ≫ N') c').inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (M ≫ (l ≫ k ≫ a ≫ u ≫ v) ≫ N') c' W).inv ≫ (tensorRightComp M ((l ≫ k ≫ a ≫ u ≫ v) ≫ N') W).inv ▷ (c' ⊗ₘ 𝟙 W)) ⊗≫ ((M ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (l ≫ k ≫ a ≫ u ≫ v) N' W).inv ≫ ((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ (N' ⊗ₘ 𝟙 W))) ▷ (c' ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((tensorRightComp M ((l ≫ k ≫ a ≫ p ≫ q) ≫ N) W).inv ≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ▷ N ≫ (α_ (l ≫ k ≫ a ≫ u ≫ v) c N).hom ≫ (l ≫ k ≫ a ≫ u ≫ v) ◁ σ ≫ (α_ (l ≫ k ≫ a ≫ u ≫ v) N' c').inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp ((l ≫ k ≫ a ≫ u ≫ v) ≫ N') c' W).inv) ≫ (α_ (M ⊗ₘ 𝟙 W) (((l ≫ k ≫ a ≫ u ≫ v) ≫ N') ⊗ₘ 𝟙 W) (c' ⊗ₘ 𝟙 W)).inv) ⊗≫ ((M ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (l ≫ k ≫ a ≫ u ≫ v) N' W).inv ≫ ((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ (N' ⊗ₘ 𝟙 W))) ▷ (c' ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        rw [g1]
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((l ≫ k ≫ a ≫ p ≫ q) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ▷ N ≫ (α_ (l ≫ k ≫ a ≫ u ≫ v) c N).hom ≫ (l ≫ k ≫ a ≫ u ≫ v) ◁ σ ≫ (α_ (l ≫ k ≫ a ≫ u ≫ v) N' c').inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp ((l ≫ k ≫ a ≫ u ≫ v) ≫ N') c' W).inv ≫ (tensorRightComp (l ≫ k ≫ a ≫ u ≫ v) N' W).inv ▷ (c' ⊗ₘ 𝟙 W)) ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ (N' ⊗ₘ 𝟙 W)) ▷ (c' ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((l ≫ k ≫ a ≫ p ≫ q) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorRightComp (l ≫ k ≫ a ≫ p ≫ q) N W).inv ≫ ((tensorFun B).map₂ ((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (l ≫ k ≫ a ≫ u ≫ v) c W).inv) ▷ (N ⊗ₘ 𝟙 W) ≫ (α_ ((l ≫ k ≫ a ≫ u ≫ v) ⊗ₘ 𝟙 W) (c ⊗ₘ 𝟙 W) (N ⊗ₘ 𝟙 W)).hom ≫ ((l ≫ k ≫ a ≫ u ≫ v) ⊗ₘ 𝟙 W) ◁ ((tensorRightComp c N W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp N' c' W).inv) ≫ (α_ ((l ≫ k ≫ a ≫ u ≫ v) ⊗ₘ 𝟙 W) (N' ⊗ₘ 𝟙 W) (c' ⊗ₘ 𝟙 W)).inv) ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ (N' ⊗ₘ 𝟙 W)) ▷ (c' ⊗ₘ 𝟙 W) ⊗≫ 𝟙 _ := by
        rw [g2]
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((l ≫ k ≫ a ≫ p ≫ q) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (tensorRightComp (l ≫ k ≫ a ≫ p ≫ q) N W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (l ≫ k ≫ a ≫ u ≫ v) c W).inv) ▷ (N ⊗ₘ 𝟙 W) ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (((l ≫ k ≫ a ≫ u ≫ v) ⊗ₘ 𝟙 W) ◁ ((tensorRightComp c N W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp N' c' W).inv) ≫ ((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ ((N' ⊗ₘ 𝟙 W) ≫ (c' ⊗ₘ 𝟙 W))) ⊗≫ 𝟙 (((M ⊗ₘ 𝟙 W) ≫ ((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ≫ (N' ⊗ₘ 𝟙 W)) ≫ (c' ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((l ≫ k ≫ a ≫ p ≫ q) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (tensorRightComp (l ≫ k ≫ a ≫ p ≫ q) N W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (l ≫ k ≫ a ≫ u ≫ v) c W).inv) ▷ (N ⊗ₘ 𝟙 W) ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ ((c ⊗ₘ 𝟙 W) ≫ (N ⊗ₘ 𝟙 W)) ≫ ((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ◁ ((tensorRightComp c N W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp N' c' W).inv)) ⊗≫ 𝟙 (((M ⊗ₘ 𝟙 W) ≫ ((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ≫ (N' ⊗ₘ 𝟙 W)) ≫ (c' ⊗ₘ 𝟙 W)) := by
        rw [hex]
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((l ≫ k ≫ a ≫ p ≫ q) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (tensorRightComp (l ≫ k ≫ a ≫ p ≫ q) N W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ ((l ◁ (k ◁ (a ◁ η ≫ (α_ a (u ≫ v) c).inv) ≫ (α_ k (a ≫ u ≫ v) c).inv) ≫ (α_ l (k ≫ a ≫ u ≫ v) c).inv) ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (l ≫ k ≫ a ≫ u ≫ v) c W).inv ≫ ((tensorRightComp l (k ≫ a ≫ u ≫ v) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ u ≫ v) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (u ≫ v) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp u v W).inv))) ▷ (c ⊗ₘ 𝟙 W)) ▷ (N ⊗ₘ 𝟙 W) ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ◁ ((tensorRightComp c N W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp N' c' W).inv) ⊗≫ 𝟙 (((M ⊗ₘ 𝟙 W) ≫ ((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ≫ (N' ⊗ₘ 𝟙 W)) ≫ (c' ⊗ₘ 𝟙 W)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp M ((l ≫ k ≫ a ≫ p ≫ q) ≫ N) W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (tensorRightComp (l ≫ k ≫ a ≫ p ≫ q) N W).inv ⊗≫ (M ⊗ₘ 𝟙 W) ◁ (((tensorRightComp l (k ≫ a ≫ p ≫ q) W).inv ≫ (l ⊗ₘ 𝟙 W) ◁ ((tensorRightComp k (a ≫ p ≫ q) W).inv ≫ (k ⊗ₘ 𝟙 W) ◁ ((tensorRightComp a (p ≫ q) W).inv ≫ (a ⊗ₘ 𝟙 W) ◁ (tensorRightComp p q W).inv))) ≫ (l ⊗ₘ 𝟙 W) ◁ (k ⊗ₘ 𝟙 W) ◁ (a ⊗ₘ 𝟙 W) ◁ ((tensorRightComp p q W).hom ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp (u ≫ v) c W).inv ≫ (tensorRightComp u v W).inv ▷ (c ⊗ₘ 𝟙 W)) ⊗≫ 𝟙 (((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ≫ (c ⊗ₘ 𝟙 W))) ▷ (N ⊗ₘ 𝟙 W) ⊗≫ (M ⊗ₘ 𝟙 W) ◁ ((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ◁ ((tensorRightComp c N W).hom ≫ (tensorFun B).map₂ (σ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp N' c' W).inv) ⊗≫ 𝟙 (((M ⊗ₘ 𝟙 W) ≫ ((l ⊗ₘ 𝟙 W) ≫ (k ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (u ⊗ₘ 𝟙 W) ≫ (v ⊗ₘ 𝟙 W)) ≫ (N' ⊗ₘ 𝟙 W)) ≫ (c' ⊗ₘ 𝟙 W)) := by
        rw [g3]
    _ = _ := by
        bicategory

open Cattrace.ScalarBox in
/-- The cell `Cattrace.ScalarBox.zigScalar` in the letters of `toBox`: the box behind `R_A`, whiskered by the head `L•_A ⊙ (c ⊗ U_A) ⊙ a` of the zigzag. -/
theorem zigScalar_hom_eq_toBox {A A' : B} (c : unitObj B ⟶ A ⊗ A') (x : A' ⊗ A ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    (zigScalar c x s).hom =
      ((lunitInv A) ◁ ((c ⊗ₘ 𝟙 A) ◁ ((assoc A A' A) ◁ (toBox A x s).hom ≫ (α_ (assoc A A' A) ((𝟙 A ⊗ₘ x) ≫ (runit A)) (scalarBox s)).inv) ≫ (α_ (c ⊗ₘ 𝟙 A) ((assoc A A' A) ≫ (𝟙 A ⊗ₘ x) ≫ (runit A)) (scalarBox s)).inv) ≫ (α_ (lunitInv A) ((c ⊗ₘ 𝟙 A) ≫ (assoc A A' A) ≫ (𝟙 A ⊗ₘ x) ≫ (runit A)) (scalarBox s)).inv) := by
  simp only [zigScalar, toBox, boxOfRunit, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open Cattrace.ScalarBox MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The cell `Cattrace.ScalarBox.scBoxEnd` in the letters of `boxExitR`: the split of the box, then the exit across the seam and through the sink. -/
theorem scBoxEnd_hom_eq_boxExitR {S S' : B} (c : unitObj B ⟶ S ⊗ S') (e : S' ⊗ S ⟶ unitObj B) (s : unitObj B ⟶ unitObj B)
    (f : S ⟶ S) :
    (scBoxEnd c e s f).hom =
      c ◁ (tensorRightComp f (scalarBox s) S').inv ▷ (braid S S' ≫ e) ⊗≫ c ◁ (f ⊗ₘ 𝟙 S') ◁ (boxExitR S' S e s).hom ⊗≫
        𝟙 ((c ≫ ((f ⊗ₘ 𝟙 S') ≫ (braid S S' ≫ e))) ≫ s) := by
  simp only [scBoxEnd, boxExitR, boxExitL, boxOut, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Cattrace.BraidedMonoidalBicategory

namespace Cattrace.ShadowEvents

open Cattrace.ScalarBox MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- `(k1)`, unfolded: the six tensorators, in the bracketing of the definition. -/
theorem k1_hom_eq :
    (k1 dR dS M N).hom =
      ((tensorRightComp M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) dR.dual).inv ≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N dR.dual).inv ≫ ((tensorRightComp (lunitInv S) ((dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) dR.dual).inv ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (dS.coev ⊗ₘ 𝟙 S) ((assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) dR.dual).inv ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) dR.dual).inv ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).inv))) ▷ (N ⊗ₘ 𝟙 dR.dual))) ⊗≫ 𝟙 ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) := rfl

/-- `(k1)` at the inner sink `E'_S ≫ s`, unfolded. -/
theorem k1_withSink_scalar_hom_eq :
    (k1 dR (dS.withSink (dS.ev ≫ s)) M N).hom =
      ((tensorRightComp M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ (dS.ev ≫ s)) ≫ (runit S)) ≫ N) dR.dual).inv ≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ (dS.ev ≫ s)) ≫ (runit S)) N dR.dual).inv ≫ ((tensorRightComp (lunitInv S) ((dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ (dS.ev ≫ s)) ≫ (runit S)) dR.dual).inv ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (dS.coev ⊗ₘ 𝟙 S) ((assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ (dS.ev ≫ s)) ≫ (runit S)) dR.dual).inv ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ≫ (runit S)) dR.dual).inv ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 S ⊗ₘ (dS.ev ≫ s)) (runit S) dR.dual).inv))) ▷ (N ⊗ₘ 𝟙 dR.dual))) ⊗≫ 𝟙 ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) := rfl

/-- **`(k1)` against the box-slot 2-cell**: the lift of the box-slot 2-cell of `Cattrace.ScalarBox.sc` (`zigScalar` in the box, then the box past `N`),
followed by the split of the box `[s] ⊗ U` and `(k1)` at `E'_S`, is `(k1)` at `E'_S ≫ s` followed by `toBoxR` and `boxNatR` on the
last three factors — `tensorRight_splitHead_out` at the letters of `(k1)`. -/
theorem k1_scalarOut :
    (tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ◁ (scalarBoxNat N s).hom ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N (scalarBox (X := R) s)).inv) ≫ (α_ M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s) dR.dual).inv ≫ (k1 dR dS M N).hom ▷ ((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual) =
      (k1 dR (dS.withSink (dS.ev ≫ s)) M N).hom ⊗≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ ((toBoxR dR.dual S dS.ev s).hom ▷ (N ⊗ₘ 𝟙 dR.dual) ≫ (α_ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual)) ((scalarBox (X := S) s) ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dR.dual)).hom ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual)) ◁ (boxNatR dR.dual N s).hom) ⊗≫ 𝟙 (((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ ((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual)) := by
  have hg := tensorRight_splitHead_out M (lunitInv S) (dS.coev ⊗ₘ 𝟙 S) (assoc S dS.dual S) (toBox S dS.ev s).hom (scalarBoxNat N s).hom dR.dual
  have hz := zigScalar_hom_eq_toBox dS.coev dS.ev s
  have htb : (toBoxR dR.dual S dS.ev s).hom =
      ((tensorRightComp (𝟙 S ⊗ₘ (dS.ev ≫ s)) (runit S) dR.dual).hom ≫ (tensorFun B).map₂ ((toBox S dS.ev s).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp ((𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) dR.dual).inv ≫ (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).inv ▷ ((scalarBox (X := S) s) ⊗ₘ 𝟙 dR.dual)) := rfl
  have hbn : (boxNatR dR.dual N s).hom =
      ((tensorRightComp (scalarBox (X := S) s) N dR.dual).hom ≫ (tensorFun B).map₂ ((scalarBoxNat N s).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp N (scalarBox (X := R) s) dR.dual).inv) := rfl
  rw [k1_hom_eq dR dS M N, k1_withSink_scalar_hom_eq dR dS s M N, hz, htb, hbn]
  calc _ = ((tensorFun B).map₂ ((M ◁ (((lunitInv S) ◁ ((dS.coev ⊗ₘ 𝟙 S) ◁ ((assoc S dS.dual S) ◁ (toBox S dS.ev s).hom ≫ (α_ (assoc S dS.dual S) ((𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s)).inv) ≫ (α_ (dS.coev ⊗ₘ 𝟙 S) ((assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s)).inv) ≫ (α_ (lunitInv S) ((dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s)).inv) ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ◁ (scalarBoxNat N s).hom ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N (scalarBox (X := R) s)).inv) ≫ (α_ M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s) dR.dual).inv ≫ ((tensorRightComp M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) dR.dual).inv ≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N dR.dual).inv ≫ ((tensorRightComp (lunitInv S) ((dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) dR.dual).inv ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (dS.coev ⊗ₘ 𝟙 S) ((assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) dR.dual).inv ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) dR.dual).inv ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).inv))) ▷ (N ⊗ₘ 𝟙 dR.dual))) ▷ ((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual)) ⊗≫ 𝟙 (((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ ((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual)) := by
        bicategory
    _ = (((tensorRightComp M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ (dS.ev ≫ s)) ≫ (runit S)) ≫ N) dR.dual).inv ≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ (dS.ev ≫ s)) ≫ (runit S)) N dR.dual).inv ≫ ((tensorRightComp (lunitInv S) ((dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ (dS.ev ≫ s)) ≫ (runit S)) dR.dual).inv ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (dS.coev ⊗ₘ 𝟙 S) ((assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ (dS.ev ≫ s)) ≫ (runit S)) dR.dual).inv ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ (dS.ev ≫ s)) ≫ (runit S)) dR.dual).inv ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (tensorRightComp (𝟙 S ⊗ₘ (dS.ev ≫ s)) (runit S) dR.dual).inv))) ▷ (N ⊗ₘ 𝟙 dR.dual))) ⊗≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (((tensorRightComp (𝟙 S ⊗ₘ (dS.ev ≫ s)) (runit S) dR.dual).hom ≫ (tensorFun B).map₂ ((toBox S dS.ev s).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp ((𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) dR.dual).inv ≫ (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).inv ▷ ((scalarBox (X := S) s) ⊗ₘ 𝟙 dR.dual)) ▷ (N ⊗ₘ 𝟙 dR.dual) ≫ (α_ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual)) ((scalarBox (X := S) s) ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dR.dual)).hom ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual)) ◁ ((tensorRightComp (scalarBox (X := S) s) N dR.dual).hom ≫ (tensorFun B).map₂ ((scalarBoxNat N s).hom ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp N (scalarBox (X := R) s) dR.dual).inv)) ⊗≫ 𝟙 (((M ⊗ₘ 𝟙 dR.dual) ≫ (((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual)) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ ((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual))) ⊗≫ 𝟙 (((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ ((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual)) := by
        rw [hg]
    _ = _ := by
        bicategory

/-- The extraction `Cattrace.ScalarBox.sc` in the letters of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxCells`: the box-slot 2-cell under `− ⊗ U`, the split of the box
`[s] ⊗ U`, and its exit `boxExitR` across the seam and through the sink. -/
theorem sc_hom_eq :
    (Cattrace.ScalarBox.sc dR.coev dR.ev dS.coev dS.ev s M N).hom =
      dR.coev ◁ ((tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ◁ (scalarBoxNat N s).hom ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N (scalarBox (X := R) s)).inv) ≫ (α_ M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
          (tensorRightComp (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev) ⊗≫
        dR.coev ◁ ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ◁ (boxExitR dR.dual R dR.ev s).hom ⊗≫
        𝟙 ((dR.coev ≫ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s) := by
  have hsc : (Cattrace.ScalarBox.sc dR.coev dR.ev dS.coev dS.ev s M N).hom =
      dR.coev ◁ (tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom) ≫ (α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ((scalarBox (X := S) s) ≫ N)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev) ≫
        (dR.coev ◁ (tensorFun B).map₂ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ◁ (scalarBoxNat N s).hom ≫ (α_ (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) N (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev) ≫
          (scBoxEnd dR.coev dR.ev s ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ≫ N)).hom) ≫
        (dR.coev ◁ (tensorFun B).map₂ ((α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev)) ▷ s := rfl
  have hΩ : ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom) ≫ (α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ((scalarBox (X := S) s) ≫ N)).inv) ≫ ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ◁ (scalarBoxNat N s).hom ≫ (α_ (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) N (scalarBox (X := R) s)).inv)) ≫ (α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N).hom ▷ (scalarBox (X := R) s) =
      (M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ◁ (scalarBoxNat N s).hom ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N (scalarBox (X := R) s)).inv) ≫ (α_ M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s)).inv) := by
    bicategory
  have hE : (tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom) ≫ (α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ((scalarBox (X := S) s) ≫ N)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorFun B).map₂ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ◁ (scalarBoxNat N s).hom ≫ (α_ (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) N (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ≫ N) (scalarBox (X := R) s) dR.dual).inv ≫ (tensorFun B).map₂ ((α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual) =
      (tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ◁ (scalarBoxNat N s).hom ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N (scalarBox (X := R) s)).inv) ≫ (α_ M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s) dR.dual).inv := by
    rw [← tensorRightComp_inv_natural_left, map₂_mkHom_comp_id_assoc, map₂_mkHom_comp_id_assoc, hΩ]
  have hex : (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ≫ N) ⊗ₘ 𝟙 dR.dual) ◁ (boxExitR dR.dual R dR.ev s).hom ≫ (tensorFun B).map₂ ((α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((braid R dR.dual ≫ dR.ev) ≫ s) =
      (tensorFun B).map₂ ((α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ◁ (boxExitR dR.dual R dR.ev s).hom := whisker_exchange _ _
  rw [hsc, scBoxEnd_hom_eq_boxExitR]
  calc _ = 𝟙 _ ⊗≫ dR.coev ◁ ((tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom) ≫ (α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ((scalarBox (X := S) s) ≫ N)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorFun B).map₂ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ◁ (scalarBoxNat N s).hom ≫ (α_ (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) N (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
            (tensorRightComp ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ≫ N) (scalarBox (X := R) s) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev) ⊗≫
          dR.coev ◁ ((((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ≫ N) ⊗ₘ 𝟙 dR.dual) ◁ (boxExitR dR.dual R dR.ev s).hom ≫ (tensorFun B).map₂ ((α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((braid R dR.dual ≫ dR.ev) ≫ s)) ⊗≫
          𝟙 ((dR.coev ≫ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s) := by
        bicategory
    _ = 𝟙 _ ⊗≫ dR.coev ◁ ((tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom) ≫ (α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ((scalarBox (X := S) s) ≫ N)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorFun B).map₂ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ◁ (scalarBoxNat N s).hom ≫ (α_ (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) N (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
            (tensorRightComp ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ≫ N) (scalarBox (X := R) s) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev) ⊗≫
          dR.coev ◁ ((tensorFun B).map₂ ((α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ (((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ◁ (boxExitR dR.dual R dR.ev s).hom) ⊗≫
          𝟙 ((dR.coev ≫ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s) := by
        rw [hex]
    _ = 𝟙 _ ⊗≫ dR.coev ◁ ((tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom) ≫ (α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ((scalarBox (X := S) s) ≫ N)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorFun B).map₂ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ◁ (scalarBoxNat N s).hom ≫ (α_ (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) N (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
            (tensorRightComp ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S))) ≫ N) (scalarBox (X := R) s) dR.dual).inv ≫ (tensorFun B).map₂ ((α_ M ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N).hom ×ₘ 𝟙 (𝟙 dR.dual)) ▷ ((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev) ⊗≫
          dR.coev ◁ ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ◁ (boxExitR dR.dual R dR.ev s).hom ⊗≫
          𝟙 ((dR.coev ≫ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s) := by
        bicategory
    _ = 𝟙 _ ⊗≫ dR.coev ◁ ((tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ◁ (scalarBoxNat N s).hom ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N (scalarBox (X := R) s)).inv) ≫ (α_ M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev) ⊗≫
          dR.coev ◁ ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ◁ (boxExitR dR.dual R dR.ev s).hom ⊗≫
          𝟙 ((dR.coev ≫ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s) := by
        rw [hE]
    _ = _ := by
        bicategory

/-- **(k1), the head square**: `ScalarOutHeadSquare dR dS s M N` — `sc_hom_eq`, `k1_scalarOut`, and one interchange of `(k1)` with the
exit `boxExitR`, common to the extraction `Cattrace.ScalarBox.sc` and to the carrier `scalarOutBox`. -/
theorem scalarOutHeadSquare : ScalarOutHeadSquare dR dS s M N := by
  have key := k1_scalarOut dR dS s M N
  have e1 : (innerCarrier₂ dR dS s M N).hom =
      𝟙 _ ⊗≫ dR.coev ◁ (M ⊗ₘ 𝟙 dR.dual) ◁ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ (scalarOutBox dR.dual N dR.ev dS.ev s).hom ⊗≫ 𝟙 _ := rfl
  have e2 : (scalarOutBox dR.dual N dR.ev dS.ev s).hom =
      𝟙 _ ⊗≫ (toBoxR dR.dual S dS.ev s).hom ▷ ((N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual)) ◁ ((boxNatR dR.dual N s).hom ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        ((((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual)) ≫ (N ⊗ₘ 𝟙 dR.dual)) ◁ (boxExitR dR.dual R dR.ev s).hom ⊗≫ 𝟙 _ := rfl
  have hex : (k1 dR dS M N).hom ▷ (((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ◁ (boxExitR dR.dual R dR.ev s).hom =
      ((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ◁ (boxExitR dR.dual R dR.ev s).hom ≫ (k1 dR dS M N).hom ▷ ((braid R dR.dual ≫ dR.ev) ≫ s) := (whisker_exchange _ _).symm
  unfold ScalarOutHeadSquare
  rw [e1, e2, sc_hom_eq]
  calc _ = 𝟙 _ ⊗≫ dR.coev ◁ ((k1 dR (dS.withSink (dS.ev ≫ s)) M N).hom ⊗≫ (M ⊗ₘ 𝟙 dR.dual) ◁ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ◁ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ◁ ((toBoxR dR.dual S dS.ev s).hom ▷ (N ⊗ₘ 𝟙 dR.dual) ≫ (α_ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual)) ((scalarBox (X := S) s) ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dR.dual)).hom ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual)) ◁ (boxNatR dR.dual N s).hom) ⊗≫ 𝟙 (((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫ ((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual))) ▷ (braid R dR.dual ≫ dR.ev) ⊗≫
          dR.coev ◁ ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ◁ (boxExitR dR.dual R dR.ev s).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ dR.coev ◁ ((tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ◁ (scalarBoxNat N s).hom ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N (scalarBox (X := R) s)).inv) ≫ (α_ M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s) dR.dual).inv ≫ (k1 dR dS M N).hom ▷ ((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual)) ▷ (braid R dR.dual ≫ dR.ev) ⊗≫
          dR.coev ◁ ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ◁ (boxExitR dR.dual R dR.ev s).hom ⊗≫ 𝟙 _ := by
        rw [← key]
    _ = 𝟙 _ ⊗≫ dR.coev ◁ ((tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ◁ (scalarBoxNat N s).hom ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N (scalarBox (X := R) s)).inv) ≫ (α_ M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev) ⊗≫
          dR.coev ◁ ((k1 dR dS M N).hom ▷ (((scalarBox (X := R) s) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ≫ ((lunitInv S) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ ((assoc S dS.dual S) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit S) ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ◁ (boxExitR dR.dual R dR.ev s).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ dR.coev ◁ ((tensorFun B).map₂ ((M ◁ ((zigScalar dS.coev dS.ev s).hom ▷ N ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) (scalarBox (X := S) s) N).hom ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ◁ (scalarBoxNat N s).hom ≫ (α_ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) N (scalarBox (X := R) s)).inv) ≫ (α_ M (((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s)).inv) ×ₘ 𝟙 (𝟙 dR.dual)) ≫ (tensorRightComp (M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) (scalarBox (X := R) s) dR.dual).inv) ▷ (braid R dR.dual ≫ dR.ev) ⊗≫
          dR.coev ◁ (((M ≫ ((lunitInv S) ≫ (dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S) ≫ (𝟙 S ⊗ₘ dS.ev) ≫ (runit S)) ≫ N) ⊗ₘ 𝟙 dR.dual) ◁ (boxExitR dR.dual R dR.ev s).hom ≫ (k1 dR dS M N).hom ▷ ((braid R dR.dual ≫ dR.ev) ≫ s)) ⊗≫ 𝟙 _ := by
        rw [hex]
    _ = _ := by
        bicategory

end Cattrace.ShadowEvents
