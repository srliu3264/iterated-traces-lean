import Cattrace.Paper.DualTriangleEvents
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence

/-!
# `lem_dual_triangle_events_lower`: the opened `T_A ⊗ U` is `(△ ≫ splitLeftIso⁻¹) ⊗ U_{A*}` read on the events

The fourth bridging lemma of `Cattrace.Paper.DualTriangleEvents` (`def_dual_triangle_events_cells`): `dtbLT = dtbTriangleTensor ≪≫
lowerTriangleOpen d A* : U_{A⊗A*} ≅ C_1 ⊙ E_x` equals `dtbLTOfSplit`, the iso `△_A ≫ splitLeftIso⁻¹ : U_A ≅ P ⊙ Q` of
`lem_dual_triangle_compare` tensored with `U_{A*}` and read on the events through `rdtCmpC5`, `rdtCmpE6`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-! Local names for the 1-cells and the atomic 2-cells of the computation (file-local notation; `A`, `d` are the section's). -/

set_option hygiene false in
local notation "Gs₁" => (lunitInv A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Gs₂" => ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Gs₃" => (assoc A d.dual A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Gs₄" => ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Gs₅" => (runit A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Pq" => (((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) ≫ assoc A d.dual A) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Qq" => (((𝟙 A ⊗ₘ d.ev) ≫ runit A) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "LI" => (lunitInv (A ⊗ d.dual))
set_option hygiene false in
local notation "CU" => (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))
set_option hygiene false in
local notation "a₁" => (assoc A d.dual (A ⊗ d.dual))
set_option hygiene false in
local notation "a₂i" => (assocInv (A ⊗ d.dual) A d.dual)
set_option hygiene false in
local notation "aa" => (assoc A (d.dual ⊗ A) d.dual)
set_option hygiene false in
local notation "aai" => (assocInv A (d.dual ⊗ A) d.dual)
set_option hygiene false in
local notation "Ua" => (𝟙 A ⊗ₘ assoc d.dual A d.dual)
set_option hygiene false in
local notation "Uai" => (𝟙 A ⊗ₘ assocInv d.dual A d.dual)
set_option hygiene false in
local notation "a₀" => (assoc A (unitObj B) d.dual)
set_option hygiene false in
local notation "a₀i" => (assocInv A (unitObj B) d.dual)
set_option hygiene false in
local notation "UE" => (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual))
set_option hygiene false in
local notation "ULu" => (𝟙 A ⊗ₘ lunit d.dual)
set_option hygiene false in
local notation "C1" => (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))
set_option hygiene false in
local notation "ηh" => (assocUnit A (d.dual ⊗ A) d.dual).hom
set_option hygiene false in
local notation "wlUh" => (whiskerLeftEquivUnit A (assocUnit d.dual A d.dual)).hom
set_option hygiene false in
local notation "η₀h" => (assocUnit A (unitObj B) d.dual).hom
set_option hygiene false in
local notation "ε₀h" => (assocCounit A (unitObj B) d.dual).hom
set_option hygiene false in
local notation "εh" => (assocCounit A (d.dual ⊗ A) d.dual).hom
set_option hygiene false in
local notation "ε₂h" => (assocCounit (A ⊗ d.dual) A d.dual).hom
set_option hygiene false in
local notation "πh" => (pentagonator A d.dual A d.dual).hom
set_option hygiene false in
local notation "μh" => (middleTwoUnitor A d.dual).hom
set_option hygiene false in
local notation "nEh" => (assocNat (𝟙 A) d.ev (𝟙 d.dual)).hom
set_option hygiene false in
local notation "lITh" => (lunitInvTensor A d.dual).hom
set_option hygiene false in
local notation "nCi" => (assocInvNat d.coev (𝟙 A) (𝟙 d.dual)).inv
set_option hygiene false in
local notation "tIRh" => (tensorIdRight d.coev A d.dual).hom
set_option hygiene false in
local notation "tLC₁h" => (tensorLeftComp A (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual)).hom
set_option hygiene false in
local notation "tLC₂h" => (tensorLeftComp A (assocInv d.dual A d.dual) ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).hom
set_option hygiene false in
local notation "tQ" => (tensorRightComp (𝟙 A ⊗ₘ d.ev) (runit A) d.dual).inv
set_option hygiene false in
local notation "TP" => ((tensorFun B).map₂ ((α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A)).hom ×ₘ 𝟙 (𝟙 d.dual)) ≫
  (tensorRightComp (lunitInv A) ((d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) d.dual).inv ≫
  (lunitInv A ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) d.dual).inv)
set_option hygiene false in
local notation "ins" => ((assocUnit A (d.dual ⊗ A) d.dual).hom ⊗≫
  assoc A (d.dual ⊗ A) d.dual ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual A d.dual)).hom ▷ assocInv A (d.dual ⊗ A) d.dual))
set_option hygiene false in
local notation "Λ" => ((lunitInvTensor A d.dual).hom ▷ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ⊗≫
  lunitInv (A ⊗ d.dual) ◁ (assocInvNat d.coev (𝟙 A) (𝟙 d.dual)).inv ⊗≫
  lunitInv (A ⊗ d.dual) ◁ ((tensorIdRight d.coev A d.dual).hom ▷ assocInv (A ⊗ d.dual) A d.dual))
set_option hygiene false in
local notation "Π'" => ((assocInv (A ⊗ d.dual) A d.dual ◁ (pentagonator A d.dual A d.dual).hom) ▷
    ((𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual) ⊗≫
  ((assocCounit (A ⊗ d.dual) A d.dual).hom ▷ assoc A d.dual (A ⊗ d.dual)) ▷
    ((𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual))
set_option hygiene false in
local notation "Ψ" => (assocInv A (d.dual ⊗ A) d.dual ◁ (assocNat (𝟙 A) d.ev (𝟙 d.dual)).hom ⊗≫
  (assocCounit A (d.dual ⊗ A) d.dual).hom ▷ (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)))
set_option hygiene false in
local notation "Θ" => (Λ ▷ (Gs₃ ≫ (aa ≫ ((Ua ≫ Uai) ≫ aai))) ⊗≫ (LI ≫ CU) ◁ Π')
set_option hygiene false in
local notation "G" => (aai ◁ (Gs₄ ◁ η₀h) ⊗≫ Ψ ▷ a₀i)


set_option maxHeartbeats 1000000 in
/-- **Bridging lemma (△)**: `dtbLT d = dtbLTOfSplit d`.

**Proof.** The twin of `dtb_UT_eq` (`DualTriangleEvents.Upper`) with the roles of sources and sinks exchanged: both sides begin with
`(mapId (A, A*))⁻¹` and `⊗(△_A × 1)` (`dtbTriangleTensor`); after cancelling this prefix the claim is that `lowerTriangleOpen d A*`, which
opens the box `T_A ⊗ U_{A*}` into the source `C_1` on the top pair and the sink `E_x` under the top strand (the tensorator over the five
factors of `T_A = L• ⊙ (C ⊗ U_A) ⊙ a ⊙ (U_A ⊗ E) ⊙ R` and the unit-strand bookkeeping), equals `⊗(splitLeftIso⁻¹ × 1)` (the regrouping into
`P = L• ⊙ (C ⊗ U_A) ⊙ a` and `Q = (U_A ⊗ E) ⊙ R`), the tensorator over the two blocks, `dtbRgCancel'` inserting `rg' ⊙ rg`, and the
comparisons `rdtCmpC5⁻¹ : (P ⊗ U) ⊙ rg' ≅ C_1`, `rdtCmpE6⁻¹ : rg ⊙ (Q ⊗ U) ≅ E_x` (`srcRegroup`, `sinkRegroup`, `tensorLeftComp`, the
pseudonaturality of `a`, `middleTwoUnitor`). The tensorator over five factors is the tensorator over the two blocks followed by the
tensorators inside the blocks (the composition axiom of `⊗`), and the bookkeeping cells agree block by block; no non-invertible cell occurs,
so the identity is the coherence of the monoidal bicategory for the given words.

In Lean: after the common prefix is cancelled, `tensorRightComp_five_right` (`SlotUnitForms.TriangleCoherence`) turns the four
tensorators of `lowerTriangleOpen` into `⊗(splitLeftIso⁻¹ × 1)`, the tensorator of the two blocks and the tensorators inside the
blocks, which are those of `rdtCmpC5⁻¹`, `rdtCmpE6⁻¹`; `assocInvNat_inv_eq` (ibid.) writes the pseudonaturality of `a•` at
`(U_A, E, U_{A*})` as the mate of that of `a`, through the unit of `a` at `(A, I, A*)` and the counit at `(A, A* ⊗ A, A*`) — the
counit `rdtCmpE6` carries; `pentVar₂Mirror_hom` writes the mirrored pentagon as `π` conjugated by the unit of `a` at `(A, A* ⊗ A, A*)`
and the whiskered unit at `(A*, A, A*)` — the two cells `dtbRgCancel'` inserts — and the counit at `(A ⊗ A*, A, A*)` — the one
`srcRegroup` carries; the unit and counit of `a` at `(A, I, A*)` that remain cancel by the left triangle identity. Both sides are
then composites of the same cells, and six interchanges (`whisker_exchange`) bring the right side into the order of the left; the
glue is `bicategory`. ∎ -/
theorem dtb_LT_eq : dtbLT d = dtbLTOfSplit d := by
  unfold dtbLT dtbLTOfSplit dtbTriangleTensor
  rw [map₂Iso_prod_trans_left]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_left]
  unfold TwoDualizableData.lowerTriangleOpen
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp,
    Category.assoc]
  rw [reassoc_of% (tensorRightComp_five_right (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev)
    (runit A) d.dual)]
  dsimp only [TwoDualizableData.splitLeftIso, TwoDualizableData.splitP, TwoDualizableData.splitQ]
  simp only [Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.refl_hom]
  congr 1
  congr 1
  -- the right side: the comparison isos and the regrouping cell, unfolded
  unfold rdtCmpC5 rdtCmpE6 dtbRgCancel' srcRegroup varTgtFirst tensorRightComp₃
  dsimp only [dtbRg, dtbRg', dtbC1, dtbEx]
  -- the left side: the mate of the pseudonaturality of `a•`, the mirrored pentagon, the mirrored `μ`
  rw [assocInvNat_inv_eq (𝟙 A) d.ev (𝟙 d.dual), pentVar₂Mirror_hom]
  unfold middleTwoUnitorMirror varTgtFirst tensorLeftComp₃
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, bicategoricalIsoComp,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp,
    Category.comp_id]
  symm
  have T' : η₀h ▷ a₀ ⊗≫ a₀ ◁ ε₀h = (λ_ a₀).hom ≫ (ρ_ a₀).inv :=
    ((assocEquiv B).app (A, unitObj B, d.dual)).left_triangle_hom
  -- both sides are composites of the same cells; six interchanges and one triangle identity bring the right side into
  -- the order of the left
  calc _ = 𝟙 _ ⊗≫ (Pq ◁ (ins ▷ Qq) ≫ TP ▷ ((aa ≫ ((Ua ≫ Uai) ≫ aai)) ≫ Qq)) ⊗≫
          Λ ▷ (Gs₃ ≫ ((aa ≫ ((Ua ≫ Uai) ≫ aai)) ≫ Qq)) ⊗≫ (LI ≫ CU) ◁ (Π' ▷ Qq) ⊗≫
          C1 ◁ ((Uai ≫ aai) ◁ tQ) ⊗≫ C1 ◁ ((Uai ≫ aai) ◁ (Gs₄ ◁ μh)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ◁ nEh) ▷ ULu) ⊗≫ (C1 ≫ Uai) ◁ ((εh ▷ UE) ▷ ULu) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        bicategory
    -- (1) the tensorators of the first block before the regrouping cell
    _ = 𝟙 _ ⊗≫ (TP ▷ (𝟙 _ ≫ Qq) ≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ (ins ▷ Qq)) ⊗≫
          Λ ▷ (Gs₃ ≫ ((aa ≫ ((Ua ≫ Uai) ≫ aai)) ≫ Qq)) ⊗≫ (LI ≫ CU) ◁ (Π' ▷ Qq) ⊗≫
          C1 ◁ ((Uai ≫ aai) ◁ tQ) ⊗≫ C1 ◁ ((Uai ≫ aai) ◁ (Gs₄ ◁ μh)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ◁ nEh) ▷ ULu) ⊗≫ (C1 ≫ Uai) ◁ ((εh ▷ UE) ▷ ULu) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (2) the tensorator of the second block before the cells of the first
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ (ins ▷ Qq) ⊗≫
          (Θ ▷ Qq ≫ ((LI ≫ CU) ≫ ((𝟙 _ ≫ a₁) ≫ (Uai ≫ aai))) ◁ tQ) ⊗≫
          C1 ◁ ((Uai ≫ aai) ◁ (Gs₄ ◁ μh)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ◁ nEh) ▷ ULu) ⊗≫ (C1 ≫ Uai) ◁ ((εh ▷ UE) ▷ ULu) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ (ins ▷ Qq) ⊗≫
          (((Gs₁ ≫ Gs₂) ≫ (Gs₃ ≫ (aa ≫ ((Ua ≫ Uai) ≫ aai)))) ◁ tQ ≫ Θ ▷ (Gs₄ ≫ Gs₅)) ⊗≫
          C1 ◁ ((Uai ≫ aai) ◁ (Gs₄ ◁ μh)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ◁ nEh) ▷ ULu) ⊗≫ (C1 ≫ Uai) ◁ ((εh ▷ UE) ▷ ULu) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    -- (3) the same tensorator before the regrouping cell
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫
          (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ (ins ▷ Qq ≫ (aa ≫ ((Ua ≫ Uai) ≫ aai)) ◁ tQ) ⊗≫ Θ ▷ (Gs₄ ≫ Gs₅) ⊗≫
          C1 ◁ ((Uai ≫ aai) ◁ (Gs₄ ◁ μh)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ◁ nEh) ▷ ULu) ⊗≫ (C1 ≫ Uai) ◁ ((εh ▷ UE) ▷ ULu) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫
          (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ (𝟙 _ ◁ tQ ≫ ins ▷ (Gs₄ ≫ Gs₅)) ⊗≫ Θ ▷ (Gs₄ ≫ Gs₅) ⊗≫
          C1 ◁ ((Uai ≫ aai) ◁ (Gs₄ ◁ μh)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ◁ nEh) ▷ ULu) ⊗≫ (C1 ≫ Uai) ◁ ((εh ▷ UE) ▷ ULu) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    -- (4) the regrouping cell after the source's bookkeeping
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ tQ ⊗≫
          ((Gs₁ ≫ Gs₂) ◁ (Gs₃ ◁ (ins ▷ (Gs₄ ≫ Gs₅))) ≫
            Λ ▷ (Gs₃ ≫ ((aa ≫ ((Ua ≫ Uai) ≫ aai)) ≫ (Gs₄ ≫ Gs₅)))) ⊗≫
          (LI ≫ CU) ◁ (Π' ▷ (Gs₄ ≫ Gs₅)) ⊗≫ C1 ◁ ((Uai ≫ aai) ◁ (Gs₄ ◁ μh)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ◁ nEh) ▷ ULu) ⊗≫ (C1 ≫ Uai) ◁ ((εh ▷ UE) ▷ ULu) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ tQ ⊗≫
          (Λ ▷ (Gs₃ ≫ (𝟙 _ ≫ (Gs₄ ≫ Gs₅))) ≫ (LI ≫ (CU ≫ a₂i)) ◁ (Gs₃ ◁ (ins ▷ (Gs₄ ≫ Gs₅)))) ⊗≫
          (LI ≫ CU) ◁ (Π' ▷ (Gs₄ ≫ Gs₅)) ⊗≫ C1 ◁ ((Uai ≫ aai) ◁ (Gs₄ ◁ μh)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ◁ nEh) ▷ ULu) ⊗≫ (C1 ≫ Uai) ◁ ((εh ▷ UE) ▷ ULu) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (5) the unit and counit of `a` at `(A, I, A*)` inserted by the triangle identity
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ tQ ⊗≫ Λ ▷ (Gs₃ ≫ (𝟙 _ ≫ (Gs₄ ≫ Gs₅))) ⊗≫
          (LI ≫ (CU ≫ a₂i)) ◁ (Gs₃ ◁ (ins ▷ (Gs₄ ≫ Gs₅))) ⊗≫ (LI ≫ CU) ◁ (Π' ▷ (Gs₄ ≫ Gs₅)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ≫ Gs₄) ◁ μh) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ≫ Gs₄) ◁ (((λ_ a₀).hom ≫ (ρ_ a₀).inv) ▷ ULu)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ◁ nEh) ▷ ULu) ⊗≫ (C1 ≫ Uai) ◁ ((εh ▷ UE) ▷ ULu) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ tQ ⊗≫ Λ ▷ (Gs₃ ≫ (𝟙 _ ≫ (Gs₄ ≫ Gs₅))) ⊗≫
          (LI ≫ (CU ≫ a₂i)) ◁ (Gs₃ ◁ (ins ▷ (Gs₄ ≫ Gs₅))) ⊗≫ (LI ≫ CU) ◁ (Π' ▷ (Gs₄ ≫ Gs₅)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ≫ Gs₄) ◁ μh) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ≫ Gs₄) ◁ ((η₀h ▷ a₀ ⊗≫ a₀ ◁ ε₀h) ▷ ULu)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ◁ nEh) ▷ ULu) ⊗≫ (C1 ≫ Uai) ◁ ((εh ▷ UE) ▷ ULu) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        rw [← T']
    -- (6) the counit after the pseudonaturality of `a`
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ tQ ⊗≫ Λ ▷ (Gs₃ ≫ (𝟙 _ ≫ (Gs₄ ≫ Gs₅))) ⊗≫
          (LI ≫ (CU ≫ a₂i)) ◁ (Gs₃ ◁ (ins ▷ (Gs₄ ≫ Gs₅))) ⊗≫ (LI ≫ CU) ◁ (Π' ▷ (Gs₄ ≫ Gs₅)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ≫ Gs₄) ◁ μh) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ≫ Gs₄) ◁ ((η₀h ▷ a₀) ▷ ULu)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ≫ (Gs₄ ≫ a₀)) ◁ (ε₀h ▷ ULu) ≫ Ψ ▷ (𝟙 _ ≫ ULu)) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ tQ ⊗≫ Λ ▷ (Gs₃ ≫ (𝟙 _ ≫ (Gs₄ ≫ Gs₅))) ⊗≫
          (LI ≫ (CU ≫ a₂i)) ◁ (Gs₃ ◁ (ins ▷ (Gs₄ ≫ Gs₅))) ⊗≫ (LI ≫ CU) ◁ (Π' ▷ (Gs₄ ≫ Gs₅)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ≫ Gs₄) ◁ μh) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ≫ Gs₄) ◁ ((η₀h ▷ a₀) ▷ ULu)) ⊗≫
          (C1 ≫ Uai) ◁ (Ψ ▷ ((a₀i ≫ a₀) ≫ ULu) ≫ (𝟙 _ ≫ UE) ◁ (ε₀h ▷ ULu)) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (7) Stay's `μ` after the unit and the pseudonaturality of `a`
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ tQ ⊗≫ Λ ▷ (Gs₃ ≫ (𝟙 _ ≫ (Gs₄ ≫ Gs₅))) ⊗≫
          (LI ≫ (CU ≫ a₂i)) ◁ (Gs₃ ◁ (ins ▷ (Gs₄ ≫ Gs₅))) ⊗≫ (LI ≫ CU) ◁ (Π' ▷ (Gs₄ ≫ Gs₅)) ⊗≫
          (C1 ≫ Uai) ◁ ((aai ≫ (Gs₄ ≫ 𝟙 _)) ◁ μh ≫ G ▷ (a₀ ≫ ULu)) ⊗≫
          (C1 ≫ Uai) ◁ ((𝟙 _ ≫ UE) ◁ (ε₀h ▷ ULu)) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ TP ▷ (𝟙 _ ≫ Qq) ⊗≫ (Gs₁ ≫ (Gs₂ ≫ Gs₃)) ◁ tQ ⊗≫ Λ ▷ (Gs₃ ≫ (𝟙 _ ≫ (Gs₄ ≫ Gs₅))) ⊗≫
          (LI ≫ (CU ≫ a₂i)) ◁ (Gs₃ ◁ (ins ▷ (Gs₄ ≫ Gs₅))) ⊗≫ (LI ≫ CU) ◁ (Π' ▷ (Gs₄ ≫ Gs₅)) ⊗≫
          (C1 ≫ Uai) ◁ (G ▷ Gs₅ ≫ ((𝟙 _ ≫ UE) ≫ a₀i) ◁ μh) ⊗≫
          (C1 ≫ Uai) ◁ ((𝟙 _ ≫ UE) ◁ (ε₀h ▷ ULu)) ⊗≫
          (C1 ≫ Uai) ◁ tLC₁h ⊗≫ C1 ◁ tLC₂h ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end TwoDualizableData

end Cattrace
