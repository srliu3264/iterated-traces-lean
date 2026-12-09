import Cattrace.Paper.DualTriangleEvents
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence

/-!
# `lem_dual_triangle_events_upper`: the opened `T*_A ⊗ U` is `(△* ≫ splitRightIso⁻¹) ⊗ U_{A*}` read on the events

The third bridging lemma of `Cattrace.Paper.DualTriangleEvents` (`def_dual_triangle_events_cells`): `dtbUT = dtbTStarTensor ≪≫
upperTriangleOpen d A* : U_{A⊗A*} ≅ E*_8 ⊙ C*_7` equals `dtbUTOfSplit`, the iso `△*_A ≫ splitRightIso⁻¹ : U_A ≅ Q* ⊙ P*` of
`lem_dual_triangle_compare` tensored with `U_{A*}` and read on the events through `rdtCmpEy`, `rdtCmpC2`.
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
local notation "Fs₁" => (runitInv A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Fs₂" => ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Fs₃" => (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Fs₄" => ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Fs₅" => (lunit A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Rst" => ((assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)))
set_option hygiene false in
local notation "Pt" => ((assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Qt" => ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "UL" => (𝟙 A ⊗ₘ lunitInv d.dual)
set_option hygiene false in
local notation "UE" => (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual))
set_option hygiene false in
local notation "Ua" => (𝟙 A ⊗ₘ assoc d.dual A d.dual)
set_option hygiene false in
local notation "Uai" => (𝟙 A ⊗ₘ assocInv d.dual A d.dual)
set_option hygiene false in
local notation "aa" => (assoc A (d.dual ⊗ A) d.dual)
set_option hygiene false in
local notation "aai" => (assocInv A (d.dual ⊗ A) d.dual)
set_option hygiene false in
local notation "a₀" => (assoc A (unitObj B) d.dual)
set_option hygiene false in
local notation "a₀i" => (assocInv A (unitObj B) d.dual)
set_option hygiene false in
local notation "a₁i" => (assocInv A d.dual (A ⊗ d.dual))
set_option hygiene false in
local notation "aIi" => (assocInv (unitObj B) A d.dual)
set_option hygiene false in
local notation "CU" => (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual))
set_option hygiene false in
local notation "E8" => (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
set_option hygiene false in
local notation "C7" => (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))
set_option hygiene false in
local notation "ηh" => (assocUnit A (d.dual ⊗ A) d.dual).hom
set_option hygiene false in
local notation "ε₀h" => (assocCounit A (unitObj B) d.dual).hom
set_option hygiene false in
local notation "wlUh" => (whiskerLeftEquivUnit A (assocUnit d.dual A d.dual)).hom
set_option hygiene false in
local notation "μh" => (middleTwoUnitorRev A d.dual).hom
set_option hygiene false in
local notation "nh" => (assocNat (𝟙 A) d.evDual (𝟙 d.dual)).hom
set_option hygiene false in
local notation "πh" => (pentRev A d.dual A d.dual).hom
set_option hygiene false in
local notation "nCi" => (assocInvNat d.coevDual (𝟙 A) (𝟙 d.dual)).inv
set_option hygiene false in
local notation "tIRh" => (tensorIdRight d.coevDual A d.dual).hom
set_option hygiene false in
local notation "lTUh" => (leftTwoUnitorAssocInv A d.dual).hom
set_option hygiene false in
local notation "tLC₁h" => (tensorLeftComp A (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom
set_option hygiene false in
local notation "tLC₂h" => (tensorLeftComp A (lunitInv d.dual) ((d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).hom
set_option hygiene false in
local notation "tRC₁₂i" => (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual).inv
set_option hygiene false in
local notation "T₃" => ((tensorRightComp (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv ≫
  (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv)
set_option hygiene false in
local notation "Crest" => ((pentRev A d.dual A d.dual).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual)) ⊗≫
  assocInv A d.dual (A ⊗ d.dual) ◁ ((assocInvNat d.coevDual (𝟙 A) (𝟙 d.dual)).inv ▷ (lunit A ⊗ₘ 𝟙 d.dual)) ⊗≫
  assocInv A d.dual (A ⊗ d.dual) ◁ ((tensorIdRight d.coevDual A d.dual).hom ▷ (assocInv (unitObj B) A d.dual ≫ (lunit A ⊗ₘ 𝟙 d.dual))) ⊗≫
  assocInv A d.dual (A ⊗ d.dual) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ◁ (leftTwoUnitorAssocInv A d.dual).hom))
set_option hygiene false in
local notation "E₂" => ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ (tensorLeftComp A (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom ⊗≫
  (tensorLeftComp A (lunitInv d.dual) ((d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).hom)

set_option maxHeartbeats 1000000 in
/-- **Bridging lemma (△*)**: `dtbUT d = dtbUTOfSplit d`.

**Proof.** Both sides are isos `U_{A⊗A*} ≅ E*_8 ⊙ C*_7`; both begin with `(mapId (A, A*))⁻¹` followed by `⊗(△*_A × 1)` (`dtbTStarTensor`),
so after cancelling this common prefix the claim is `upperTriangleOpen d A* = (⊗(splitRightIso⁻¹ × 1)) ≪≫ (tensorRightComp Q* P* A*)⁻¹ ≪≫
(the regrouping cells) ≪≫ rdtCmpEy⁻¹ ▷ _ ≪≫ _ ◁ rdtCmpC2⁻¹` as isos `T*_A ⊗ U_{A*} ≅ E*_8 ⊙ C*_7`.

1. *The left side.* `upperTriangleOpen d R` (`NecklaceMoves`) opens the box `T*_A ⊗ U_R` into the source `E*` under the top strand and the
   sink `C*` on the top pair: it is the tensorator `(T*_A ⊗ U) ≅ ((U_A ⊗ E*) ⊙ (C* ⊗ U_A)) ⊗ U` read through `T*_A = R• ⊙ (U_A ⊗ E*) ⊙
   a• ⊙ (C* ⊗ U_A) ⊙ L` (`def_triangle_star`), the tensorator distributing `− ⊗ U_R` over the five factors, and the unit-strand
   bookkeeping (`tensorLeftComp`, `tensorIdLeft`, the pseudonaturality of `a` at `(U_A, E*, U_R)`, Stay's `μ` for `R• ⊗ U_R`).
2. *The right side.* `splitRightIso : Q* ⊙ P* ≅ T*_A` is the regrouping of the same five factors into `Q* = R• ⊙ (U_A ⊗ E*)` and
   `P* = a• ⊙ (C* ⊗ U_A) ⊙ L` (associators of `≫` only); so `⊗(splitRightIso⁻¹ × 1)` followed by the tensorator `(Q* ⊙ P*) ⊗ U ≅ (Q* ⊗ U) ⊙
   (P* ⊗ U)` is the tensorator of `T*_A ⊗ U` over the two blocks; `rdtCmpEy⁻¹ : (Q* ⊗ U_{A*}) ⊙ rg' ≅ E*_8` and `rdtCmpC2⁻¹ : rg ⊙ (P* ⊗ U_{A*})
   ≅ C*_7` are the same bookkeeping cells as in 1 for each block separately (`srcRegroup` for the source block, `sinkRegroup` for the sink
   block, `tensorLeftComp`, the pseudonaturality of `a`, `middleTwoUnitor`), and `dtbRgCancel'` removes `rg' ⊙ rg` between them.
3. *Closing.* The tensorator over five factors is the tensorator over the two blocks followed by the tensorators inside each block (the
   composition axiom of the pseudofunctor `⊗`, `tensorRightComp` of a composite); the per-strand bookkeeping cells of 1 are those of 2 by
   the same axioms and the pseudonaturality of `a` (no non-invertible cell occurs). Hence the two composites of constraint cells between the
   same words are equal by the coherence of the monoidal bicategory for the given words.

In Lean: after the common prefix is cancelled, `tensorRightComp_five_left` (`SlotUnitForms.TriangleCoherence`) turns the four
tensorators of `upperTriangleOpen` into `⊗(splitRightIso⁻¹ × 1)`, the tensorator of the two blocks and the tensorators inside the
blocks, which are those of `rdtCmpEy⁻¹`, `rdtCmpC2⁻¹`; `assocInvNat_inv_eq` (ibid.) writes the pseudonaturality of `a•` at
`(U_A, E*, U_{A*})` as the mate of that of `a`, through the unit of `a` at `(A, A* ⊗ A, A*)` — the one `dtbRgCancel'` inserts — and the
counit of `a` at `(A, I, A*)` — the one `middleTwoUnitorRev'` carries; `pentRevShift` is `pentRev` with the whiskered unit of `a` at
`(A*, A, A*)` inserted — the other half of `dtbRgCancel'`. Both sides are then composites of the same fourteen cells, and six
interchanges (`whisker_exchange`) bring the right side into the order of the left; the glue is `bicategory`. ∎ -/
theorem dtb_UT_eq : dtbUT d = dtbUTOfSplit d := by
  unfold dtbUT dtbUTOfSplit dtbTStarTensor
  rw [map₂Iso_prod_trans_left]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_left]
  unfold TwoDualizableData.upperTriangleOpen
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp,
    Category.assoc]
  rw [reassoc_of% (tensorRightComp_five_left (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A)
    (lunit A) d.dual)]
  dsimp only [TwoDualizableData.splitRightIso, TwoDualizableData.splitQStar, TwoDualizableData.splitPStar]
  simp only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.refl_hom]
  congr 1
  congr 1
  -- the right side: the comparison isos and the regrouping cell, unfolded
  unfold rdtCmpEy rdtCmpC2 dtbRgCancel' sinkRegroup middleTwoUnitorRev' varSrcLast tensorRightComp₃
  dsimp only [dtbRg, dtbRg', dtbE8, dtbC7]
  -- the left side: the mate of the pseudonaturality of `a•`, the shifted pentagon
  rw [assocInvNat_inv_eq]
  unfold pentRevShift varSrcFirst tensorLeftComp₃
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, Iso.symm_symm_eq,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, bicategoricalIsoComp,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp, Category.comp_id]
  symm
  -- both sides are composites of the same fourteen cells; six interchanges bring the right side into the left's order
  calc _ = 𝟙 _ ⊗≫ (Qt ◁ (ηh ▷ Pt ⊗≫ (aa ◁ (wlUh ▷ aai)) ▷ Pt) ≫ tRC₁₂i ▷ ((aa ≫ ((Ua ≫ Uai) ≫ aai)) ≫ Pt)) ⊗≫
          (Fs₁ ◁ (nh ▷ Ua)) ▷ ((Uai ≫ aai) ≫ Pt) ⊗≫ ((μh ▷ a₀) ▷ (UE ≫ Ua)) ▷ ((Uai ≫ aai) ≫ Pt) ⊗≫
          ((UL ◁ ε₀h) ▷ (UE ≫ Ua)) ▷ ((Uai ≫ aai) ≫ Pt) ⊗≫ (UL ◁ tLC₁h) ▷ ((Uai ≫ aai) ≫ Pt) ⊗≫
          tLC₂h ▷ ((Uai ≫ aai) ≫ Pt) ⊗≫ E8 ◁ ((Uai ≫ aai) ◁ T₃) ⊗≫ E8 ◁ (πh ▷ (Fs₄ ≫ Fs₅)) ⊗≫
          E8 ◁ (a₁i ◁ (nCi ▷ Fs₅)) ⊗≫ E8 ◁ (a₁i ◁ (tIRh ▷ (aIi ≫ Fs₅))) ⊗≫ E8 ◁ (a₁i ◁ (CU ◁ lTUh)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tRC₁₂i ▷ (𝟙 _ ≫ Pt) ≫ (Fs₁ ≫ Fs₂) ◁ (ηh ▷ Pt ⊗≫ (aa ◁ (wlUh ▷ aai)) ▷ Pt)) ⊗≫
          (Fs₁ ◁ (nh ▷ Ua)) ▷ ((Uai ≫ aai) ≫ Pt) ⊗≫ ((μh ▷ a₀) ▷ (UE ≫ Ua)) ▷ ((Uai ≫ aai) ≫ Pt) ⊗≫
          ((UL ◁ ε₀h) ▷ (UE ≫ Ua)) ▷ ((Uai ≫ aai) ≫ Pt) ⊗≫ (UL ◁ tLC₁h) ▷ ((Uai ≫ aai) ≫ Pt) ⊗≫
          tLC₂h ▷ ((Uai ≫ aai) ≫ Pt) ⊗≫ E8 ◁ ((Uai ≫ aai) ◁ T₃) ⊗≫ E8 ◁ (πh ▷ (Fs₄ ≫ Fs₅)) ⊗≫
          E8 ◁ (a₁i ◁ (nCi ▷ Fs₅)) ⊗≫ E8 ◁ (a₁i ◁ (tIRh ▷ (aIi ≫ Fs₅))) ⊗≫ E8 ◁ (a₁i ◁ (CU ◁ lTUh)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (2) the tensorators of the second block before the cells of the first
    _ = 𝟙 _ ⊗≫ tRC₁₂i ▷ (𝟙 _ ≫ Pt) ⊗≫ (Fs₁ ≫ Fs₂) ◁ (ηh ▷ Pt ⊗≫ (aa ◁ (wlUh ▷ aai)) ▷ Pt) ⊗≫
          ((Fs₁ ◁ (nh ▷ Ua) ⊗≫ (μh ▷ a₀) ▷ (UE ≫ Ua) ⊗≫ (UL ◁ ε₀h) ▷ (UE ≫ Ua) ⊗≫ UL ◁ tLC₁h ⊗≫ tLC₂h) ▷
              ((Uai ≫ aai) ≫ Pt) ≫
            E8 ◁ ((Uai ≫ aai) ◁ T₃)) ⊗≫
          E8 ◁ (πh ▷ (Fs₄ ≫ Fs₅)) ⊗≫ E8 ◁ (a₁i ◁ (nCi ▷ Fs₅)) ⊗≫ E8 ◁ (a₁i ◁ (tIRh ▷ (aIi ≫ Fs₅))) ⊗≫
          E8 ◁ (a₁i ◁ (CU ◁ lTUh)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ tRC₁₂i ▷ (𝟙 _ ≫ Pt) ⊗≫ (Fs₁ ≫ Fs₂) ◁ (ηh ▷ Pt ⊗≫ (aa ◁ (wlUh ▷ aai)) ▷ Pt) ⊗≫
          ((Fs₁ ≫ ((Fs₂ ≫ aa) ≫ Ua)) ◁ ((Uai ≫ aai) ◁ T₃) ≫
            (Fs₁ ◁ (nh ▷ Ua) ⊗≫ (μh ▷ a₀) ▷ (UE ≫ Ua) ⊗≫ (UL ◁ ε₀h) ▷ (UE ≫ Ua) ⊗≫ UL ◁ tLC₁h ⊗≫ tLC₂h) ▷
              ((Uai ≫ aai) ≫ Rst)) ⊗≫
          E8 ◁ (πh ▷ (Fs₄ ≫ Fs₅)) ⊗≫ E8 ◁ (a₁i ◁ (nCi ▷ Fs₅)) ⊗≫ E8 ◁ (a₁i ◁ (tIRh ▷ (aIi ≫ Fs₅))) ⊗≫
          E8 ◁ (a₁i ◁ (CU ◁ lTUh)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    -- (3) the same tensorators before the regrouping cell
    _ = 𝟙 _ ⊗≫ tRC₁₂i ▷ (𝟙 _ ≫ Pt) ⊗≫
          (Fs₁ ≫ Fs₂) ◁ ((ηh ⊗≫ aa ◁ (wlUh ▷ aai)) ▷ Pt ≫ (aa ≫ ((Ua ≫ Uai) ≫ aai)) ◁ T₃) ⊗≫
          (Fs₁ ◁ (nh ▷ Ua) ⊗≫ (μh ▷ a₀) ▷ (UE ≫ Ua) ⊗≫ (UL ◁ ε₀h) ▷ (UE ≫ Ua) ⊗≫ UL ◁ tLC₁h ⊗≫ tLC₂h) ▷
            ((Uai ≫ aai) ≫ Rst) ⊗≫
          E8 ◁ (πh ▷ (Fs₄ ≫ Fs₅)) ⊗≫ E8 ◁ (a₁i ◁ (nCi ▷ Fs₅)) ⊗≫ E8 ◁ (a₁i ◁ (tIRh ▷ (aIi ≫ Fs₅))) ⊗≫
          E8 ◁ (a₁i ◁ (CU ◁ lTUh)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ tRC₁₂i ▷ (𝟙 _ ≫ Pt) ⊗≫
          (Fs₁ ≫ Fs₂) ◁ (𝟙 _ ◁ T₃ ≫ (ηh ⊗≫ aa ◁ (wlUh ▷ aai)) ▷ Rst) ⊗≫
          (Fs₁ ◁ (nh ▷ Ua) ⊗≫ (μh ▷ a₀) ▷ (UE ≫ Ua) ⊗≫ (UL ◁ ε₀h) ▷ (UE ≫ Ua) ⊗≫ UL ◁ tLC₁h ⊗≫ tLC₂h) ▷
            ((Uai ≫ aai) ≫ Rst) ⊗≫
          E8 ◁ (πh ▷ (Fs₄ ≫ Fs₅)) ⊗≫ E8 ◁ (a₁i ◁ (nCi ▷ Fs₅)) ⊗≫ E8 ◁ (a₁i ◁ (tIRh ▷ (aIi ≫ Fs₅))) ⊗≫
          E8 ◁ (a₁i ◁ (CU ◁ lTUh)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    -- (4) the tensorators of the first block's result after the cells of the second
    _ = 𝟙 _ ⊗≫ tRC₁₂i ▷ (𝟙 _ ≫ Pt) ⊗≫ (Fs₁ ≫ Fs₂) ◁ T₃ ⊗≫
          (Fs₁ ≫ Fs₂) ◁ ((ηh ⊗≫ aa ◁ (wlUh ▷ aai)) ▷ Rst) ⊗≫
          (Fs₁ ◁ (nh ▷ Ua) ⊗≫ (μh ▷ a₀) ▷ (UE ≫ Ua) ⊗≫ (UL ◁ ε₀h) ▷ (UE ≫ Ua)) ▷ ((Uai ≫ aai) ≫ Rst) ⊗≫
          (E₂ ▷ ((Uai ≫ (aai ≫ Fs₃)) ≫ (Fs₄ ≫ Fs₅)) ≫ E8 ◁ Crest) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ tRC₁₂i ▷ (𝟙 _ ≫ Pt) ⊗≫ (Fs₁ ≫ Fs₂) ◁ T₃ ⊗≫
          (Fs₁ ≫ Fs₂) ◁ ((ηh ⊗≫ aa ◁ (wlUh ▷ aai)) ▷ Rst) ⊗≫
          (Fs₁ ◁ (nh ▷ Ua) ⊗≫ (μh ▷ a₀) ▷ (UE ≫ Ua) ⊗≫ (UL ◁ ε₀h) ▷ (UE ≫ Ua)) ▷ ((Uai ≫ aai) ≫ Rst) ⊗≫
          ((UL ≫ (UE ≫ Ua)) ◁ Crest ≫ E₂ ▷ C7) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    -- (5) the whiskered unit after the cells on the first block
    _ = 𝟙 _ ⊗≫ tRC₁₂i ▷ (𝟙 _ ≫ Pt) ⊗≫ (Fs₁ ≫ Fs₂) ◁ T₃ ⊗≫ (Fs₁ ≫ Fs₂) ◁ (ηh ▷ Rst) ⊗≫
          ((Fs₁ ≫ (Fs₂ ≫ aa)) ◁ ((wlUh ▷ aai) ▷ Rst) ≫
            (Fs₁ ◁ nh ⊗≫ (μh ▷ a₀) ▷ UE ⊗≫ (UL ◁ ε₀h) ▷ UE) ▷ (((Ua ≫ Uai) ≫ aai) ≫ Rst)) ⊗≫
          (UL ≫ (UE ≫ Ua)) ◁ Crest ⊗≫ E₂ ▷ C7 ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ tRC₁₂i ▷ (𝟙 _ ≫ Pt) ⊗≫ (Fs₁ ≫ Fs₂) ◁ T₃ ⊗≫ (Fs₁ ≫ Fs₂) ◁ (ηh ▷ Rst) ⊗≫
          ((Fs₁ ◁ nh ⊗≫ (μh ▷ a₀) ▷ UE ⊗≫ (UL ◁ ε₀h) ▷ UE) ▷ ((𝟙 _ ≫ aai) ≫ Rst) ≫
            ((UL ≫ 𝟙 _) ≫ UE) ◁ ((wlUh ▷ aai) ▷ Rst)) ⊗≫
          (UL ≫ (UE ≫ Ua)) ◁ Crest ⊗≫ E₂ ▷ C7 ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- (6) Stay's `μ` before the unit and the pseudonaturality of `a`
    _ = 𝟙 _ ⊗≫ tRC₁₂i ▷ (𝟙 _ ≫ Pt) ⊗≫ (Fs₁ ≫ Fs₂) ◁ T₃ ⊗≫
          (Fs₁ ◁ (Fs₂ ◁ (ηh ▷ Rst) ⊗≫ nh ▷ (aai ≫ Rst)) ≫ μh ▷ ((a₀ ≫ UE) ≫ (aai ≫ Rst))) ⊗≫
          ((UL ◁ ε₀h) ▷ UE) ▷ (aai ≫ Rst) ⊗≫ ((UL ≫ 𝟙 _) ≫ UE) ◁ ((wlUh ▷ aai) ▷ Rst) ⊗≫
          (UL ≫ (UE ≫ Ua)) ◁ Crest ⊗≫ E₂ ▷ C7 ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ tRC₁₂i ▷ (𝟙 _ ≫ Pt) ⊗≫ (Fs₁ ≫ Fs₂) ◁ T₃ ⊗≫
          (μh ▷ (Fs₂ ≫ (𝟙 _ ≫ Rst)) ≫ (UL ≫ a₀i) ◁ (Fs₂ ◁ (ηh ▷ Rst) ⊗≫ nh ▷ (aai ≫ Rst))) ⊗≫
          ((UL ◁ ε₀h) ▷ UE) ▷ (aai ≫ Rst) ⊗≫ ((UL ≫ 𝟙 _) ≫ UE) ◁ ((wlUh ▷ aai) ▷ Rst) ⊗≫
          (UL ≫ (UE ≫ Ua)) ◁ Crest ⊗≫ E₂ ▷ C7 ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end TwoDualizableData

end Cattrace
