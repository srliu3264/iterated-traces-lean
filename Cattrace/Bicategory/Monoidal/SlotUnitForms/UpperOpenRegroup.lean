import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat

/-!
# The slot bricks at the closed slot, part `UpperOpenRegroup`: the opened upper triangle against the regroup bricks

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G2, 2026-10-26). The opening `upperTriangleOpen d R :
T*_A ⊗ U_R ≅ E*_8(R) ⊙ C*_7(R)` (`NecklaceMoves`, G3's seven pieces) read on the regroup bricks of the walk programs, the
bricks the generated γ₁ slot squares (`srcAcrossWR`, `sinkAcrossCrossAbove`) are built from:

* `upperTriangleOpen_eq_regroup`: `upperTriangleOpen d R` is the re-association `T*_A ≅ Q* ⊙ P*` under `− ⊗ U_R`
  (`splitRightIso⁻¹` of `TriangleAdjunction`, written out), the tensorator `(Q* ⊙ P*) ⊗ U_R ≅ (Q* ⊗ U_R) ⊙ (P* ⊗ U_R)`, the
  insertion of `srcNest ⊙ srcNestInv` by `srcNestCounit⁻¹`, then `srcRegroupR⁻¹ : (Q* ⊗ U_R) ⊙ srcNest ≅ E*_8(R)` on the
  first block and `sinkRegroup⁻¹ : srcNestInv ⊙ (P* ⊗ U_R) ≅ C*_7(R)` on the second. This is `dtb_UT_eq` of
  `Cattrace.Paper.DualTriangleEvents.Upper` (G4) at a general rest `R` in place of `A*` and without the unit prefix
  `△* ⊗ U`; the proof is that proof: `tensorRightComp_five_left` turns the four tensorators of the opening into the
  re-association, the tensorator of the two blocks and the tensorators inside the blocks, `assocInvNat_inv_eq` writes the
  pseudonaturality of `a•` at `(U_A, E*, U_R)` as the mate of that of `a` (the unit of `a` at `(A, A* ⊗ A, R)` inserted by
  `srcNestCounit⁻¹`, the counit at `(A, I, R)` carried by `middleTwoUnitorRev'`), `pentRevShift` is `pentRev` with the
  whiskered unit of `a` at `(A*, A, R)` inserted; six interchanges and `bicategory`.
* `srcNestCounit_eq_unit`: `srcNestCounit` as the two units of `a` with the structural glue (the iso form of ZsOpen's
  `srcNestCounit_hom_eq`; the cell `dtbRgCancel'` of `DualTriangleEvents` at a general rest).
* `regroupCancel_eq_srcNestCounit`, `sinkUnregroup_eq_srcNestCounit`: the bookkeeping cell `regroupCancel` of the sink
  brick `sinkUnregroup` is `srcNestCounit` (`regroupCancel_eq_cell`, the uniqueness of the bookkeeping), so `sinkUnregroup`
  is `srcNestCounit⁻¹` inserted and `sinkRegroup⁻¹`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `srcNestCounit z₁ z₂ r Y : Φ_Y ⊙ Φ_Y• ≅ U` is the unit of `a` at `(z₁, z₂ ⊗ r, Y)` and the whiskered unit at `(z₂, r, Y)`
(`whiskerLeftEquivUnit`), read backwards, with the structural glue (the iso form of `srcNestCounit_hom_eq`). -/
theorem srcNestCounit_eq_unit (z₁ z₂ r Y : B) :
    srcNestCounit z₁ z₂ r Y =
      α_ _ _ _ ≪≫
        whiskerLeftIso (assoc z₁ (z₂ ⊗ r) Y) ((α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerLeftEquivUnit z₁ (assocUnit z₂ r Y)).symm (assocInv z₁ (z₂ ⊗ r) Y) ≪≫ λ_ _) ≪≫
        (assocUnit z₁ (z₂ ⊗ r) Y).symm := by
  ext
  rw [srcNestCounit_hom_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The bookkeeping cell `regroupCancel y₁ y₂ r T : Φ_T ⊙ Φ_T• ≅ U` of the sink brick is `srcNestCounit`: its formal cell
(`regroupCancel_eq_cell`) evaluates to the two units of `a` with the structural glue. -/
theorem regroupCancel_eq_srcNestCounit (y₁ y₂ r T : B) :
    regroupCancel y₁ y₂ r T = srcNestCounit y₁ y₂ r T := by
  -- the formal cell evaluated, with the 1-cells written out (the evaluation is definitional)
  have hc : regroupCancel y₁ y₂ r T =
      α_ (assoc y₁ (y₂ ⊗ r) T) (𝟙 y₁ ⊗ₘ assoc y₂ r T) ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T) ≪≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ r) T)
          (α_ (𝟙 y₁ ⊗ₘ assoc y₂ r T) (𝟙 y₁ ⊗ₘ assocInv y₂ r T) (assocInv y₁ (y₂ ⊗ r) T)).symm ≪≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ r) T)
          (whiskerRightIso (tensorLeftComp y₁ (assoc y₂ r T) (assocInv y₂ r T)) (assocInv y₁ (y₂ ⊗ r) T)) ≪≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ r) T)
          (whiskerRightIso (tlWhisk y₁ (assocUnit y₂ r T).symm) (assocInv y₁ (y₂ ⊗ r) T)) ≪≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ r) T)
          (whiskerRightIso ((tensorFun B).mapId (y₁, (y₂ ⊗ r) ⊗ T)) (assocInv y₁ (y₂ ⊗ r) T)) ≪≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ r) T) (λ_ (assocInv y₁ (y₂ ⊗ r) T)) ≪≫
        (assocUnit y₁ (y₂ ⊗ r) T).symm := by
    rw [regroupCancel_eq_cell]; rfl
  rw [hc, srcNestCounit_eq_unit]
  ext
  simp only [whiskerLeftEquivUnit, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]

/-- `sinkUnregroup F r U` with its bookkeeping cell read as `srcNestCounit`: `(P ⊗ U) ≅ Φ ⊙ Φ• ⊙ (P ⊗ U)` by the counit
backwards, then `sinkRegroup⁻¹` on `Φ• ⊙ (P ⊗ U)`. -/
theorem sinkUnregroup_eq_srcNestCounit {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r U : B) :
    sinkUnregroup F r U =
      (λ_ _).symm ≪≫ whiskerRightIso (srcNestCounit y₁ y₂ r U).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (sinkRegroup F r U).symm := by
  unfold sinkUnregroup
  rw [regroupCancel_eq_srcNestCounit]

end BraidedMonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : TwoDualizableData A) (R : B)

/-! Local names for the 1-cells and the atomic 2-cells of the computation (file-local notation; `A`, `d`, `R` are the
section's), those of `Cattrace.Paper.DualTriangleEvents.Upper` with the rest `A*` replaced by `R`. -/

set_option hygiene false in
local notation "Fs₁" => (runitInv A ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Fs₂" => ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Fs₃" => (assocInv A d.dual A ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Fs₄" => ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Fs₅" => (lunit A ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Rst" => ((assocInv A d.dual A ⊗ₘ 𝟙 R) ≫ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R) ≫ (lunit A ⊗ₘ 𝟙 R)))
set_option hygiene false in
local notation "Pt" => ((assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Qt" => ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "UL" => (𝟙 A ⊗ₘ lunitInv R)
set_option hygiene false in
local notation "UE" => (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 R))
set_option hygiene false in
local notation "Ua" => (𝟙 A ⊗ₘ assoc d.dual A R)
set_option hygiene false in
local notation "Uai" => (𝟙 A ⊗ₘ assocInv d.dual A R)
set_option hygiene false in
local notation "aa" => (assoc A (d.dual ⊗ A) R)
set_option hygiene false in
local notation "aai" => (assocInv A (d.dual ⊗ A) R)
set_option hygiene false in
local notation "a₀" => (assoc A (unitObj B) R)
set_option hygiene false in
local notation "a₀i" => (assocInv A (unitObj B) R)
set_option hygiene false in
local notation "a₁i" => (assocInv A d.dual (A ⊗ R))
set_option hygiene false in
local notation "aIi" => (assocInv (unitObj B) A R)
set_option hygiene false in
local notation "CU" => (d.coevDual ⊗ₘ 𝟙 (A ⊗ R))
set_option hygiene false in
local notation "E8" => (𝟙 A ⊗ₘ (lunitInv R ≫ (d.evDual ⊗ₘ 𝟙 R) ≫ assoc d.dual A R))
set_option hygiene false in
local notation "C7" => (assocInv A d.dual (A ⊗ R) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ R)) ≫ lunit (A ⊗ R))
set_option hygiene false in
local notation "ηh" => (assocUnit A (d.dual ⊗ A) R).hom
set_option hygiene false in
local notation "ε₀h" => (assocCounit A (unitObj B) R).hom
set_option hygiene false in
local notation "wlUh" => (whiskerLeftEquivUnit A (assocUnit d.dual A R)).hom
set_option hygiene false in
local notation "μh" => (middleTwoUnitorRev A R).hom
set_option hygiene false in
local notation "nh" => (assocNat (𝟙 A) d.evDual (𝟙 R)).hom
set_option hygiene false in
local notation "πh" => (pentRev A d.dual A R).hom
set_option hygiene false in
local notation "nCi" => (assocInvNat d.coevDual (𝟙 A) (𝟙 R)).inv
set_option hygiene false in
local notation "tIRh" => (tensorIdRight d.coevDual A R).hom
set_option hygiene false in
local notation "lTUh" => (leftTwoUnitorAssocInv A R).hom
set_option hygiene false in
local notation "tLC₁h" => (tensorLeftComp A (d.evDual ⊗ₘ 𝟙 R) (assoc d.dual A R)).hom
set_option hygiene false in
local notation "tLC₂h" => (tensorLeftComp A (lunitInv R) ((d.evDual ⊗ₘ 𝟙 R) ≫ assoc d.dual A R)).hom
set_option hygiene false in
local notation "tRC₁₂i" => (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) R).inv
set_option hygiene false in
local notation "T₃" => ((tensorRightComp (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) R).inv ≫
  (assocInv A d.dual A ⊗ₘ 𝟙 R) ◁ (tensorRightComp (d.coevDual ⊗ₘ 𝟙 A) (lunit A) R).inv)
set_option hygiene false in
local notation "Crest" => ((pentRev A d.dual A R).hom ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R) ≫ (lunit A ⊗ₘ 𝟙 R)) ⊗≫
  assocInv A d.dual (A ⊗ R) ◁ ((assocInvNat d.coevDual (𝟙 A) (𝟙 R)).inv ▷ (lunit A ⊗ₘ 𝟙 R)) ⊗≫
  assocInv A d.dual (A ⊗ R) ◁ ((tensorIdRight d.coevDual A R).hom ▷ (assocInv (unitObj B) A R ≫ (lunit A ⊗ₘ 𝟙 R))) ⊗≫
  assocInv A d.dual (A ⊗ R) ◁ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ R)) ◁ (leftTwoUnitorAssocInv A R).hom))
set_option hygiene false in
local notation "E₂" => ((𝟙 A ⊗ₘ lunitInv R) ◁ (tensorLeftComp A (d.evDual ⊗ₘ 𝟙 R) (assoc d.dual A R)).hom ⊗≫
  (tensorLeftComp A (lunitInv R) ((d.evDual ⊗ₘ 𝟙 R) ≫ assoc d.dual A R)).hom)

set_option maxHeartbeats 1000000 in
/-- **The opened upper triangle on the regroup bricks.** `upperTriangleOpen d R : T*_A ⊗ U_R ≅ E*_8(R) ⊙ C*_7(R)` is: the
re-association `T*_A ≅ Q* ⊙ P*` (`Q* = R• ⊙ (U_A ⊗ E*)`, `P* = a• ⊙ (C* ⊗ U_A) ⊙ L`; `splitRightIso⁻¹`) under `− ⊗ U_R`, the
tensorator `(Q* ⊙ P*) ⊗ U_R ≅ (Q* ⊗ U_R) ⊙ (P* ⊗ U_R)`, the insertion of `Φ_R ⊙ Φ_R•` (`srcNestCounit⁻¹`), then
`srcRegroupR⁻¹ : (Q* ⊗ U_R) ⊙ Φ_R ≅ E*_8(R)` and `sinkRegroup⁻¹ : Φ_R• ⊙ (P* ⊗ U_R) ≅ C*_7(R)` — `dtb_UT_eq`
(`Cattrace.Paper.DualTriangleEvents.Upper`) at the rest `R`.

**Proof** (that of `dtb_UT_eq`, with `A*` replaced by `R`). `tensorRightComp_five_left` (`TriangleCoherence`) turns the four
tensorators of `upperTriangleOpen` into the re-association, the tensorator of the two blocks and the tensorators inside the
blocks, which are those of `srcRegroupR⁻¹`, `sinkRegroup⁻¹`; `assocInvNat_inv_eq` (ibid.) writes the pseudonaturality of `a•`
at `(U_A, E*, U_R)` as the mate of that of `a`, through the unit of `a` at `(A, A* ⊗ A, R)` — the one `srcNestCounit⁻¹`
inserts — and the counit of `a` at `(A, I, R)` — the one `middleTwoUnitorRev'` carries; `pentRevShift` is `pentRev` with the
whiskered unit of `a` at `(A*, A, R)` inserted — the other half of `srcNestCounit⁻¹`. Both sides are then composites of the
same fourteen cells, and six interchanges (`whisker_exchange`) bring the right side into the order of the left; the glue is
`bicategory`. -/
theorem upperTriangleOpen_eq_regroup :
    d.upperTriangleOpen R =
      (tensorFun B).map₂Iso (Iso.prod
          (α_ ((runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A) (lunit A) ≪≫
            α_ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))
          (Iso.refl (𝟙 R))) ≪≫
        (tensorRightComp (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) (assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) R).symm ≪≫
        whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (srcNestCounit A d.dual A R).symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (srcRegroupR d.evDual A R).symm _ ≪≫
        whiskerLeftIso _ (sinkRegroup d.coevDual A R).symm := by
  rw [srcNestCounit_eq_unit]
  ext
  unfold TwoDualizableData.upperTriangleOpen
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp,
    Category.assoc]
  rw [reassoc_of% (tensorRightComp_five_left (runitInv A) (𝟙 A ⊗ₘ d.evDual) (assocInv A d.dual A) (d.coevDual ⊗ₘ 𝟙 A)
    (lunit A) R)]
  simp only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  congr 1
  congr 1
  -- the right side: the regroup bricks and the counit, unfolded
  unfold srcRegroupR sinkRegroup middleTwoUnitorRev' varSrcLast tensorRightComp₃
  dsimp only [srcNest, srcNestInv]
  -- the left side: the mate of the pseudonaturality of `a•`, the shifted pentagon
  rw [assocInvNat_inv_eq (𝟙 A) d.evDual (𝟙 R)]
  unfold pentRevShift varSrcFirst tensorLeftComp₃
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_symm_eq,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, bicategoricalIsoComp,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.comp_id]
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
