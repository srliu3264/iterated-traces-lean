import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenRegroup

/-!
# The slot bricks at the closed slot, part `LowerOpenRegroup`: the opened lower triangle against the regroup bricks

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3, a1c63, 2026-10-26); the lower twin of G2's
`UpperOpenRegroup`. The opening `lowerTriangleOpen d R : T_A ⊗ U_R ≅ C_1(R) ⊙ E_x(R)` (`NecklaceMoves`) read on the
regroup bricks:

* `sinkRegroupR`: the sink on `(y₁, y₂)` at the bottom of the rest `T` under the strand `W` regrouped onto `W` (the twin
  of `srcRegroupR`; `Cattrace.Paper.DualTriangleEvents.rdtCmpE6` at a general rest, the same cells).
* `lowerTriangleOpen_eq_regroup`: `lowerTriangleOpen d R` is the re-association `T_A ≅ P ⊙ Q` under `− ⊗ U_R`
  (`splitLeftIso⁻¹` of `TriangleAdjunction`, written out), the tensorator `(P ⊙ Q) ⊗ U_R ≅ (P ⊗ U_R) ⊙ (Q ⊗ U_R)`, the
  insertion of `Φ ⊙ Φ•` by `srcNestCounit⁻¹`, then `srcRegroup⁻¹ : (P ⊗ U_R) ⊙ Φ ≅ C_1(R)` on the first block and
  `sinkRegroupR⁻¹ : Φ• ⊙ (Q ⊗ U_R) ≅ E_x(R)` on the second. This is `dtb_LT_eq` of `Cattrace.Paper.DualTriangleEvents.Lower`
  (G4) at a general rest `R` in place of `A*` and without the unit prefix `△ ⊗ U`; the proof is that proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- A sink on `(y₁, y₂)` at the bottom of the rest `T` under the strand `W` regrouped onto `W` (the twin of `srcRegroupR`,
the mirror of `sinkRegroup`): `U_W ⊗ (a• ⊙ (F ⊗ U_T) ⊙ L_T) ≅ Φ• ⊙ (((U_W ⊗ F) ⊙ R_W) ⊗ U_T)` — `tensorLeftComp` twice,
the naturality of `a` at `(U_W, F, U_T)` through the counit of `a` at `(W, y₁ ⊗ y₂, T)`, Stay's `μ_{W,T}`
(`middleTwoUnitor`), the tensorator. `Cattrace.Paper.DualTriangleEvents.rdtCmpE6 d` is `sinkRegroupR d.ev A d.dual`. -/
def sinkRegroupR {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (W T : B) :
    𝟙 W ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T) ≅
      srcNestInv W y₁ y₂ T ≫ (((𝟙 W ⊗ₘ F) ≫ runit W) ⊗ₘ 𝟙 T) :=
  (tensorLeftComp W (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).symm ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ assocInv y₁ y₂ T) (tensorLeftComp W (F ⊗ₘ 𝟙 T) (lunit T)).symm ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ assocInv y₁ y₂ T)
      (whiskerRightIso (varTgtFirst (assocCounit W (y₁ ⊗ y₂) T) (assocNat (𝟙 W) F (𝟙 T))).symm
        (𝟙 W ⊗ₘ lunit T)) ≪⊗≫
    whiskerLeftIso (srcNestInv W y₁ y₂ T) (whiskerLeftIso ((𝟙 W ⊗ₘ F) ⊗ₘ 𝟙 T) (middleTwoUnitor W T).symm) ≪⊗≫
    whiskerLeftIso (srcNestInv W y₁ y₂ T) (tensorRightComp (𝟙 W ⊗ₘ F) (runit W) T) ≪⊗≫ Iso.refl _

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : TwoDualizableData A) (R : B)

/-! Local names for the 1-cells and the atomic 2-cells of the computation (file-local notation; `A`, `d`, `R` are the
section's): those of `Cattrace.Paper.DualTriangleEvents.Lower` with the rest `A*` replaced by `R`. -/

set_option hygiene false in
local notation "Gs₁" => (lunitInv A ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Gs₂" => ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Gs₃" => (assoc A d.dual A ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Gs₄" => ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Gs₅" => (runit A ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Pq" => (((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) ≫ assoc A d.dual A) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "Qq" => (((𝟙 A ⊗ₘ d.ev) ≫ runit A) ⊗ₘ 𝟙 R)
set_option hygiene false in
local notation "LI" => (lunitInv (A ⊗ R))
set_option hygiene false in
local notation "CU" => (d.coev ⊗ₘ 𝟙 (A ⊗ R))
set_option hygiene false in
local notation "a₁" => (assoc A d.dual (A ⊗ R))
set_option hygiene false in
local notation "a₂i" => (assocInv (A ⊗ d.dual) A R)
set_option hygiene false in
local notation "aa" => (assoc A (d.dual ⊗ A) R)
set_option hygiene false in
local notation "aai" => (assocInv A (d.dual ⊗ A) R)
set_option hygiene false in
local notation "Ua" => (𝟙 A ⊗ₘ assoc d.dual A R)
set_option hygiene false in
local notation "Uai" => (𝟙 A ⊗ₘ assocInv d.dual A R)
set_option hygiene false in
local notation "a₀" => (assoc A (unitObj B) R)
set_option hygiene false in
local notation "a₀i" => (assocInv A (unitObj B) R)
set_option hygiene false in
local notation "UE" => (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 R))
set_option hygiene false in
local notation "ULu" => (𝟙 A ⊗ₘ lunit R)
set_option hygiene false in
local notation "C1" => (lunitInv (A ⊗ R) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ R)) ≫ assoc A d.dual (A ⊗ R))
set_option hygiene false in
local notation "ηh" => (assocUnit A (d.dual ⊗ A) R).hom
set_option hygiene false in
local notation "wlUh" => (whiskerLeftEquivUnit A (assocUnit d.dual A R)).hom
set_option hygiene false in
local notation "η₀h" => (assocUnit A (unitObj B) R).hom
set_option hygiene false in
local notation "ε₀h" => (assocCounit A (unitObj B) R).hom
set_option hygiene false in
local notation "εh" => (assocCounit A (d.dual ⊗ A) R).hom
set_option hygiene false in
local notation "ε₂h" => (assocCounit (A ⊗ d.dual) A R).hom
set_option hygiene false in
local notation "πh" => (pentagonator A d.dual A R).hom
set_option hygiene false in
local notation "μh" => (middleTwoUnitor A R).hom
set_option hygiene false in
local notation "nEh" => (assocNat (𝟙 A) d.ev (𝟙 R)).hom
set_option hygiene false in
local notation "lITh" => (lunitInvTensor A R).hom
set_option hygiene false in
local notation "nCi" => (assocInvNat d.coev (𝟙 A) (𝟙 R)).inv
set_option hygiene false in
local notation "tIRh" => (tensorIdRight d.coev A R).hom
set_option hygiene false in
local notation "tLC₁h" => (tensorLeftComp A (d.ev ⊗ₘ 𝟙 R) (lunit R)).hom
set_option hygiene false in
local notation "tLC₂h" => (tensorLeftComp A (assocInv d.dual A R) ((d.ev ⊗ₘ 𝟙 R) ≫ lunit R)).hom
set_option hygiene false in
local notation "tQ" => (tensorRightComp (𝟙 A ⊗ₘ d.ev) (runit A) R).inv
set_option hygiene false in
local notation "TP" => ((tensorFun B).map₂ ((α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A)).hom ×ₘ 𝟙 (𝟙 R)) ≫
  (tensorRightComp (lunitInv A) ((d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) R).inv ≫
  (lunitInv A ⊗ₘ 𝟙 R) ◁ (tensorRightComp (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) R).inv)
set_option hygiene false in
local notation "ins" => ((assocUnit A (d.dual ⊗ A) R).hom ⊗≫
  assoc A (d.dual ⊗ A) R ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual A R)).hom ▷ assocInv A (d.dual ⊗ A) R))
set_option hygiene false in
local notation "Λ" => ((lunitInvTensor A R).hom ▷ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R) ⊗≫
  lunitInv (A ⊗ R) ◁ (assocInvNat d.coev (𝟙 A) (𝟙 R)).inv ⊗≫
  lunitInv (A ⊗ R) ◁ ((tensorIdRight d.coev A R).hom ▷ assocInv (A ⊗ d.dual) A R))
set_option hygiene false in
local notation "Π'" => ((assocInv (A ⊗ d.dual) A R ◁ (pentagonator A d.dual A R).hom) ▷
    ((𝟙 A ⊗ₘ assocInv d.dual A R) ≫ assocInv A (d.dual ⊗ A) R) ⊗≫
  ((assocCounit (A ⊗ d.dual) A R).hom ▷ assoc A d.dual (A ⊗ R)) ▷
    ((𝟙 A ⊗ₘ assocInv d.dual A R) ≫ assocInv A (d.dual ⊗ A) R))
set_option hygiene false in
local notation "Ψ" => (assocInv A (d.dual ⊗ A) R ◁ (assocNat (𝟙 A) d.ev (𝟙 R)).hom ⊗≫
  (assocCounit A (d.dual ⊗ A) R).hom ▷ (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 R)))
set_option hygiene false in
local notation "Θ" => (Λ ▷ (Gs₃ ≫ (aa ≫ ((Ua ≫ Uai) ≫ aai))) ⊗≫ (LI ≫ CU) ◁ Π')
set_option hygiene false in
local notation "G" => (aai ◁ (Gs₄ ◁ η₀h) ⊗≫ Ψ ▷ a₀i)

set_option maxHeartbeats 1000000 in

/-- **The opened lower triangle on the regroup bricks.** `lowerTriangleOpen d R : T_A ⊗ U_R ≅ C_1(R) ⊙ E_x(R)` is: the
re-association `T_A ≅ P ⊙ Q` (`P = L• ⊙ (C ⊗ U_A) ⊙ a`, `Q = (U_A ⊗ E) ⊙ R`; `splitLeftIso⁻¹`) under `− ⊗ U_R`, the
tensorator `(P ⊙ Q) ⊗ U_R ≅ (P ⊗ U_R) ⊙ (Q ⊗ U_R)`, the insertion of `Φ_R ⊙ Φ_R•` (`srcNestCounit⁻¹`), then
`srcRegroup⁻¹ : (P ⊗ U_R) ⊙ Φ_R ≅ C_1(R)` (with the bracketing of `P`) and `sinkRegroupR⁻¹ : Φ_R• ⊙ (Q ⊗ U_R) ≅ E_x(R)` —
`dtb_LT_eq` (`Cattrace.Paper.DualTriangleEvents.Lower`) at the rest `R`.

**Proof** (that of `dtb_LT_eq`, with `A*` replaced by `R`). `tensorRightComp_five_right` turns the four tensorators of
`lowerTriangleOpen` into the re-association, the tensorator of the two blocks and the tensorators inside the blocks, which
are those of `srcRegroup⁻¹`, `sinkRegroupR⁻¹`; `assocInvNat_inv_eq` writes the pseudonaturality of `a•` at `(U_A, E, U_R)`
as the mate of that of `a`, through the unit of `a` at `(A, I, R)` and the counit at `(A, A* ⊗ A, R)` — the one
`sinkRegroupR` carries; `pentVar₂Mirror_hom` writes the mirrored pentagon as `π` conjugated by the unit of `a` at
`(A, A* ⊗ A, R)` and the whiskered unit at `(A*, A, R)` — the two cells `srcNestCounit⁻¹` inserts — and the counit at
`(A ⊗ A*, A, R)` — the one `srcRegroup` carries; the unit and counit of `a` at `(A, I, R)` that remain cancel by the left
triangle identity. Both sides are then composites of the same cells, and six interchanges bring the right side into the
order of the left; the glue is `bicategory`. -/
theorem lowerTriangleOpen_eq_regroup :
    d.lowerTriangleOpen R =
      (tensorFun B).map₂Iso (Iso.prod
          ((α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))).symm ≪≫
            (α_ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) (assoc A d.dual A) ((𝟙 A ⊗ₘ d.ev) ≫ runit A)).symm)
          (Iso.refl (𝟙 R))) ≪≫
        (tensorRightComp ((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) ≫ assoc A d.dual A) ((𝟙 A ⊗ₘ d.ev) ≫ runit A) R).symm ≪≫
        whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (srcNestCounit A d.dual A R).symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (srcRegroup d.coev A R ≪≫
          whiskerRightIso ((tensorFun B).map₂Iso
            (Iso.prod (α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A)).symm (Iso.refl (𝟙 R))))
            (srcNest A d.dual A R)).symm _ ≪≫
        whiskerLeftIso _ (sinkRegroupR d.ev A R).symm := by
  rw [srcNestCounit_eq_unit]
  ext
  unfold TwoDualizableData.lowerTriangleOpen
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp,
    Category.assoc]
  rw [reassoc_of% (tensorRightComp_five_right (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev)
    (runit A) R)]
  simp only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom]
  congr 1
  congr 1
  -- the right side: the regroup bricks and the counit, unfolded
  unfold sinkRegroupR srcRegroup varTgtFirst tensorRightComp₃
  dsimp only [srcNest, srcNestInv]
  -- the left side: the mate of the pseudonaturality of `a•`, the mirrored pentagon, the mirrored `μ`
  rw [assocInvNat_inv_eq (𝟙 A) d.ev (𝟙 R), pentVar₂Mirror_hom]
  unfold middleTwoUnitorMirror varTgtFirst tensorLeftComp₃
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, bicategoricalIsoComp,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp,
    Category.comp_id]
  symm
  have T' : η₀h ▷ a₀ ⊗≫ a₀ ◁ ε₀h = (λ_ a₀).hom ≫ (ρ_ a₀).inv :=
    ((assocEquiv B).app (A, unitObj B, R)).left_triangle_hom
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
