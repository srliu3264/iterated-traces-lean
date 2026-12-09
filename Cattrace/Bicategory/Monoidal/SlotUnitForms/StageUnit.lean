import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.LunitTensor

/-!
# The unit letters at a tensor, square form, part 1: the defs and U2 (G3 a1c63; statements a36fb 05:40Z)

The squares of the generated jumps at a bundle `u ⊗ t` against those of the strands, as `IsModif`s
(`Cattrace.Bicategory.ComponentModification`): the definitions `pentMate₂`, `runitInvTensorAssoc`, `sqRunitInv`, `pentSq`,
`sqLeft`, `pentSq'` of the statement file `JumpUnitLetters_stmt.lean` (byte-identical), and the proof of **`stageII_unit`** (U2):
the letters `U_u ⊗ λ•_{t,T}` then `μ•_{u,t⊗T}` and the bundle letter `μ•_{u,t} ⊗ U_T` are a modification between the square
`a_{(U_u,L•_t,U_T)}` and the pasting `compNat (sqLeft t T R•_u) (pentSq' u I t T)`. It is the mate of Stay's `unit_XIZW u t T`
(the prism of `λ_{t,T}`, `π_{u,I,t,T}`, `μ_{u,t⊗T}`, `μ_{u,t}`) through `assocEquiv`, `runitEquiv`, `lunitEquiv`. U3
(`stageI_unit`) follows in `SlotUnitForms.StageUnit2`.

## The proof of U2

Both sides of the modification axiom, `a ◁ θ ≫ n'.hom` and `n.hom ≫ θ' ▷ a`, are 2-cells `a_{u,t,T} ⊙ (U_u ⊗ (L•_t ⊗ U_T)) ⟶
((R•_u ⊗ U_t) ⊗ U_T) ⊙ (a_{u,I,t} ⊗ U_T) ⊙ a_{u,I⊗t,T}`; the injective reduction
`Φ(ξ) := fP ◁ (ρ⁻¹ ≫ a ◁ εS⁻¹ ≫ α⁻¹ ≫ ξ ▷ g ≫ α) ≫ α⁻¹ ≫ (α⁻¹ ≫ ηF⁻¹ ▷ _ ≫ λ) ▷ _`, with `fP = (R_u ⊗ U_t) ⊗ U_T` (unit `ηF`) and
`g = U_u ⊗ (L_t ⊗ U_T)` (counit `εS` of `U_u ⊗ (L•_t ⊗ U_T)`), de-mates every letter.
* `Φ` of the right side (`stageII_rhs_demate`, in `UnitMates2`) is `N₀ := (μ_{u,t} ⊗ U_T) ▷ a ≫ α ≫ _ ◁ a_{(U_u,L_t,U_T)}`, by
  `assocNat_middle_counit_demate` and the carried `middleTwoUnitorRev'_demate`.
* `Φ` of the left side (`stageII_lhs_demate`) is `N₀` too: `pentSq'_hom_eq` reads `pentSq'` as `π⁻¹` whiskered; L1'
  (`tlComp₁₂_lunitInvTensor_demate`) trades the counit `εS` for the composite counit of `(U_u ⊗ a_{I,t,T}) ⊙ (U_u ⊗ L_{t⊗T})`
  and inserts `U_u ⊗ λ⁻¹_{t,T}`, which four interchanges carry to the end; `sqLeft_runitInv_demate` (D7' at `R_u`, inverted)
  trades `ηF` for the unit of `R_u ⊗ U_{t⊗T}` and produces `a_{(R_u,U_t,U_T)}` with its unit constraint; four more interchanges
  bring that unit and the counit of `U_u ⊗ L_{t⊗T}` to `μ•'_{u,t⊗T}`, which `middleTwoUnitorRev'_demate_inv` turns into
  `μ_{u,t⊗T}`; the `a_{I,t,T}` zigzag (`whiskerLeft_assoc_zigzag`) cancels; what is left is Stay's `unit_XIZW` inverted
  (`unit_XIZW_inv`). (`stageII_lhs_demate` runs one `bicategory` call over the full chain past 200000 heartbeats; it is
  compiled with `maxHeartbeats 800000`.)
* `Φ` is injective: `cancel_mono`, `leftCancel_whiskerLeft` with the counit of `fP`, `cancel_epi`, `rightCancel_whiskerRight`
  with the unit of `g`.

Axioms: `#print axioms stageII_unit` gives `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-- The pentagonator with its last and first letters mated: `a_{X,Y,Z⊗W} ⊙ (X ⊗ a•_{Y,Z,W}) ≅ a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W}`. -/
def pentMate₂ (X Y Z W : B) :
    assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) ≅
      assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W :=
  (λ_ _).symm ≪≫
    whiskerRightIso (assocCounit (X ⊗ Y) Z W).symm (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≪⊗≫
    whiskerLeftIso (assocInv (X ⊗ Y) Z W) (whiskerRightIso (pentagonator X Y Z W).symm (𝟙 X ⊗ₘ assocInv Y Z W)) ≪⊗≫
    whiskerLeftIso (assocInv (X ⊗ Y) Z W) (whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)
      (whiskerLeftEquivCounit X (assocUnit Y Z W).symm)) ≪⊗≫
    Iso.refl _

/-- `U_u ⊗ R•_t ≅ R•_{u⊗t} ⊙ a_{u,t,I}`: `runitInvOfTensor` read through the counit of `a`. -/
def runitInvTensorAssoc (u t : B) : 𝟙 u ⊗ₘ runitInv t ≅ runitInv (u ⊗ t) ≫ assoc u t (unitObj B) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (assocCounit u t (unitObj B)).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (runitInvOfTensor u t).symm (assoc u t (unitObj B))

/-- The square of the letter `R•_t ⊗ U_T` under the bundle `u ⊗ t` (the associators `a_{u,t,·}` vertical): its right
side is `(a_{u,t,I} ⊗ U_T) ⊙ a_{u,t⊗I,T}`; from `a_{(U_u,R•_t,U_T)}` and `runitInvTensorAssoc`. -/
def sqRunitInv (u t T : B) : assoc u t T ≫ (𝟙 u ⊗ₘ (runitInv t ⊗ₘ 𝟙 T)) ≅
    (runitInv (u ⊗ t) ⊗ₘ 𝟙 T) ≫ ((assoc u t (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc u (t ⊗ unitObj B) T) :=
  (assocNat (𝟙 u) (runitInv t) (𝟙 T)).symm ≪≫
    whiskerRightIso (trComp₁₂ (runitInvTensorAssoc u t) T) (assoc u (t ⊗ unitObj B) T) ≪≫ α_ _ _ _

/-- The pentagonator as the square of the letter `a_{Y,Z,W}` under `X`, along `(a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W}`. -/
def pentSq (X Y Z W : B) : ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W) ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≅
    assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) :=
  α_ _ _ _ ≪≫ pentagonator X Y Z W

/-- The square of a first letter `X : u ⟶ u'` under the bundle `u ⊗ t`, stacking `T` (the associators `a_{·,t,T}`
vertical): `a_{u,t,T} ⊙ (X ⊗ U_{t⊗T}) ≅ ((X ⊗ U_t) ⊗ U_T) ⊙ a_{u',t,T}`, from `tensorIdRight` and `a_{(X,U_t,U_T)}`. -/
def sqLeft {u u' : B} (t T : B) (X : u ⟶ u') :
    assoc u t T ≫ (X ⊗ₘ 𝟙 (t ⊗ T)) ≅ ((X ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ assoc u' t T :=
  whiskerLeftIso (assoc u t T) (tensorIdRight X t T).symm ≪≫ (assocNat X (𝟙 t) (𝟙 T)).symm

/-- The pentagonator as the square of the letter `a•_{Y,Z,W}` under `X`, read from `a_{X⊗Y,Z,W}`:
`a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W} ⊙ (U_X ⊗ a•_{Y,Z,W}) ≅ (a_{X,Y,Z} ⊗ U_W) ⊙ a_{X,Y⊗Z,W}` (`pentMate₂` with the unit of
`a_{X⊗Y,Z,W}`). -/
def pentSq' (X Y Z W : B) :
    assoc (X ⊗ Y) Z W ≫ (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≅
      (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W :=
  whiskerLeftIso _ (pentMate₂ X Y Z W) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocUnit (X ⊗ Y) Z W).symm _ ≪≫ λ_ _


section PentSq'

variable (X Y Z W : B)

set_option hygiene false in
local notation "a₁" => (assoc X Y Z ⊗ₘ 𝟙 W)
set_option hygiene false in
local notation "a₂" => (assoc X (Y ⊗ Z) W)
set_option hygiene false in
local notation "a₃" => (𝟙 X ⊗ₘ assoc Y Z W)
set_option hygiene false in
local notation "a₃i" => (𝟙 X ⊗ₘ assocInv Y Z W)
set_option hygiene false in
local notation "b₁" => (assoc (X ⊗ Y) Z W)
set_option hygiene false in
local notation "b₁i" => (assocInv (X ⊗ Y) Z W)
set_option hygiene false in
local notation "b₂" => (assoc X Y (Z ⊗ W))
set_option hygiene false in
local notation "εP" => (assocCounit (X ⊗ Y) Z W)
set_option hygiene false in
local notation "ηP" => (assocUnit (X ⊗ Y) Z W)
set_option hygiene false in
local notation "εA" => (whiskerLeftEquivCounit X (assocUnit Y Z W).symm)
set_option hygiene false in
local notation "Ψ" => ((α_ b₁ b₂ a₃i).inv ≫ (pentagonator X Y Z W).inv ▷ a₃i ≫ (α_ a₁ (a₂ ≫ a₃) a₃i).hom ≫
  a₁ ◁ (α_ a₂ a₃ a₃i).hom ≫ a₁ ◁ (a₂ ◁ (εA).hom) ≫ a₁ ◁ (ρ_ a₂).hom)

/-- **`pentSq'` on `hom`**: the inverse pentagonator whiskered by `U_X ⊗ a•_{Y,Z,W}`, the pair `(U_X ⊗ a_{Y,Z,W}) ⊙ (U_X ⊗ a•_{Y,Z,W})`
cancelled by the whiskered inverse unit of `a_{Y,Z,W}` (the unit and counit of `a_{X⊗Y,Z,W}` in `pentMate₂` and `pentSq'` cancel by
its triangle identity). -/
theorem pentSq'_hom_eq :
    (pentSq' X Y Z W).hom =
      (α_ b₁ b₂ a₃i).inv ≫ (pentagonator X Y Z W).inv ▷ a₃i ≫ (α_ a₁ (a₂ ≫ a₃) a₃i).hom ≫
        a₁ ◁ (α_ a₂ a₃ a₃i).hom ≫ a₁ ◁ (a₂ ◁ (εA).hom) ≫ a₁ ◁ (ρ_ a₂).hom := by
  have tri : (ηP).hom ▷ b₁ ≫ (α_ b₁ b₁i b₁).hom ≫ b₁ ◁ (εP).hom = (λ_ b₁).hom ≫ (ρ_ b₁).inv :=
    ((assocEquiv B).app (X ⊗ Y, Z, W)).adj.left_triangle_explicit
  have hz : b₁ ◁ (εP).inv ≫ (α_ b₁ b₁i b₁).inv ≫ (ηP).inv ▷ b₁ = (ρ_ b₁).hom ≫ (λ_ b₁).inv := by
    rw [← cancel_epi ((ηP).hom ▷ b₁ ≫ (α_ b₁ b₁i b₁).hom ≫ b₁ ◁ (εP).hom)]
    conv_rhs => rw [tri]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id]
  simp only [pentSq', pentMate₂, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  calc _ = 𝟙 (b₁ ≫ (b₂ ≫ a₃i)) ⊗≫ b₁ ◁ ((εP).inv ▷ (b₂ ≫ a₃i)) ⊗≫
          ((b₁ ≫ b₁i) ◁ Ψ ≫ (ηP).inv ▷ (a₁ ≫ a₂)) ⊗≫ 𝟙 (a₁ ≫ a₂) := by
        bicategory
    _ = 𝟙 (b₁ ≫ (b₂ ≫ a₃i)) ⊗≫ b₁ ◁ ((εP).inv ▷ (b₂ ≫ a₃i)) ⊗≫
          ((ηP).inv ▷ (b₁ ≫ (b₂ ≫ a₃i)) ≫ 𝟙 (((X ⊗ Y) ⊗ Z) ⊗ W) ◁ Ψ) ⊗≫ 𝟙 (a₁ ≫ a₂) := by
        rw [← whisker_exchange]
    _ = 𝟙 (b₁ ≫ (b₂ ≫ a₃i)) ⊗≫ (b₁ ◁ (εP).inv ≫ (α_ b₁ b₁i b₁).inv ≫ (ηP).inv ▷ b₁) ▷ (b₂ ≫ a₃i) ⊗≫ Ψ ⊗≫
          𝟙 (a₁ ≫ a₂) := by
        bicategory
    _ = _ := by rw [hz]; bicategory

end PentSq'

section U2Assembly

variable (u t T : B)

set_option hygiene false in
local notation "A" => (assoc u t T)
set_option hygiene false in
local notation "A'" => (assoc u (unitObj B ⊗ t) T)
set_option hygiene false in
local notation "sL" => (𝟙 u ⊗ₘ (lunitInv t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "gL" => (𝟙 u ⊗ₘ (lunit t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "tL" => ((𝟙 u ⊗ₘ lunitInv t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "eL" => ((𝟙 u ⊗ₘ lunit t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "fM" => ((runitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "fP" => ((runit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "aT" => (assoc u (unitObj B) t ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "εS" => (whiskerLeftEquivCounit u (whiskerRightEquivCounit (lunitCounit t) T))
set_option hygiene false in
local notation "εB" => (whiskerRightEquivCounit (whiskerLeftEquivCounit u (lunitCounit t)) T)
set_option hygiene false in
local notation "ηF" => (whiskerRightEquivUnit (whiskerRightEquivUnit (runitUnit u) t) T)
set_option hygiene false in
local notation "aNi" => (assocNat (𝟙 u) (lunitInv t) (𝟙 T))
set_option hygiene false in
local notation "aN" => (assocNat (𝟙 u) (lunit t) (𝟙 T))
set_option hygiene false in
local notation "θ'" => (trComp₁₂ (middleTwoUnitorRev' u t) T).hom
set_option hygiene false in
local notation "μT" => (tensorRightIso₁₂ (middleTwoUnitor u t) T)
set_option hygiene false in
local notation "T₀" => ((α_ fP fM aT).inv ≫ (ηF).inv ▷ aT ≫ (λ_ aT).hom)
set_option hygiene false in
local notation "N₀" => ((μT).hom ▷ A ≫ (α_ aT eL A).hom ≫ aT ◁ (aN).hom)

set_option hygiene false in
local notation "q₁" => (𝟙 u ⊗ₘ lunitInv (t ⊗ T))
set_option hygiene false in
local notation "q₂" => (𝟙 u ⊗ₘ lunit (t ⊗ T))
set_option hygiene false in
local notation "a₃i" => (𝟙 u ⊗ₘ assocInv (unitObj B) t T)
set_option hygiene false in
local notation "a₃" => (𝟙 u ⊗ₘ assoc (unitObj B) t T)
set_option hygiene false in
local notation "s₁" => (runitInv u ⊗ₘ 𝟙 (t ⊗ T))
set_option hygiene false in
local notation "p₁" => (runit u ⊗ₘ 𝟙 (t ⊗ T))
set_option hygiene false in
local notation "a₂'" => (assoc u (unitObj B) (t ⊗ T))
set_option hygiene false in
local notation "a₁'" => (assoc (u ⊗ unitObj B) t T)
set_option hygiene false in
local notation "pII" => (runit u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "εAc" => (whiskerLeftEquivCounit u (assocCounit (unitObj B) t T))
set_option hygiene false in
local notation "ηA" => (whiskerLeftEquivUnit u (assocUnit (unitObj B) t T))
set_option hygiene false in
local notation "εLt" => (whiskerLeftEquivCounit u (lunitCounit (t ⊗ T)))
set_option hygiene false in
local notation "εC" => (compCounit₂ (whiskerLeftEquivCounit u (assocCounit (unitObj B) t T))
  (whiskerLeftEquivCounit u (lunitCounit (t ⊗ T))))
set_option hygiene false in
local notation "ηRt" => (whiskerRightEquivUnit (runitUnit u) (t ⊗ T))
set_option hygiene false in
local notation "μt" => (middleTwoUnitorRev' u (t ⊗ T))
set_option hygiene false in
local notation "μ₀" => (middleTwoUnitor u (t ⊗ T))
set_option hygiene false in
local notation "tLI" => (tensorLeftIso₁₂ u (leftTwoUnitor t T))
set_option hygiene false in
local notation "π₀" => (pentagonator u (unitObj B) t T)
set_option hygiene false in
local notation "aNR" => (assocNat (runit u) (𝟙 t) (𝟙 T))
set_option hygiene false in
local notation "aNRi" => (assocNat (runitInv u) (𝟙 t) (𝟙 T))
set_option hygiene false in
local notation "tIR" => (tensorIdRight (runit u) t T)
set_option hygiene false in
local notation "tIRi" => (tensorIdRight (runitInv u) t T)
set_option hygiene false in
local notation "tlL" => (tlComp₁₂ u (lunitInvTensor t T))
set_option hygiene false in
local notation "sqL" => (A ◁ (tIRi).inv ≫ (aNRi).inv)
set_option hygiene false in
local notation "Ypent" => ((α_ a₁' a₂' a₃i).inv ≫ (π₀).inv ▷ a₃i ≫ (α_ aT (A' ≫ a₃) a₃i).hom ≫ aT ◁ (α_ A' a₃ a₃i).hom ≫
  aT ◁ (A' ◁ (ηA).inv) ≫ aT ◁ (ρ_ A').hom)

set_option hygiene false in
local notation "Yε" => ((λ_ q₂).inv ≫ (εAc).inv ▷ q₂ ≫ (α_ a₃i a₃ q₂).hom)

/-- `assocNat_first_unit_demate` at `R_u`, inverted: `(R_u ⊗ U_t) ⊗ U_T` whiskered on the square `sqLeft t T R•_u` with the
doubly whiskered unit of `R_u` behind is `a_{(R_u,U_t,U_T)}`, the unit constraint and the unit of `R_u ⊗ U_{t⊗T}`. -/
theorem sqLeft_runitInv_demate :
    fP ◁ sqL ≫ (α_ fP fM a₁').inv ≫ (ηF).inv ▷ a₁' ≫ (λ_ a₁').hom =
      (α_ fP A s₁).inv ≫ (aNR).hom ▷ s₁ ≫ (α_ a₁' pII s₁).hom ≫ a₁' ◁ ((tIR).hom ▷ s₁) ≫ a₁' ◁ (ηRt).inv ≫
        (ρ_ a₁').hom := by
  have D7 := assocNat_first_unit_demate (runitUnit u) t T
  rw [← cancel_epi ((λ_ a₁').inv ≫ (ηF).hom ▷ a₁' ≫ (α_ fP fM a₁').hom ≫ fP ◁ (aNRi).hom ≫ fP ◁ (A ◁ (tIRi).hom))]
  conv_rhs => rw [D7]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, inv_hom_whiskerRight_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- `middleTwoUnitorRev'_demate` at `(u, t ⊗ T)`, inverted. -/
theorem middleTwoUnitorRev'_demate_inv :
    (ρ_ p₁).inv ≫ p₁ ◁ ((εLt).inv ≫ (μt).hom ▷ q₂ ≫ (α_ s₁ a₂' q₂).hom) ≫ (α_ p₁ s₁ (a₂' ≫ q₂)).inv ≫
      (ηRt).inv ▷ (a₂' ≫ q₂) ≫ (λ_ (a₂' ≫ q₂)).hom = (μ₀).hom := by
  have M := middleTwoUnitorRev'_demate u (t ⊗ T)
  rw [← cancel_mono (μ₀).inv, Iso.hom_inv_id, ← M]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    hom_inv_whiskerRight_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

theorem compCounit₂_inv_eq :
    (εC).inv = (εLt).inv ≫ q₁ ◁ Yε ≫ (α_ q₁ a₃i (a₃ ≫ q₂)).inv := by
  simp only [compCounit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]

theorem whiskerLeft_assoc_zigzag :
    a₃ ◁ (εAc).inv ≫ (α_ a₃ a₃i a₃).inv ≫ (ηA).inv ▷ a₃ = (ρ_ a₃).hom ≫ (λ_ a₃).inv := by
  have tri : (ηA).hom ▷ a₃ ≫ (α_ a₃ a₃i a₃).hom ≫ a₃ ◁ (εAc).hom = (λ_ a₃).hom ≫ (ρ_ a₃).inv :=
    whiskerLeftEquiv_left_triangle u (assocUnit (unitObj B) t T) (assocCounit (unitObj B) t T)
      ((assocEquiv B).app (unitObj B, t, T)).adj.left_triangle_explicit
  rw [← cancel_epi ((ηA).hom ▷ a₃ ≫ (α_ a₃ a₃i a₃).hom ≫ a₃ ◁ (εAc).hom)]
  conv_rhs => rw [tri]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id]

/-- Stay's `unit_XIZW u t T`, inverted and read from `a_{u⊗I,t,T} ⊙ (R_u ⊗ U_{t⊗T})`. -/
theorem unit_XIZW_inv :
    𝟙 (a₁' ≫ p₁) ⊗≫ a₁' ◁ (μ₀).hom ⊗≫ (π₀).inv ▷ q₂ ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) =
      𝟙 (a₁' ≫ p₁) ⊗≫ a₁' ◁ (tIR).inv ⊗≫ (aNR).inv ⊗≫ (μT).hom ▷ A ⊗≫ aT ◁ (aN).hom ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
  have ax := unit_XIZW u t T
  have hR : ((assoc u (unitObj B) t ⊗ₘ 𝟙 T) ◁ (assocNat (𝟙 u) (lunit t) (𝟙 T)).inv ⊗≫
        (tensorRightIso₁₂ (middleTwoUnitor u t) T).inv ▷ assoc u t T ⊗≫
        ((assocNat (runit u) (𝟙 t) (𝟙 T)).hom ≫ assoc (u ⊗ unitObj B) t T ◁ (tensorIdRight (runit u) t T).hom)) ≫
      (𝟙 (a₁' ≫ p₁) ⊗≫ a₁' ◁ (tIR).inv ⊗≫ (aNR).inv ⊗≫ (μT).hom ▷ A ⊗≫ aT ◁ (aN).hom ⊗≫ 𝟙 (aT ≫ (A' ≫ gL))) =
      𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ aT ◁ (aN).inv ⊗≫ (μT).inv ▷ A ⊗≫
            ((aNR).hom ≫ a₁' ◁ (tIR).hom ≫ a₁' ◁ (tIR).inv ≫ (aNR).inv) ⊗≫ (μT).hom ▷ A ⊗≫ aT ◁ (aN).hom ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ aT ◁ (aN).inv ⊗≫ ((μT).inv ▷ A ≫ (μT).hom ▷ A) ⊗≫ aT ◁ (aN).hom ⊗≫ 𝟙 _ := by
          rw [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (aT ◁ (aN).inv ≫ aT ◁ (aN).hom) ⊗≫ 𝟙 _ := by
          rw [inv_hom_whiskerRight]; bicategory
      _ = 𝟙 _ := by rw [whiskerLeft_inv_hom]; bicategory
  have hL : (𝟙 (a₁' ≫ p₁) ⊗≫ a₁' ◁ (μ₀).hom ⊗≫ (π₀).inv ▷ q₂ ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL))) ≫
      ((assoc u (unitObj B) t ⊗ₘ 𝟙 T) ◁ assoc u (unitObj B ⊗ t) T ◁ (tensorLeftIso₁₂ u (leftTwoUnitor t T)).hom ⊗≫
        (pentagonator u (unitObj B) t T).hom ▷ (𝟙 u ⊗ₘ lunit (t ⊗ T)) ⊗≫
        assoc (u ⊗ unitObj B) t T ◁ (middleTwoUnitor u (t ⊗ T)).inv) = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ a₁' ◁ (μ₀).hom ⊗≫ (π₀).inv ▷ q₂ ⊗≫
            (aT ◁ (A' ◁ (tLI).inv) ≫ aT ◁ (A' ◁ (tLI).hom)) ⊗≫ (π₀).hom ▷ q₂ ⊗≫ a₁' ◁ (μ₀).inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ a₁' ◁ (μ₀).hom ⊗≫ ((π₀).inv ▷ q₂ ≫ (π₀).hom ▷ q₂) ⊗≫ a₁' ◁ (μ₀).inv ⊗≫ 𝟙 _ := by
          rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id]; bicategory
      _ = 𝟙 _ ⊗≫ (a₁' ◁ (μ₀).hom ≫ a₁' ◁ (μ₀).inv) ⊗≫ 𝟙 _ := by
          rw [inv_hom_whiskerRight]; bicategory
      _ = 𝟙 _ := by rw [whiskerLeft_hom_inv]; bicategory
  calc _ = (𝟙 (a₁' ≫ p₁) ⊗≫ a₁' ◁ (μ₀).hom ⊗≫ (π₀).inv ▷ q₂ ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL))) ≫
          (((assoc u (unitObj B) t ⊗ₘ 𝟙 T) ◁ assoc u (unitObj B ⊗ t) T ◁ (tensorLeftIso₁₂ u (leftTwoUnitor t T)).hom ⊗≫
            (pentagonator u (unitObj B) t T).hom ▷ (𝟙 u ⊗ₘ lunit (t ⊗ T)) ⊗≫
            assoc (u ⊗ unitObj B) t T ◁ (middleTwoUnitor u (t ⊗ T)).inv) ≫
          (𝟙 (a₁' ≫ p₁) ⊗≫ a₁' ◁ (tIR).inv ⊗≫ (aNR).inv ⊗≫ (μT).hom ▷ A ⊗≫ aT ◁ (aN).hom ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)))) := by
        rw [ax, hR, Category.comp_id]
    _ = _ := by rw [← Category.assoc, hL, Category.id_comp]

set_option maxHeartbeats 800000 in
/-- **The left side of U2 de-mated (hL).** -/
theorem stageII_lhs_demate :
    fP ◁ ((ρ_ A).inv ≫ A ◁ (εS).inv ≫ (α_ A sL gL).inv ≫
        (A ◁ (tlComp₁₂ u (lunitInvTensor t T) ≪≫
            whiskerRightIso (middleTwoUnitorRev' u (t ⊗ T)) (𝟙 u ⊗ₘ assocInv (unitObj B) t T) ≪≫ α_ _ _ _).hom ≫
          (compNat (sqLeft t T (runitInv u)) (pentSq' u (unitObj B) t T)).hom) ▷ gL ≫ (α_ (fM ≫ aT) A' gL).hom) ≫
      (α_ fP (fM ≫ aT) (A' ≫ gL)).inv ≫ T₀ ▷ (A' ≫ gL) = N₀ := by
  have L1 := tlComp₁₂_lunitInvTensor_demate u t T
  have L1i : (εS).inv ≫ (tlL).hom ▷ gL = (εC).inv ≫ (q₁ ≫ a₃i) ◁ (tLI).inv := by
    rw [← cancel_mono ((q₁ ≫ a₃i) ◁ (tLI).hom ≫ (εC).hom)]
    simp only [Category.assoc]
    rw [L1]
    simp only [Iso.inv_hom_id, whiskerLeft_inv_hom_assoc]
  calc _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εS).inv ≫ (tlL).hom ▷ gL)) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ gL)) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ gL)) ⊗≫ fP ◁ (fM ◁ (Ypent ▷ gL)) ⊗≫ T₀ ▷ (A' ≫ gL) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        simp only [Iso.trans_hom, whiskerRightIso_hom, compNat_hom, sqLeft, Iso.symm_hom, whiskerLeftIso_hom, pentSq'_hom_eq,
          whiskerLeftEquivCounit_symm_unit]
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ ((εC).inv ≫ (q₁ ≫ a₃i) ◁ (tLI).inv)) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ gL)) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ gL)) ⊗≫ fP ◁ (fM ◁ (Ypent ▷ gL)) ⊗≫ T₀ ▷ (A' ≫ gL) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [L1i]
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫
          fP ◁ (A ◁ ((q₁ ≫ a₃i) ◁ (tLI).inv ≫ ((μt).hom ▷ a₃i) ▷ gL)) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ gL)) ⊗≫ fP ◁ (fM ◁ (Ypent ▷ gL)) ⊗≫ T₀ ▷ (A' ≫ gL) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫
          fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂) ≫ ((s₁ ≫ a₂') ≫ a₃i) ◁ (tLI).inv)) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ gL)) ⊗≫ fP ◁ (fM ◁ (Ypent ▷ gL)) ⊗≫ T₀ ▷ (A' ≫ gL) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          fP ◁ ((A ≫ s₁) ◁ ((a₂' ≫ a₃i) ◁ (tLI).inv) ≫ sqL ▷ ((a₂' ≫ a₃i) ≫ gL)) ⊗≫
          fP ◁ (fM ◁ (Ypent ▷ gL)) ⊗≫ T₀ ▷ (A' ≫ gL) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂)) ≫ (fM ≫ a₁') ◁ ((a₂' ≫ a₃i) ◁ (tLI).inv)) ⊗≫
          fP ◁ (fM ◁ (Ypent ▷ gL)) ⊗≫ T₀ ▷ (A' ≫ gL) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          fP ◁ (fM ◁ ((a₁' ≫ (a₂' ≫ a₃i)) ◁ (tLI).inv ≫ Ypent ▷ gL)) ⊗≫ T₀ ▷ (A' ≫ gL) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          fP ◁ (fM ◁ (Ypent ▷ (a₃ ≫ q₂) ≫ (aT ≫ A') ◁ (tLI).inv)) ⊗≫ T₀ ▷ (A' ≫ gL) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫ fP ◁ (fM ◁ (Ypent ▷ (a₃ ≫ q₂))) ⊗≫
          ((fP ≫ (fM ≫ aT)) ◁ (A' ◁ (tLI).inv) ≫ T₀ ▷ (A' ≫ gL)) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫ fP ◁ (fM ◁ (Ypent ▷ (a₃ ≫ q₂))) ⊗≫
          (T₀ ▷ (A' ≫ (a₃ ≫ q₂)) ≫ aT ◁ (A' ◁ (tLI).inv)) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          ((fP ≫ fM) ◁ (Ypent ▷ (a₃ ≫ q₂)) ≫ (ηF).inv ▷ ((aT ≫ A') ≫ (a₃ ≫ q₂))) ⊗≫
          aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          fP ◁ (sqL ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          ((ηF).inv ▷ ((a₁' ≫ (a₂' ≫ a₃i)) ≫ (a₃ ≫ q₂)) ≫ 𝟙 (((u ⊗ unitObj B) ⊗ t) ⊗ T) ◁ (Ypent ▷ (a₃ ≫ q₂))) ⊗≫
          aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          ((fP ◁ sqL ≫ (α_ fP fM a₁').inv ≫ (ηF).inv ▷ a₁' ≫ (λ_ a₁').hom) ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ fP ◁ (A ◁ (εC).inv) ⊗≫ fP ◁ (A ◁ (((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          (((α_ fP A s₁).inv ≫ (aNR).hom ▷ s₁ ≫ (α_ a₁' pII s₁).hom ≫ a₁' ◁ ((tIR).hom ▷ s₁) ≫ a₁' ◁ (ηRt).inv ≫
            (ρ_ a₁').hom) ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [sqLeft_runitInv_demate]
    _ = 𝟙 (fP ≫ A) ⊗≫
          ((fP ≫ A) ◁ ((εC).inv ≫ ((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂)) ≫ (aNR).hom ▷ (((s₁ ≫ a₂') ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          a₁' ◁ ((tIR).hom ▷ (((s₁ ≫ a₂') ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫ a₁' ◁ ((ηRt).inv ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫
          ((aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ≫ (a₁' ≫ pII) ◁ ((εC).inv ≫ ((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          a₁' ◁ ((tIR).hom ▷ (((s₁ ≫ a₂') ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫ a₁' ◁ ((ηRt).inv ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫
          a₁' ◁ (pII ◁ ((εC).inv ≫ ((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂)) ≫ (tIR).hom ▷ (((s₁ ≫ a₂') ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          a₁' ◁ ((ηRt).inv ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫
          a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ≫ p₁ ◁ ((εC).inv ≫ ((μt).hom ▷ a₃i) ▷ (a₃ ≫ q₂))) ⊗≫
          a₁' ◁ ((ηRt).inv ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫ a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫
          a₁' ◁ (p₁ ◁ ((εLt).inv ≫ (q₁ ◁ Yε ≫ (μt).hom ▷ (a₃i ≫ (a₃ ≫ q₂))))) ⊗≫
          a₁' ◁ ((ηRt).inv ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [compCounit₂_inv_eq]; bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫ a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫
          a₁' ◁ (p₁ ◁ ((εLt).inv ≫ ((μt).hom ▷ q₂ ≫ (s₁ ≫ a₂') ◁ Yε))) ⊗≫
          a₁' ◁ ((ηRt).inv ▷ ((a₂' ≫ a₃i) ≫ (a₃ ≫ q₂))) ⊗≫
          Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫ a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫
          a₁' ◁ ((ρ_ p₁).inv ≫ p₁ ◁ ((εLt).inv ≫ (μt).hom ▷ q₂ ≫ (α_ s₁ a₂' q₂).hom) ≫ (α_ p₁ s₁ (a₂' ≫ q₂)).inv) ⊗≫
          a₁' ◁ ((p₁ ≫ s₁) ◁ (a₂' ◁ Yε) ≫ (ηRt).inv ▷ (a₂' ≫ (a₃i ≫ (a₃ ≫ q₂)))) ⊗≫
          Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫ a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫
          a₁' ◁ ((ρ_ p₁).inv ≫ p₁ ◁ ((εLt).inv ≫ (μt).hom ▷ q₂ ≫ (α_ s₁ a₂' q₂).hom) ≫ (α_ p₁ s₁ (a₂' ≫ q₂)).inv) ⊗≫
          a₁' ◁ ((ηRt).inv ▷ (a₂' ≫ q₂) ≫ 𝟙 ((u ⊗ unitObj B) ⊗ (t ⊗ T)) ◁ (a₂' ◁ Yε)) ⊗≫
          Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫ a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫
          a₁' ◁ ((ρ_ p₁).inv ≫ p₁ ◁ ((εLt).inv ≫ (μt).hom ▷ q₂ ≫ (α_ s₁ a₂' q₂).hom) ≫ (α_ p₁ s₁ (a₂' ≫ q₂)).inv ≫
            (ηRt).inv ▷ (a₂' ≫ q₂) ≫ (λ_ (a₂' ≫ q₂)).hom) ⊗≫
          a₁' ◁ (a₂' ◁ Yε) ⊗≫ Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫ a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫ a₁' ◁ (μ₀).hom ⊗≫
          a₁' ◁ (a₂' ◁ Yε) ⊗≫ Ypent ▷ (a₃ ≫ q₂) ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [middleTwoUnitorRev'_demate_inv]
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫ a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫ a₁' ◁ (μ₀).hom ⊗≫
          ((a₁' ≫ a₂') ◁ Yε ≫ (π₀).inv ▷ (a₃i ≫ (a₃ ≫ q₂))) ⊗≫ aT ◁ (A' ◁ ((ηA).inv ▷ (a₃ ≫ q₂))) ⊗≫
          aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫ a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫ a₁' ◁ (μ₀).hom ⊗≫
          ((π₀).inv ▷ q₂ ≫ (aT ≫ (A' ≫ a₃)) ◁ Yε) ⊗≫ aT ◁ (A' ◁ ((ηA).inv ▷ (a₃ ≫ q₂))) ⊗≫
          aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [whisker_exchange]
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫ a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫ a₁' ◁ (μ₀).hom ⊗≫
          (π₀).inv ▷ q₂ ⊗≫ aT ◁ (A' ◁ ((a₃ ◁ (εAc).inv ≫ (α_ a₃ a₃i a₃).inv ≫ (ηA).inv ▷ a₃) ▷ q₂)) ⊗≫
          aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ (aNR).hom ▷ 𝟙 (u ⊗ (t ⊗ T)) ⊗≫ a₁' ◁ ((tIR).hom ▷ 𝟙 (u ⊗ (t ⊗ T))) ⊗≫
          (𝟙 (a₁' ≫ p₁) ⊗≫ a₁' ◁ (μ₀).hom ⊗≫ (π₀).inv ▷ q₂ ⊗≫ aT ◁ (A' ◁ (tLI).inv) ⊗≫ 𝟙 (aT ≫ (A' ≫ gL))) := by
        rw [whiskerLeft_assoc_zigzag]; bicategory
    _ = 𝟙 (fP ≫ A) ⊗≫ ((aNR).hom ≫ a₁' ◁ (tIR).hom ≫ a₁' ◁ (tIR).inv ≫ (aNR).inv) ⊗≫ (μT).hom ▷ A ⊗≫
          aT ◁ (aN).hom ⊗≫ 𝟙 (aT ≫ (A' ≫ gL)) := by
        rw [unit_XIZW_inv]; bicategory
    _ = _ := by
        rw [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]; bicategory

/-- **(U2, square form) `middleTwoUnitorRev'` at a bundle, the right strand idle.** The letters `U_u ⊗ λ•_{t,T}`
(`lunitInvTensor`) then `μ•_{u,t⊗T}` (below) and the bundle letter `μ•_{u,t} ⊗ U_T` (above) are a modification between
the square of `L•_t ⊗ U_T` under the bundle (`a_{(U_u,L•_t,U_T)}`, read `a ⊙ (U_u ⊗ (L•_t ⊗ U_T)) ≅ ((U_u ⊗ L•_t) ⊗ U_T) ⊙ a`)
and the pasting of the square of `R•_u ⊗ U_{t⊗T}` (`sqLeft`) with the pentagonator square (`pentSq' u I t T`):
`a_{u,t,T} ◁ (U_u ⊗ λ•_{t,T} ⊙ tLC⁻¹ ⊙ (μ•_{u,t⊗T} ▷ (U_u ⊗ a•_{I,t,T})) ⊙ α) ⊙ compNat (sqLeft t T R•_u) (pentSq' u I t T) =
 a_{(U_u,L•_t,U_T)}⁻¹ ⊙ ((μ•_{u,t} ⊗ U_T) ▷ a_{u,I⊗t,T})` (`IsModif`). The mate of Stay's `unit_XIZW u t T`
(the prism of `λ_{t,T}`, `π_{u,I,t,T}`, `μ_{u,t⊗T}`, `μ_{u,t}`). -/
theorem stageII_unit (u t T : B) :
    IsModif (assocNat (𝟙 u) (lunitInv t) (𝟙 T)).symm
      (compNat (sqLeft t T (runitInv u)) (pentSq' u (unitObj B) t T))
      (tlComp₁₂ u (lunitInvTensor t T) ≪≫
        whiskerRightIso (middleTwoUnitorRev' u (t ⊗ T)) (𝟙 u ⊗ₘ assocInv (unitObj B) t T) ≪≫ α_ _ _ _).hom
      (trComp₁₂ (middleTwoUnitorRev' u t) T).hom := by
  unfold IsModif
  have h₁ := (stageII_lhs_demate u t T).trans (stageII_rhs_demate u t T).symm
  rw [cancel_mono] at h₁
  have h₂ := congrArg (leftCancel (whiskerRightEquivCounit (whiskerRightEquivCounit (runitCounit u) t) T)) h₁
  rw [leftCancel_whiskerLeft, leftCancel_whiskerLeft, cancel_epi, cancel_epi, cancel_epi, cancel_mono] at h₂
  have h₃ := congrArg (rightCancel (whiskerLeftEquivUnit u (whiskerRightEquivUnit (lunitUnit t) T))) h₂
  rw [rightCancel_whiskerRight, rightCancel_whiskerRight] at h₃
  exact h₃


end U2Assembly

end

end MonoidalBicategory
end Cattrace
