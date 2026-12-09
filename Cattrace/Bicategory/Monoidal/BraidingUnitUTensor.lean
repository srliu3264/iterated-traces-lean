import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts

/-!
# The unit cell `u` of the braiding at a bundle: `u_{W₁⊗W₂}` from `u_{W₁}`, `u_{W₂}` and the hexagon `R̂(I,W₁,W₂)`

DAG node `lem_braiding_unit_u_tensor`, the `u`-mirror of `lem_braiding_unit_inv_zeta_tensor` and a sibling of
`lem_braiding_unit_2cells_agree`. Let `B` be a braided monoidal bicategory (`BraidedMonoidalBicategoryHexStruct`: the
structure with the hexagon modifications; no axiom is used). The unit cell of the braiding in its `u`-form is
`u_W := braidUnitUIso W : b_{I,W} ⊙ R_W ≅ L_W` (`lem_braiding_unit` (1), `Cattrace.Bicategory.Monoidal.BraidingUnit`).
The lemma says what `u` is at a bundle `W = W₁ ⊗ W₂`: `braidUnitUSplit W₁ W₂`, the composite of the hexagon
`R̂(I,W₁,W₂)` (`hexRVar₁ I W₁ W₂`, which splits `b_{I,W₁⊗W₂}` into `b_{I,W₁} ⊗ U_{W₂}` and `U_{W₁} ⊗ b_{I,W₂}` with the
associators between), Stay's `ρ_{W₁,W₂}` solved along `a` (`rightTwoUnitorAssocInv W₁ W₂ : a•_{W₁,W₂,I} ⊙ R_{W₁⊗W₂} ≅
U_{W₁} ⊗ R_{W₂}`), `U_{W₁} ⊗ u_{W₂}` (`tlComp₂₁`), `μ_{W₁,W₂}⁻¹` (`middleTwoUnitor`), `u_{W₁} ⊗ U_{W₂}` (`trComp₂₁`) and
`λ_{W₁,W₂}` solved along `a` (`leftTwoUnitor W₁ W₂` with the counit of `a_{I,W₁,W₂}`, `varTgtFirst`). It is the one
braided input of G4's hand-stage lemma `hsGen_sinksAbsorbCross` ((B)(6), rung `hsL_B4` of
`lem_left_composite_straightening_core`): after `braidNat_split`, `braidUnitU_naturality F` and `hexRVar₁_isModif`
the cell left between the hand's `braidNat E F` and the engine's two slides is `u_{W₁⊗W₂}` against `u_{W₁}`, `u_{W₂}`.

**Reduction (the `sorry`).** Both sides are invertible 2-cells `b_{I,W₁⊗W₂} ⊙ R_{W₁⊗W₂} ⇒ L_{W₁⊗W₂}` of
`B(I ⊗ (W₁ ⊗ W₂), W₁ ⊗ W₂)` built from constraint cells of the braided monoidal structure: `u` (a derived cell, itself a
composite of the pseudonaturality 2-cells of `b` and `R` at unitors, the hexagon `R`, the 2-unitors and the units and
counits of `a, L, R, b`), the hexagon modification `R`, the 2-unitors `λ, μ, ρ`, the counit of `a`, the compositor and
unit constraint of `⊗`, and the associators and unitors of the bicategory; their underlying braid is trivial (the
unit strand crosses nothing). Form the same two 2-cells in the free braided monoidal bicategory `F_br({W₁, W₂})` on two
generators (`gurski_defn_free_braided_monoidal_bicategory`); they are parallel invertible 2-cells there, so they agree
by Gurski's Corollary 26 (`gurski_cor_unique_iso_free_braided` (ii), for the set `{W₁, W₂}`); the strict braided
monoidal functor `E : F_br({W₁, W₂}) → B` sending the generators to `W₁, W₂` (`def_strict_braided_monoidal_functor`)
carries every ingredient to its namesake in `B` (`u` to `braidUnitUIso`, `R̂` to `hexRVar₁`, the 2-unitors to
`leftTwoUnitor`, `middleTwoUnitor`, `rightTwoUnitorAssocInv`), hence the equation in `B`. No axiom of Stay's definition
states it: `u` is a derived cell (`lem_braiding_unit`), and its compatibility with `⊗` in `W` is an instance of none of
the hexagon naturalities (which move `R`, `S` along 1-cells) or the four shuffle axioms (which constrain `b` against the
associator only); it is a coherence statement of the same kind as `braidUnitZeta_agree` and `braidUnitInvZeta_tensor`,
of which it is the `u`-form (the two are related by the mates along `L`, `R` and the mate identities of the 2-unitors;
neither is derived from the other here).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

noncomputable section

/-- `u_{W₁⊗W₂}` written through the hexagon at the unit: `R̂(I,W₁,W₂)` splits `b_{I,W₁⊗W₂}`; `ρ_{W₁,W₂}` (solved along
`a`, `rightTwoUnitorAssocInv`) turns `a• ⊙ R_{W₁⊗W₂}` into `U_{W₁} ⊗ R_{W₂}`; `U_{W₁} ⊗ u_{W₂}`; `μ_{W₁,W₂}⁻¹`;
`u_{W₁} ⊗ U_{W₂}`; `λ_{W₁,W₂}` (solved along `a`). Bookkeeping only. -/
def braidUnitUSplit (W₁ W₂ : B) :
    braid (unitObj B) (W₁ ⊗ W₂) ≫ runit (W₁ ⊗ W₂) ≅ lunit (W₁ ⊗ W₂) :=
  whiskerRightIso (hexRVar₁ (unitObj B) W₁ W₂) (runit (W₁ ⊗ W₂)) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) W₁ W₂ ≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂ ≫
        (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂))
      (rightTwoUnitorAssocInv W₁ W₂) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) W₁ W₂ ≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂)
      (tlComp₂₁ W₁ (braidUnitUIso W₂)) ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) W₁ W₂ ≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂)) (middleTwoUnitor W₁ W₂).symm ≪⊗≫
    whiskerLeftIso (assocInv (unitObj B) W₁ W₂) (trComp₂₁ (braidUnitUIso W₁) W₂) ≪⊗≫
    varTgtFirst (assocCounit (unitObj B) W₁ W₂) (leftTwoUnitor W₁ W₂)

/-- **The unit cell `u` of the braiding at a bundle** (DAG node `lem_braiding_unit_u_tensor`; the `u`-mirror of
`lem_braiding_unit_inv_zeta_tensor`): `u_{W₁⊗W₂}` is the composite of `u_{W₁}`, `u_{W₂}` and the hexagon `R̂(I,W₁,W₂)`
written out in `braidUnitUSplit W₁ W₂`. Consumer: `hsGen_sinksAbsorbCross` ((B)(6), rung `hsL_B4`). The `sorry` is
the reduction of the module docstring: both sides are parallel invertible composites of constraint cells with the same
(trivial) braid, formed in `F_br({W₁, W₂})`, where they agree by `gurski_cor_unique_iso_free_braided` (ii) (Gurski's
Corollary 26), and carried to `B` by the strict braided monoidal functor sending the generators to `W₁, W₂`. No axiom
of Stay's definition states it (`u` is a derived cell; its compatibility with `⊗` is an instance of none of the
hexagon naturalities or the four shuffle axioms). -/
theorem braidUnitU_tensor (W₁ W₂ : B) : braidUnitUIso (W₁ ⊗ W₂) = braidUnitUSplit W₁ W₂ := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  apply IsCastIso.ext
  · exact isCast_braidUnitUIso (W₁ ⊗ W₂)
  · unfold braidUnitUSplit
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (isCast_hexRVar₁ _ W₁ W₂) _) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_rightTwoUnitorAssocInv W₁ W₂)) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (xqs_isCast_tlComp₂₁ W₁ (isCast_braidUnitUIso W₂))) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_middleTwoUnitor W₁ W₂).symm) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (xqs_isCast_trComp₂₁ (isCast_braidUnitUIso W₁) W₂)) (by xiu_cast_coh) ?_
    exact isCast_varTgtFirst (isCast_assocCounit _ W₁ W₂) (isCast_leftTwoUnitor W₁ W₂)

/-- `u•_{u⊗t}` in the inverse-unitor form the over-jumps use (`braidUnitInvU`): `L•_{u⊗t} ⊙ b_{I,u⊗t} ≅ R•_{u⊗t}` as
`λ•'_{u,t}` (`lunitInvTensor'`), the hexagon `R̂(I,u,t)` (`hexRVar₁ (unitObj B) u t`), the unit of `a_{I,u,t}` backwards,
`u•_u ⊗ U_t` (`trComp₂₁`), `μ•'_{u,t}` backwards (`middleTwoUnitorRev'`), `U_u ⊗ u•_t` (`tlComp₂₁`) and `ρ•_{u,t}` backwards
(`runitInvOfTensor`): the inverse-unitor split of the bundle unit cell, the `u`-mirror of `braidUnitInvZetaSplit`
(`BraidingUnitTensor`). Bookkeeping only. -/
def braidUnitInvUSplit (u t : B) : lunitInv (u ⊗ t) ≫ braid (unitObj B) (u ⊗ t) ≅ runitInv (u ⊗ t) :=
  whiskerRightIso (lunitInvTensor' u t) (braid (unitObj B) (u ⊗ t)) ≪⊗≫
    whiskerLeftIso ((lunitInv u ⊗ₘ 𝟙 t) ≫ assoc (unitObj B) u t) (hexRVar₁ (unitObj B) u t) ≪⊗≫
    whiskerLeftIso (lunitInv u ⊗ₘ 𝟙 t)
      (whiskerRightIso (assocUnit (unitObj B) u t).symm
        ((braid (unitObj B) u ⊗ₘ 𝟙 t) ≫ assoc u (unitObj B) t ≫ (𝟙 u ⊗ₘ braid (unitObj B) t) ≫
          assocInv u t (unitObj B))) ≪⊗≫
    whiskerRightIso (trComp₂₁ (braidUnitInvU u) t)
      (assoc u (unitObj B) t ≫ (𝟙 u ⊗ₘ braid (unitObj B) t) ≫ assocInv u t (unitObj B)) ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev' u t).symm
      ((𝟙 u ⊗ₘ braid (unitObj B) t) ≫ assocInv u t (unitObj B)) ≪⊗≫
    whiskerRightIso (tlComp₂₁ u (braidUnitInvU t)) (assocInv u t (unitObj B)) ≪⊗≫
    (runitInvOfTensor u t).symm

/-- **The unit cell `u•` of the braiding at a bundle, inverse-unitor form** (DAG node `lem_braiding_unit_u_tensor`, the
sibling statement of `braidUnitU_tensor`; the `u`-mirror of `braidUnitInvZeta_tensor`): `u•_{u⊗t}` is the composite of
`u•_u`, `u•_t` and the hexagon `R̂(I,u,t)` written out in `braidUnitInvUSplit u t`. Consumer: the over-side bundle jump
`jumpOverCell (u ⊗ t) S` (`SlotUnitForms.JumpBundleOver`, G4's right-side block `g1eRASq21Blk537`). The `sorry` is the
reduction of the module docstring: both sides are parallel invertible composites of constraint cells with the same
(trivial) braid, formed in `F_br({u, t})`, where they agree by `gurski_cor_unique_iso_free_braided` (ii) (Gurski's
Corollary 26), and carried to `B` by the strict braided monoidal functor sending the generators to `u, t`. Equivalently
it is the mate of `braidUnitU_tensor` along the unit equivalences `L`, `R` (`braidUnitInvU W = varTgtFirst … (varSrcLast …
(braidUnitUIso W))`): whoever proves node `lem_braiding_unit_u_tensor` when HUMAN Q1 is answered proves both statements
from the one reduction. -/
theorem braidUnitInvU_tensor (u t : B) : braidUnitInvU (u ⊗ t) = braidUnitInvUSplit u t := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  apply IsCastIso.ext
  · exact isCast_braidUnitInvU (u ⊗ t)
  · unfold braidUnitInvUSplit
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_lunitInvTensor' u t) _) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_hexRVar₁ _ u t)) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp
      (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocUnit _ u t).symm _)) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_trComp₂₁ (isCast_braidUnitInvU u) t) _) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_middleTwoUnitorRev' u t).symm _) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_tlComp₂₁ u (isCast_braidUnitInvU t)) _) (by xiu_cast_coh) ?_
    exact (xqs_isCast_runitInvOfTensor u t).symm

end

end Cattrace.BraidedMonoidalBicategory
