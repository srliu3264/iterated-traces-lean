import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts

/-!
# The pseudonaturality of the braiding at the inverse left unitor: `b_{(U_Z, L•_W)}` through `ζ•_Z`

DAG node `lem_braiding_naturality_lunit_inv`, a sibling of `lem_braiding_unit_2cells_agree`. Let `B` be a braided
monoidal bicategory (`BraidedMonoidalBicategoryHexStruct`). The pseudonaturality 2-cell of the braiding `b_{Z,−}` at the
inverse left unitor `L•_W : W → I ⊗ W`, `braidNat (𝟙 Z) (lunitInv W) : (U_Z ⊗ L•_W) ⊙ b_{Z,I⊗W} ≅ b_{Z,W} ⊙ (L•_W ⊗ U_Z)`,
equals `braidNatLunitInvSplit Z W`: the hexagon `R̂(Z,I,W)` (`hexRVar₁`) splitting `b_{Z,I⊗W}` into `b_{Z,I}` and
`b_{Z,W}`, `μ•_{Z,W}` (`middleTwoUnitorRev'`) and the unit of `a_{Z,I,W}`, the unit cell `ζ•_Z ⊗ U_W`
(`braidUnitInvZeta`), `λ•'_{Z,W}` (`lunitInvTensor'`), the pseudonaturality of `L•` at `b_{Z,W}`
(`lunitInvNaturality`) and `λ•_{W,Z}` (`lunitInvTensor`). Consumer: the Ξ-stretch squares of `lem_slot_braid_compat`
with the transport bricks in their naturality form (`braidNat (𝟙 Z) f`, `crossNat`): the brick's naturality along the
source insertion `L•_{w₄} ⊙ (E ⊗ U_{w₄}) ⊙ a` splits into the naturality along `E ⊗ U` (absorbed by
`hexagonR_naturality`), along `a` (absorbed by the braided axiom (1,3), the merge associativity L2) and along `L•_{w₄}`,
which only this statement relates to the unit cells of the jumps.

**Reduction (the `sorry`).** Both sides are invertible 2-cells `(U_Z ⊗ L•_W) ⊙ b_{Z,I⊗W} ⇒ b_{Z,W} ⊙ (L•_W ⊗ U_Z)` of
`B(Z ⊗ W, (I ⊗ W) ⊗ Z)` built from constraint cells (the pseudonaturality 2-cells of `b` and `L•`, the hexagon `R`, the
units and counits of `a, L, R, b`, the 2-unitors, the compositor and unit constraint of `⊗`, the associators and unitors
of the bicategory), between the same parallel 1-cells, with the same underlying braid (one crossing of `Z` under `W`).
Formed in the free braided monoidal bicategory `F_br({Z, W})` on two generators they agree by Gurski's Corollary 26
(`gurski_cor_unique_iso_free_braided` (ii) for the set `{Z, W}`), and the strict braided monoidal functor
`E : F_br({Z, W}) → B` sending the generators to `Z, W` (`def_strict_braided_monoidal_functor`) carries them to the two
sides in `B`. No axiom of Stay's definition constrains the pseudonaturality of `b` at a unitor (the shuffle axioms
constrain it at the associator only); the only place where `b_{(U_Z, L_I)}` meets `ζ_Z` is the construction of `ζ_Z`
itself (`braidUnitZetaPhiIso`, with `hexR Z I I`), i.e. the instance `W = I`; for a free strand `W` the statement is
coherence, of the same kind as `braidUnitZeta_agree`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

noncomputable section

/-- The pseudonaturality of `b_{Z,−}` at `L•_W` written through the unit: split `b_{Z,I⊗W}` by `R̂(Z,I,W)`
(`hexRVar₁`), turn `U_Z ⊗ L•_W` into `(R•_Z ⊗ U_W) ⊙ a` (`middleTwoUnitorRev'`) and cancel `a ⊙ a•`, apply
`ζ•_Z ⊗ U_W` (`braidUnitInvZeta`), merge `(L•_Z ⊗ U_W) ⊙ a` into `L•_{Z⊗W}` (`lunitInvTensor'`), move `L•` past
`b_{Z,W}` (`lunitInvNaturality`) and split `L•_{W⊗Z}` back (`lunitInvTensor`). Bookkeeping only. -/
def braidNatLunitInvSplit (Z W : B) :
    (𝟙 Z ⊗ₘ lunitInv W) ≫ braid Z (unitObj B ⊗ W) ≅ braid Z W ≫ (lunitInv W ⊗ₘ 𝟙 Z) :=
  whiskerLeftIso (𝟙 Z ⊗ₘ lunitInv W) (hexRVar₁ Z (unitObj B) W) ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev' Z W)
      (assocInv Z (unitObj B) W ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 W) ≫ assoc (unitObj B) Z W ≫
        (𝟙 (unitObj B) ⊗ₘ braid Z W) ≫ assocInv (unitObj B) W Z) ≪⊗≫
    whiskerLeftIso (runitInv Z ⊗ₘ 𝟙 W)
      (whiskerRightIso (assocUnit Z (unitObj B) W).symm
        ((braid Z (unitObj B) ⊗ₘ 𝟙 W) ≫ assoc (unitObj B) Z W ≫ (𝟙 (unitObj B) ⊗ₘ braid Z W) ≫
          assocInv (unitObj B) W Z)) ≪⊗≫
    whiskerRightIso (trComp₂₁ (braidUnitInvZeta Z) W)
      (assoc (unitObj B) Z W ≫ (𝟙 (unitObj B) ⊗ₘ braid Z W) ≫ assocInv (unitObj B) W Z) ≪⊗≫
    whiskerRightIso (lunitInvTensor' Z W).symm ((𝟙 (unitObj B) ⊗ₘ braid Z W) ≫ assocInv (unitObj B) W Z) ≪⊗≫
    whiskerRightIso (lunitInvNaturality (braid Z W)).symm (assocInv (unitObj B) W Z) ≪⊗≫
    whiskerLeftIso (braid Z W) (lunitInvTensor W Z).symm

/-- **The pseudonaturality of the braiding at the inverse left unitor** (DAG node `lem_braiding_naturality_lunit_inv`):
`b_{(U_Z, L•_W)}` is the unit cell `ζ•_Z` through the hexagon at the unit, as written out in `braidNatLunitInvSplit Z W`.
Consumer: the Ξ-stretch squares (the transport brick's naturality along `L•_{w₄}`). The `sorry` is the reduction of the
module docstring: parallel invertible composites of constraint cells with the same braid, formed in `F_br({Z, W})`,
where they agree by `gurski_cor_unique_iso_free_braided` (ii) (Gurski's Corollary 26), and carried to `B` by the strict
braided monoidal functor sending the generators to `Z, W`. -/
theorem braidNat_lunitInv (Z W : B) : braidNat (𝟙 Z) (lunitInv W) = braidNatLunitInvSplit Z W := by
  haveI := MonoidalBicategory.strict (B := B); haveI := MonoidalBicategory.isGrayMonoid (B := B)
  refine IsCastIso.ext (isCast_braidNat_id_fst _) ?_
  unfold braidNatLunitInvSplit
  repeat' refine IsCastIso.bicategoricalIsoComp ?_ ?_ ?_
  all_goals first
    | (xqs_coh; done)
    | (apply_rules [isCast_hexRVar₁, xqs_isCast_middleTwoUnitorRev', isCast_assocUnit, xqs_isCast_trComp₂₁,
        isCast_braidUnitInvZeta, xqs_isCast_lunitInvTensor', xqs_isCast_lunitInvNaturality, xqs_isCast_lunitInvTensor,
        IsCastIso.symm, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.refl,
        IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.associator, IsCastIso.trans]; done)

end

end Cattrace.BraidedMonoidalBicategory
