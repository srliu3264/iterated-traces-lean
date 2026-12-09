import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves

/-!
# The braiding letters at the unit words, trivialized through `R_I` — the R-stock (mirror of `BraidUnitWordTrivialization` (a), (b), (d))

Definitions only (G3 hand PX, 2026-12-02, for the unit-level companions Prefix°, Suffix° of the upper swaps residue (Σ°), instances of DAG node
`lem_three_block_cyclic_shift_compat_weak`; statement and paste owner G2's hand sm). The lower instances are proved at the L-stock of
`Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidUnitWordTrivialization`: the trivialisations `b_{I⊗I,I} ≅ a`, `b_{I,I⊗I} ≅ a•` built from the
pseudonaturality cells of `b` at `L_I`, an isomorphism `β : b_{I,I} ≅ U`, and the comparisons `τ ≅ a`, `τ' ≅ a•` of `UnitorsAgree`'s `θ₂` and Stay's `μ`.
The unit cells of the Mirror side (`runitInvUnitSplit`, `runitUnitMerge`, `b_{(U,R•_I)}`, …) produce the same two trivialisations through `R_I`. This
module is the token mirror of the L-stock definitions under the mirror dictionary (tensor factors reversed, `L ↔ R`, `a ↔ a•`,
`whiskerLeftEquiv… ↔ whiskerRightEquiv…`, `λ_{X,Y} ↦ (rightTwoUnitorAssocInv Y X)⁻¹`, `μ_{X,Y} ↦ middleTwoUnitorMirror Y X`, `β` kept):

* `unitorsAgreeStep₁Mirror` (`θ₁° : R_I ⊗ U ≅ R_{I⊗I}`), `unitorsAgreeStep₂Mirror` (`θ₂° : U ⊗ R_I ≅ U ⊗ L_I`) — mirrors of `unitorsAgreeStep₁`,
  `unitorsAgreeStep₂` (`Cattrace.Bicategory.Monoidal.UnitorsAgree`); monoidal, no braiding;
* `runitUnitI`, `braidTensorUnitLeftIsoMirror`, `braidTensorUnitRightIsoMirror`, `braidTensorUnitLeftTrivMirror β`, `braidTensorUnitRightTrivMirror β`,
  `tauIsoAssocMirror`, `tauIsoAssocInvMirror` — mirrors of `lunitUnitI`, `braidTensorUnitLeftIso`, … , `tauIsoAssocInv`;
* `Shuffle22.b₂aTrivMirror β : b_{I,I⊗I} ≅ a•`, `Shuffle22.b₂'āTrivMirror β : b_{I⊗I,I} ≅ a` — mirrors of `Shuffle22.b₂aTriv`, `Shuffle22.b₂'āTriv`
  (`Shuffle22HWAt`).

The R-built trivialisations equal the L-built ones (the bridges, stated and proved in their own modules); nothing is proved here.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `unitorsAgreeStep₁` (`θ₁ : U ⊗ L_I ≅ L_{I⊗I}`): `θ₁° : R_I ⊗ U ≅ R_{I⊗I}`, the right cancellation along `R_I` of the pseudonaturality
2-cell `R_{R_I} = runitNat (runit I) : (R_I ⊗ U) ⊙ R_I ≅ R_{I⊗I} ⊙ R_I` of the right unitor at the 1-cell `R_I`. -/
def unitorsAgreeStep₁Mirror : (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅ runit (unitObj B ⊗ unitObj B) :=
  Bicategory.rightCancelIso (e := runit (unitObj B)) (e' := runitInv (unitObj B))
    (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)) (runitNat (runit (unitObj B)))

/-- Mirror of `unitorsAgreeStep₂` (`θ₂ = λ_{I,I} ; a ◁ θ₁⁻¹ ; μ_{I,I}⁻¹ : L_I ⊗ U ≅ R_I ⊗ U`): `θ₂° : U ⊗ R_I ≅ U ⊗ L_I`, through
`a•_{I,I,I} ⊙ R_{I⊗I}` and `a•_{I,I,I} ⊙ (R_I ⊗ U)`, with Stay's `ρ_{I,I}` and `μ_{I,I}` solved along `a` (`rightTwoUnitorAssocInv`,
`middleTwoUnitorMirror`). -/
def unitorsAgreeStep₂Mirror : (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≅ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :=
  (rightTwoUnitorAssocInv (unitObj B) (unitObj B)).symm ≪≫
    whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) (unitorsAgreeStep₁Mirror (B := B)).symm ≪≫
    (middleTwoUnitorMirror (unitObj B) (unitObj B)).symm

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- `η^R_I : 𝟙 (I ⊗ I) ≅ R_I ⊙ R•_I`, the unit of the component adjoint equivalence `R_I`; mirror of `lunitUnitI`. -/
abbrev runitUnitI : 𝟙 (I ⊗ I) ≅ runit I ≫ runitInv I := Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) I

/-- Mirror of `braidTensorUnitLeftIso`: `b_{I,I⊗I} ≅ (U ⊗ R_I) ⊙ b ⊙ (R•_I ⊗ U)`, Stay's (V3) of `b_{(U_I,R_I)}⁻¹` along the equivalence `R_I ⊗ U`. -/
def braidTensorUnitLeftIsoMirror :
    braid I (I ⊗ I) ≅ (𝟙 I ⊗ₘ runit I) ≫ braid I I ≫ (runitInv I ⊗ₘ 𝟙 I) :=
  varSrcLast (whiskerRightEquivUnit runitUnitI I) (braidNat (𝟙 I) (runit I)).symm ≪≫ α_ _ _ _

/-- Mirror of `braidTensorUnitRightIso`: `b_{I⊗I,I} ≅ (R_I ⊗ U) ⊙ b ⊙ (U ⊗ R•_I)`, (V3) of `b_{(R_I,U_I)}⁻¹` along `U ⊗ R_I`. -/
def braidTensorUnitRightIsoMirror :
    braid (I ⊗ I) I ≅ (runit I ⊗ₘ 𝟙 I) ≫ braid I I ≫ (𝟙 I ⊗ₘ runitInv I) :=
  varSrcLast (whiskerLeftEquivUnit I runitUnitI) (braidNat (runit I) (𝟙 I)).symm ≪≫ α_ _ _ _

/-- Mirror of `braidTensorUnitLeftTriv`: `b_{I,I⊗I} ≅ (U ⊗ R_I) ⊙ (R•_I ⊗ U)` along `β`. -/
def braidTensorUnitLeftTrivMirror (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    braid I (I ⊗ I) ≅ (𝟙 I ⊗ₘ runit I) ≫ (runitInv I ⊗ₘ 𝟙 I) :=
  braidTensorUnitLeftIsoMirror ≪≫
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 I ⊗ₘ runit I) (whiskerRightIso β (runitInv I ⊗ₘ 𝟙 I)) ≪⊗≫ Iso.refl _)

/-- Mirror of `braidTensorUnitRightTriv`: `b_{I⊗I,I} ≅ (R_I ⊗ U) ⊙ (U ⊗ R•_I)` along `β`. -/
def braidTensorUnitRightTrivMirror (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    braid (I ⊗ I) I ≅ (runit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ runitInv I) :=
  braidTensorUnitRightIsoMirror ≪≫
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (runit I ⊗ₘ 𝟙 I) (whiskerRightIso β (𝟙 I ⊗ₘ runitInv I)) ≪⊗≫ Iso.refl _)

/-- Mirror of `tauIsoAssoc`: `(U ⊗ R_I) ⊙ (R•_I ⊗ U) ≅ a•_{I,I,I}` through `θ₂° : U ⊗ R_I ≅ U ⊗ L_I`, the mirrored `μ_{I,I} : U ⊗ L_I ≅ a• ⊙ (R_I ⊗ U)`
and the unit of `R_I ⊗ U`. -/
def tauIsoAssocMirror : (𝟙 I ⊗ₘ runit I) ≫ (runitInv I ⊗ₘ 𝟙 I) ≅ assocInv I I I :=
  whiskerRightIso (unitorsAgreeStep₂Mirror (B := B)) (runitInv I ⊗ₘ 𝟙 I) ≪≫
    whiskerRightIso (middleTwoUnitorMirror I I) (runitInv I ⊗ₘ 𝟙 I) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv I I I) (whiskerRightEquivUnit runitUnitI I).symm ≪≫ ρ_ _

/-- Mirror of `tauIsoAssocInv`: `(R_I ⊗ U) ⊙ (U ⊗ R•_I) ≅ a_{I,I,I}` through the mirrored `μ_{I,I}` solved along `a•` (`R_I ⊗ U ≅ a ⊙ (U ⊗ L_I)`),
`θ₂°⁻¹` and the unit of `U ⊗ R_I`. -/
def tauIsoAssocInvMirror : (runit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ runitInv I) ≅ assoc I I I :=
  whiskerRightIso (varTgtFirst (assocUnit I I I).symm (middleTwoUnitorMirror I I)).symm (𝟙 I ⊗ₘ runitInv I) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc I I I) (whiskerRightIso (unitorsAgreeStep₂Mirror (B := B)).symm (𝟙 I ⊗ₘ runitInv I)) ≪≫
    whiskerLeftIso (assoc I I I) (whiskerLeftEquivUnit I runitUnitI).symm ≪≫ ρ_ _

namespace Shuffle22

/-- Mirror of `Shuffle22.b₂aTriv`: the R-built trivialisation `b_{I,I⊗I} ≅ a•_{I,I,I}`. -/
def b₂aTrivMirror (β : braid I I ≅ 𝟙 (I ⊗ I)) : braid I (I ⊗ I) ≅ assocInv I I I :=
  braidTensorUnitLeftTrivMirror β ≪≫ tauIsoAssocMirror

/-- Mirror of `Shuffle22.b₂'āTriv`: the R-built trivialisation `b_{I⊗I,I} ≅ a_{I,I,I}`. -/
def b₂'āTrivMirror (β : braid I I ≅ 𝟙 (I ⊗ I)) : braid (I ⊗ I) I ≅ assoc I I I :=
  braidTensorUnitRightTrivMirror β ≪≫ tauIsoAssocInvMirror

end Shuffle22

end Cattrace.BraidedMonoidalBicategory
