import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells

/-!
# `lem_right_composite_core_reduction`, part (R2a'): the hand tail `Ψ'⁰` as explicit cells

The slot-generic reading of the tail of `θ'2` on the right (the mirror of the left's `Reduction.SlotCells`): the prefix cells
`rcrSigmaPre` (phase A': `s1°`, `s2°`, `cyclicShiftMirrorBraid`, the first three links of `sigmaMirror` without their suffix
`(E ⊗ E) ⊙ R_I`), `rcrKappaPre` (`(k1°) … (k17°)` of `kappaMirror` without their final `▷ E'_R`: the cells of `κ°` before the slot),
`rcrBetaPre` (the transport `β` without its final `▷ E'_R`) — the library's cells re-whiskered — and the tail
`rcrTail Z Λ' : W⁰' ⊙ ((U_X ⊗ C*_2) ⊙ R_X) ⊙ Z ⊙ Λ' ⟶ Q'' ⊙ Z ⊙ Λ'` at a slot content `Z : X ⟶ Y'` and a SUFFIX `Λ' : Y' ⟶ I` (nine
blocks: the frame conversion `R_{(Z)}⁻¹`, `unitBlockMerge Z C*_2` putting the slot into the tensor; phase A' on the prefix; `s4°` at the
slot as `b_{(C*_2, Z)}⁻¹` and the braiding–unit law `u_{Y'}` (`braidUnitUIso`); `(k19°)⁻¹` the tensorator `blockUnitMerge C*_2 Z`;
`(k18°)⁻¹` the pseudonaturality `L_{(Z)}`; `(k17°)⁻¹ … (k1°)⁻¹` on the prefix; `β` on the prefix), `str0' = rcrStr0 = rcrTail (𝟙 X) Pi'` on
G1's frame `openFrameR (𝟙 X)`, and `rcrHand = str0' ; [G2]-[G6]` (`lcrLambdaTail`, the same cells as on the left at `(P ⊙ T' ⊙ N, M)`),
the left-hand side of `lem_right_composite_closed_core`. The slot's source `X = A ⊗ A*` is fixed and its target varies (the mirror of
the left's variable prefix): the slot is a suffix slot. All words inside the tail are in the atoms of `d.upperShadowDatum`
(`dU.coev = evDual`, `dU.ev = coevDual`, `dU.dual = A*`, by `rfl`); G1's frames are met by `≫` (defeq). PLAN.md §4.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The prefix of the mirror necklace before its sinks: `R•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((1 ⊗ M) ⊗ (1' ⊗ N)) ⊙ P^{mir}_{R,S}`
(`necklaceMirror` without `(E'_S ⊗ E'_R) ⊙ R_I`; at the upper datum of `d` with `(N, P)` it is G1's `openW0R`). -/
abbrev rcrNecklacePre : unitObj B ⟶ (S ⊗ dS.dual) ⊗ (R ⊗ dR.dual) :=
  runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
    cyclicShiftMirror R dR.dual S dS.dual

/-- Phase A' on the prefix: `s1°`, `s2°`, `cyclicShiftMirrorBraid` (the first three links of `sigmaMirror`, without their suffix
`(E'_S ⊗ E'_R) ⊙ R_I`): `N(M, N) ≅ N(N, M) ⊙ b_{R⊗R',S⊗S'}`. -/
def rcrSigmaPre : rcrNecklacePre dR dS M N ≅ rcrNecklacePre dS dR N M ≫ braid (R ⊗ dR.dual) (S ⊗ dS.dual) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (s1Mirror dR dS)
      (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftMirror R dR.dual S dS.dual) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso (s2Mirror dR dS M N) (cyclicShiftMirror R dR.dual S dS.dual))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) (cyclicShiftMirrorBraid R dR.dual S dS.dual))) ≪⊗≫
    Iso.refl _

/-- The cells `(k1°) … (k17°)` of `kappaMirror` on the prefix (each link without its final `▷ E'_R`, the slot):
`C'_R ⊙ (1 ⊗ (M ⊙ T_S ⊙ N)) ⊙ b_{R',R} ≅ N(M, N) ⊙ (E'_S ⊗ U_{R⊗R'}) ⊙ L_{R⊗R'}`. -/
def rcrKappaPre :
    dR.coev ≫ (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) ≫ braid dR.dual R ≅
      rcrNecklacePre dR dS M N ≫ (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ lunit (R ⊗ dR.dual) :=
    -- k1°
  whiskerLeftIso dR.coev (whiskerRightIso (k1Mirror dR dS M N) (braid dR.dual R)) ≪⊗≫
    -- k2°
    whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR M) ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R)) ≪⊗≫
    -- k3°
    whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dS M) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R))) ≪⊗≫
    -- k4°
    whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R)) ≪⊗≫
    -- k5°
    whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R) ≪⊗≫
    -- k6°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dS) ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R))) ≪⊗≫
    -- k7°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dS.coev) (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R)) ≪⊗≫
    -- k8°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerRightIso (k8Mirror dR dS M) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R))) ≪⊗≫
    -- k9°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S)) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (whiskerRightIso (k9Mirror dR N) (braid dR.dual R))))))) ≪⊗≫
    -- k10°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S)) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (whiskerRightIso (k10Mirror dR dS N) ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R)))))) ≪⊗≫
    -- k11°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S)) (whiskerRightIso (k11Mirror dR dS N) ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R))))) ≪⊗≫
    -- k12°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) (whiskerRightIso (k12Mirror dR dS N) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R)))) ≪⊗≫
    -- k13°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerRightIso (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R))) ≪⊗≫
    -- k14°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (k14Mirror dR dS)))) ≪⊗≫
    -- k15°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R))) (whiskerRightIso (pentagonInvPairMirror S dS.dual R dR.dual) (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual))))))) ≪⊗≫
    -- k16°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R))) (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual) (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual)) (whiskerRightIso (k16Mirror dR dS) ((lunit R ⊗ₘ 𝟙 dR.dual)))))))))) ≪⊗≫
    -- k17°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R)) (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R))) (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual) (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual) (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual)) (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (leftTwoUnitorAssocInv R dR.dual)))))))))
 ≪⊗≫
    Iso.refl _

/-- The transport `β` on the prefix (without its final `▷ E'_R`): `C'_R ⊙ (1 ⊗ f) ⊙ b_{R',R} ≅ C'_R ⊙ b_{R',R} ⊙ (f ⊗ 1)`,
the pseudonaturality of `b` at `(U_{R'}, f)` (`shadowTransportIso` is this cell whiskered by `E'_R` with the associators). -/
def rcrBetaPre (f : R ⟶ R) :
    dR.coev ≫ ((𝟙 dR.dual ⊗ₘ f) ≫ braid dR.dual R) ≅ dR.coev ≫ (braid dR.dual R ≫ (f ⊗ₘ 𝟙 dR.dual)) :=
  whiskerLeftIso dR.coev (braidNat (𝟙 dR.dual) f)

end ShadowDatum

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

section Tail

variable {Y' : B} (Z : A ⊗ d.upperShadowDatum.dual ⟶ Y') (Λ' : Y' ⟶ unitObj B)

/-- **The hand tail `Ψ'⁰_{Z,Λ'}`** (the mirror of the left's `lcrTail`, read with the slot content `Z : X ⟶ Y'` and the suffix `Λ'` in
the frame `W⁰' ⊙ ((U_X ⊗ C*_2) ⊙ R_X) ⊙ Z ⊙ Λ'`): the frame conversion `R_{(Z)}⁻¹`, `unitBlockMerge Z C*_2` (the slot into the tensor
with `C*_2`); phase A' on the prefix; `s4°` at the slot (`b_{(C*_2, Z)}⁻¹`, then `u_{Y'} : b_{I,Y'} ⊙ R_{Y'} ≅ L_{Y'}`); `(k19°)⁻¹` at the
slot (the tensorator); `(k18°)⁻¹` at the slot (`L_{(Z)}`); `(k17°)⁻¹ … (k1°)⁻¹` on the prefix; `β` on the prefix. -/
noncomputable def rcrTail :
    ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P ≫
        ((𝟙 (A ⊗ d.upperShadowDatum.dual) ⊗ₘ d.upperShadowDatum.ev) ≫ runit (A ⊗ d.upperShadowDatum.dual)) ≫ Z ≫ Λ' ⟶
      d.upperShadowDatum.coev ≫ braid d.upperShadowDatum.dual A ≫
        ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.upperShadowDatum.dual) ≫ Z ≫ Λ' :=
  𝟙 (ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P ≫
      ((𝟙 (A ⊗ d.upperShadowDatum.dual) ⊗ₘ d.upperShadowDatum.ev) ≫ runit (A ⊗ d.upperShadowDatum.dual)) ≫ Z ≫ Λ') ⊗≫
  ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P ◁
      ((𝟙 (A ⊗ d.upperShadowDatum.dual) ⊗ₘ d.upperShadowDatum.ev) ◁ ((runitNat Z).inv ▷ Λ')) ⊗≫
  ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P ◁
      ((unitBlockMerge Z d.upperShadowDatum.ev).hom ▷ (runit Y' ≫ Λ')) ⊗≫
  (ShadowDatum.rcrSigmaPre d.upperShadowDatum d.upperShadowDatum N P).hom ▷
      ((Z ⊗ₘ d.upperShadowDatum.ev) ≫ runit Y' ≫ Λ') ⊗≫
  ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N ◁
      ((braidNat d.upperShadowDatum.ev Z).inv ▷ (runit Y' ≫ Λ')) ⊗≫
  ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N ◁
      ((d.upperShadowDatum.ev ⊗ₘ Z) ◁ ((braidUnitUIso Y').hom ▷ Λ')) ⊗≫
  ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N ◁
      ((blockUnitMerge d.upperShadowDatum.ev Z).inv ▷ (lunit Y' ≫ Λ')) ⊗≫
  ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N ◁
      ((d.upperShadowDatum.ev ⊗ₘ 𝟙 (A ⊗ d.upperShadowDatum.dual)) ◁ ((lunitNat Z).hom ▷ Λ')) ⊗≫
  (ShadowDatum.rcrKappaPre d.upperShadowDatum d.upperShadowDatum P N).inv ▷ (Z ≫ Λ') ⊗≫
  (ShadowDatum.rcrBetaPre d.upperShadowDatum (P ≫ (d.upperShadowDatum.T ≫ N))).hom ▷ (Z ≫ Λ') ⊗≫
  𝟙 (d.upperShadowDatum.coev ≫ braid d.upperShadowDatum.dual A ≫
      ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.upperShadowDatum.dual) ≫ Z ≫ Λ')

end Tail

/-- `str0' = Ψ'⁰_{1_X, Pi'}`, the hand straightening at the unit slot on the right, on G1's frame `openFrameR (𝟙 X)`. -/
noncomputable def rcrStr0 :
    openFrameR d M N P (𝟙 (A ⊗ d.dual)) ⟶
      d.evDual ≫ braid d.dual A ≫ ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual) ≫ 𝟙 (A ⊗ d.dual) ≫
        ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) :=
  rcrTail d N P (𝟙 (A ⊗ d.dual)) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))

/-- `str0' ; [G2]-[G6]`: the hand side of the right closed core (`lcrLambdaTail` at `(P ⊙ T' ⊙ N, M)`, no re-bracketing needed). -/
noncomputable def rcrHand : openFrameR d M N P (𝟙 (A ⊗ d.dual)) ⟶ d.esh.obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M) :=
  rcrStr0 d M N P ≫ lcrLambdaTail d (P ≫ (d.upperShadowDatum.T ≫ N)) M

end TwoDualizableData

end Cattrace
