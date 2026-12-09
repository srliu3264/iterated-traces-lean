import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper

/-!
# The cells of the right opening bridge (`lem_right_composite_opening_bridge`, definitions part)

G4's reading of the right straightening bridge's first half: the word `W⁰'` (the mirror necklace `Φ^{mir}(N, P)` of `κ'(N, T' ⊙ P)`
before its sinks), the frame `𝔚⁰'(Z) = W⁰' ⊙ (1 ⊗ C*_2) ⊙ R_R ⊙ Z ⊙ X_M ⊙ b ⊙ E_6` (the `A'`-frame `pentRFrameA` with `W'_+` replaced
by `W⁰'`), `κ'(N, T' ⊙ P)` read on `d.dsh` (`kappaHeadR`: the transport `β⁻¹` and all twenty cells of `kappaMirror`, since the right pair
`C*_7 ⊙ C_1` needs the sinks stacked at the end), the right assembly `u'` (`slotAssemblyR`), `pre⁰' = (κ' ▷ ⟨M⟩) ; S-open ; u'` (`pre0R`),
the frame conversion `frameAOpenR` (an equality of 1-cells, so that every composite is typed syntactically) and the connecting
isomorphism `conn' : W⁰' ≅ W'_+` (`connR`): the hexagon splitting the cyclic shift `P^{mir}` into `b_{A*,A}` and `b_{A*,A*⊗A}`, the
sources and the blocks `N`, `P` unmerged and carried to their places, `N` through `b'`, the second braid undone against the source
`E*_8` and the block `P`, then `T*_A` inserted before `N` and `T_A` after `N`. All definitions complete. The mirror of G1's left draft (`openW0`,
`openFrameG1`, `kappaHead`, `pre0`, `conn`); `d.upperShadowDatum.coev = d.evDual`, `.ev = d.coevDual`, `.dual = d.dual` by `rfl`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `W⁰'`: the prefix of the mirror necklace `Φ^{mir}(N, P)` of `κ'(N, T' ⊙ P)` before its sinks: `R•_I ⊙ (E*_y ⊗ E*_8) ⊙
((1 ⊗ N) ⊗ (1 ⊗ P)) ⊙ P^{mir}`, on the stack `(A ⊗ A*) ⊗ (A ⊗ A*)` (the counterpart of G1's `openW0`). -/
abbrev openW0R : unitObj B ⟶ (A ⊗ d.dual) ⊗ (A ⊗ d.dual) :=
  runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual

/-- G4's frame `𝔚⁰'(Z) = W⁰' ⊙ (1 ⊗ C*_2) ⊙ R_R ⊙ Z ⊙ X_M ⊙ b ⊙ E_6` (the `A'`-frame `pentRFrameA` with `W'_+` replaced by `W⁰'`). -/
abbrev openFrameR (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) : unitObj B ⟶ unitObj B :=
  openW0R d N P ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ Z ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)

/-- `κ'(N, T' ⊙ P)` read on `d.dsh`: the transport `β⁻¹` to the mirror functor and `kappaMirror` at the upper datum (all twenty
cells: the right pair `C*_7 ⊙ C_1` needs the sinks stacked at the end, `(C*_7 ⊗ C*_2) ⊙ R_I`). -/
def kappaHeadR : d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)) ≅
    runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
      (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B) :=
  (ShadowDatum.shadowTransportIso d.upperShadowDatum (N ≫ (d.upperShadowDatum.T ≫ P))).symm ≪≫
    ShadowDatum.kappaMirror d.upperShadowDatum d.upperShadowDatum N P

/-- The right assembly `u'_{Z₁,Z₂}`: `(Z₁ ⊗ K') ⊙ R_I ⊙ Z₂ ≅ (U_X ⊗ K') ⊙ R_X ⊙ (Z₁ ⊙ Z₂)` for a sink `K'` stacked with the slot's
first factor (the tensorator `unitBlockMerge` and the pseudonaturality of `R` at `Z₁`; the mirror of `slotAssembly`). -/
def slotAssemblyR {W X Y : B} (K' : W ⟶ unitObj B) (Z₁ : X ⟶ unitObj B) (Z₂ : unitObj B ⟶ Y) :
    (Z₁ ⊗ₘ K') ≫ runit (unitObj B) ≫ Z₂ ≅ ((𝟙 X ⊗ₘ K') ≫ runit X) ≫ (Z₁ ≫ Z₂) :=
  whiskerRightIso (unitBlockMerge Z₁ K').symm (runit (unitObj B) ≫ Z₂) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ K') (whiskerRightIso (runitNat Z₁) Z₂) ≪⊗≫ Iso.refl _

/-- `pre⁰' : ⟨⟨N ⊙ T' ⊙ P⟩⟩ ⊙ ⟨M⟩ ⟶ 𝔚⁰'(C*_7 ⊙ C_1)`: `κ'` on the first factor, then the assembly `u'` of `C*_7 ⊙ C_1` with `C*_2`. -/
noncomputable def pre0R : d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)) ≫ d.sh.obj M ⟶
    openFrameR d M N P (d.coevDual ≫ d.coev) :=
  ((kappaHeadR d N P).hom ▷ d.sh.obj M) ≫
    ((runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
      (d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B)) ◁ (pentRSOpen d M N P).hom) ⊗≫
    (openW0R d N P ◁ ((slotAssemblyR d.coevDual d.coevDual d.coev).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
    𝟙 (openFrameR d M N P (d.coevDual ≫ d.coev))

/-- `𝔚'_A(C*_7 ⊙ C_1)` as the word `W'_+ ⊙ (1 ⊗ C*_2) ⊙ R ⊙ (C*_7 ⊙ C_1) ⊙ X_M ⊙ b ⊙ E_6` (`pentRFrameA_obj`, an equality of 1-cells; the
conversion cell at which the chase passes from the functor's value to the word, so that every composite is typed syntactically). -/
def frameAOpenR : (pentRFrameA d M N P).obj (d.coevDual ≫ d.coev) ≅
    pentRWplus d M N P ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫ (M ⊗ₘ 𝟙 d.dual) ≫
      (braid A d.dual ≫ d.ev) :=
  eqToIso (pentRFrameA_obj d M N P (d.coevDual ≫ d.coev))

/-- `conn' : W⁰' ≅ W'_+`: the hexagon splitting the cyclic shift `P^{mir}` into `b_{A*,A}` and `b_{A*, A*⊗A}`, the sources and the
blocks `N`, `P` unmerged and carried to their places (the tensorators, the naturality of `R•`, the interchange law), `N` through `b'`,
the second braid undone against the source `E*_8` and the block `P` (the naturality of `b`, `b_{A*,I} = R• ; L•`, the naturality of `a`),
then `T*_A` inserted before `N` as the events `(E*_b, C*_a)` and `T_A` after `N` as `(C_c, E_d)`. -/
def connR : openW0R d N P ≅ pentRWplus d M N P :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P))) (whiskerRightIso (hexR d.dual A (d.dual ⊗ A)) ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual)) (whiskerRightIso ((blockUnitMerge (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ P)).symm) ((braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso ((blockUnitMerge d.evDual d.evDual).symm) (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ 𝟙 (unitObj B))) (whiskerRightIso (blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual) ((𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerRightIso ((runitInvNaturality d.evDual).symm) (((𝟙 d.dual ⊗ₘ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ≪⊗≫
  whiskerLeftIso (d.evDual) (whiskerRightIso ((runitInvNaturality (𝟙 d.dual ⊗ₘ N)).symm) ((𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.evDual)) (whiskerRightIso (blockInterchange (braid d.dual A) (𝟙 d.dual ⊗ₘ P)) (assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ N) ≫ runitInv (d.dual ⊗ A)) (whiskerRightIso (blockInterchange (braid d.dual A) d.evDual) ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ (𝟙 d.dual ⊗ₘ N)) (whiskerRightIso ((runitInvNaturality (braid d.dual A)).symm) ((𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual) (whiskerRightIso (braidNat (𝟙 d.dual) N) (runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ assoc A d.dual (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ runitInv (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.evDual)) (whiskerRightIso (whiskerRightIso (tensorIdLeft A d.dual (𝟙 d.dual ⊗ₘ P)).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)) ((𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ runitInv (A ⊗ d.dual)) (whiskerRightIso (whiskerRightIso (tensorIdLeft A d.dual d.evDual).symm (assoc A d.dual (d.dual ⊗ A)) ≪≫ assocNat (𝟙 A) (𝟙 d.dual) d.evDual) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual)) (whiskerRightIso ((runitInvTensor A d.dual).symm) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual)) (whiskerRightIso (whiskerLeftIso (𝟙 A ⊗ₘ runitInv d.dual) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) (tensorLeftComp A (braid d.dual (d.dual ⊗ A)) (assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ tensorLeftComp A (𝟙 d.dual ⊗ₘ d.evDual) ((𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)) ≪≫ (tensorLeftComp A (runitInv d.dual) ((𝟙 d.dual ⊗ₘ d.evDual) ≫ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (Iso.refl _ ≪⊗≫ (whiskerLeftIso (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) (whiskerRightIso (braidNat (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)) (assoc d.dual A d.dual)) ≪⊗≫ whiskerLeftIso (runitInv d.dual) (whiskerRightIso (braidNat (𝟙 d.dual) d.evDual) ((((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≪⊗≫ whiskerRightIso (braidUnitInvZeta d.dual) ((d.evDual ⊗ₘ 𝟙 d.dual) ≫ (((𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ≪⊗≫ whiskerLeftIso (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) (assocNat (𝟙 d.dual) P (𝟙 d.dual)) ≪⊗≫ Iso.refl _))) ≪≫ (tensorLeftComp A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))).symm)) (assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ braid d.dual A) ((λ_ ((N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))).symm ≪≫ whiskerRightIso (pentRTStarTensor d ≪≫ upperTriangleOpen d d.dual) ((N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  whiskerLeftIso (d.evDual ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual)) ((λ_ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))).symm ≪≫ whiskerRightIso (pentRTriangleTensor d ≪≫ lowerTriangleOpen d d.dual) ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))) ≪⊗≫
  Iso.refl _

end TwoDualizableData

end Cattrace
