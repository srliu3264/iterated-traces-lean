import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells

/-!
# `lem_right_composite_opening_core`, part `OpeningBridge.CoreDefs`: the words, `conn'` split, the two sides of the core (G1, stage 3)

The words and cells on which the core of the proof of `rightComposite_opening_bridge` (`…StraighteningBridge.OpeningBridge`) is stated:
`coreL` and `coreR` (the two sides of `openingCoreR_eq`, stated in the part `OpeningBridge.Core`); the bookkeeping deriving the bridge
from the core is the part `OpeningBridge.BridgeOfCore`.
`connRCore` is `conn'` without its two triangle insertions (its cells s1-s14), ending at the word
`E*_y ⊙ b' ⊙ X_N ⊙ E*_8-events ⊙ (1 ⊗ (1 ⊗ X_P)) ⊙ a•`; `connR_eq` recovers `conn'` as `connRCore` followed by the insertions
(`ins15R`, `ins16R`: `T*_A` after `b'` as `(E*_b, C*_a)`, `T_A` after `N` as `(C_c, E_d)`), by the coherence of the associators of `B`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The target word of `conn'`'s cells s1-s14: `E*_y ⊙ b' ⊙ X_N ⊙ (U_A ⊗ (L•_{A*} ⊙ (E*_8 ⊗ U) ⊙ a)) ⊙ (U_A ⊗ (U_{A*} ⊗ X_P)) ⊙ a•`,
the word `W'_+` with the events of `T*_A` (after `b'`) and of `T_A` (after `N`) not yet inserted. -/
abbrev connCoreTgt : unitObj B ⟶ (A ⊗ d.dual) ⊗ (A ⊗ d.dual) :=
  d.evDual ≫ braid d.dual A ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)

/-- `conn'` without its two triangle insertions: the cells s1-s14 of `connR` (`OpeningCells`), verbatim. -/
def connRCore : openW0R d N P ≅ connCoreTgt d N P :=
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
  Iso.refl _

/-- The insertion of `T*_A` after `b'` as the events `(E*_b, C*_a)` (`conn'`'s cell s15, verbatim). -/
def ins15R := whiskerLeftIso (d.evDual ≫ braid d.dual A) ((λ_ ((N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))).symm ≪≫ whiskerRightIso (pentRTStarTensor d ≪≫ upperTriangleOpen d d.dual) ((N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)))

/-- The insertion of `T_A` after `N` as the events `(C_c, E_d)` (`conn'`'s cell s16, verbatim). -/
def ins16R := whiskerLeftIso (d.evDual ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual)) ((λ_ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual))).symm ≪≫ whiskerRightIso (pentRTriangleTensor d ≪≫ lowerTriangleOpen d d.dual) ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)))

/-- `conn' = connRCore ; ins15 ; ins16` up to the associators of `B`. -/
theorem connR_eq : connR d M N P = connRCore d N P ≪⊗≫ ins15R d N P ≪⊗≫ ins16R d N P ≪⊗≫ Iso.refl _ := by
  ext
  simp only [connR, connRCore, ins15R, ins16R, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-! ### The core: the non-triangle cells of the two sides, on `⟨⟨N ⊙ T' ⊙ P⟩⟩ ⊙ C_1`

Everything in the bridge that is not the removal (`ι'⁻¹`) or the re-insertion (`conn'`'s s15, s16) of the triangles `T*_A`, `T_A`,
or the opening of their blocks on the right side (`pentRQplusOpen`'s `upperTriangleOpen`, `lowerTriangleOpen`), acts on the word
`⟨⟨N ⊙ T' ⊙ P⟩⟩ ⊙ C_1 : I ⟶ A ⊗ A*` with `X_M ⊙ b ⊙ E_6` passive behind it: on the left `κ'` (the transport `β⁻¹` and the twenty
cells of `kappaMirror`), `u'` and `conn'`'s cells s1-s14; on the right the splitting of `X_{N ⊙ T' ⊙ P}` (`ι'`'s first piece), `T'` read
as `T*` (`pentRTStar`) and opened (`upperTriangleOpen`), the two sink slides and the un-nesting. Both end at
`W⁰'-core ⊙ (1 ⊗ C*_2) ⊙ R_R ⊙ C*_7 ⊙ C_1` with `W⁰'-core = E*_y ⊙ b' ⊙ X_N ⊙ (E*_8 events) ⊙ (1 ⊗ (1 ⊗ X_P)) ⊙ a•` (`connCoreTgt`). -/

/-- The common target of the core: `connCoreTgt ⊙ (1 ⊗ C*_2) ⊙ R_R ⊙ (C*_7 ⊙ C_1)`. -/
abbrev coreTgt : unitObj B ⟶ A ⊗ d.dual :=
  connCoreTgt d N P ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev)

/-- The left side of the core: `(κ' ▷ C_1) ; (W⁰' ◁ u') ; (connRCore ▷ ((1 ⊗ C*_2) ⊙ R_R ⊙ C*_7 ⊙ C_1))`. -/
noncomputable def coreL : d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)) ≫ d.coev ⟶ coreTgt d N P :=
  ((kappaHeadR d N P).hom ▷ d.coev) ⊗≫
    (openW0R d N P ◁ (slotAssemblyR d.coevDual d.coevDual d.coev).hom) ⊗≫
    ((connRCore d N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev))) ⊗≫
    𝟙 (coreTgt d N P)

/-- `T'` read as `T*` and opened into the events `(E*_8, C*_7)`: `X_{T'} ≅ X_{T*} ≅ E*_8-events ⊙ C*_7-event`. -/
def openTp : d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual ≅
    (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) :=
  tensorRightIso₁₁ (pentRTStar d) d.dual ≪≫ upperTriangleOpen d d.dual

/-- The right side of the core: `X_{N ⊙ T' ⊙ P}` split (`ι'`'s first piece), `T'` opened (`openTp`), `P` past `C*_7`
(`sinkBottomPast⁻¹`), `C*_2` past `C*_7` (`sinkTopEmptyPast⁻¹`), `C*_2`'s pair un-nested onto `R` (`topSinkUnnest`): the cells
of `pre'` that do not open `T*_A`, `T_A`, on the word without them. -/
noncomputable def coreR : d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)) ≫ d.coev ⟶ coreTgt d N P :=
  (eqToHom (d.dsh_obj (N ≫ (d.upperShadowDatum.T ≫ P))) ▷ d.coev) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ (((tensorRightComp N (d.upperShadowDatum.T ≫ P) d.dual).symm ≪≫
      whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (tensorRightComp d.upperShadowDatum.T P d.dual).symm).hom ▷ (d.coevDual ≫ d.coev)))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((openTp d).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual ≫ d.coev))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ d.coev)))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((sinkTopEmptyPast d.coevDual d.coevDual).inv ▷ d.coev)))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((topSinkUnnest A d.dual d.coevDual).hom ▷ (d.coevDual ≫ d.coev))))))) ⊗≫
    𝟙 (coreTgt d N P)

end TwoDualizableData

end Cattrace
