import Cattrace.Paper.PairSwapStrandTransportDefs
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.QuasistrictInterchanger
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.BraidingNatRunitInv
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts
import Cattrace.Paper.PairSwapWordEquationCastsB
import Cattrace.Paper.PairSwapCastWordAlgebra
import Cattrace.Paper.PairSwapWordEquationCastsK

/-! # `PairSwapWordEquationCasts`: the cast letters of the lower pair-swap words (`lem_pair_swap_word_equation`, G2)

Under the quasistrict ruling (`SETUP.md`, `coord/changes/quasistrict.md`; G1's kit `Cattrace.Bicategory.Monoidal.Quasistrict`) every
trivialized structure cell is a cast (`IsCastIso`). This module proves that the cast letters of both words of the node's claims (a°), (b°) —
`sigmaLower d d M (𝟙 A)` and `necklaceTransport d M` (`Cattrace.Paper.PairSwapStrandTransportDefs`) — are casts, so that the word equation
reduces to the equation of their interchanger letters (the residue, closed by the laws of `QuasistrictInterchanger(Laws)`):
* (v2) the cyclic-shift braiding `Θ_{R,S} = cyclicShiftBraid` is a cast by `isCast_cyclicShiftBraid` of
  `Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts` (the three-block helper, which hosts the lower Θ rows);
and assembles the two words from the cast letters of `Cattrace.Paper.PairSwapWordEquationCastsK` (the κ cells `k2`…`k20`, `sigmaPlus/Minus`,
`pentagonInvPair`, the Fivefold casts (ii)) and of the mirror hand's `…CastsB`. Shared generic casts come from the mirror hand's `Cattrace.Paper.PairSwapWordEquationCastsB` ((iii), (iv), (vi): `unitorsAgreeIso`,
`braidNat` at a cast argument, `braidUnitLunit*`; the `CastWordₙ` predicates and the frame lemmas), G3's `QuasistrictCastsG3` (`xqs_isCast_lunitInvNaturality`, `xqs_isCast_lunitInvTensor`),
the erasenat hand's `XiUnitCastTools` (`IsCastHom`, T24) and G1's kit. Strictness is activated per section by
`attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`, never globally. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section CastFactors
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
namespace MonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `Σ_{f, R•_Y}` is a cast (`R•_Y` is a cast 1-cell). -/
theorem isCast_interchanger_runitInv_snd {X X' : B} (f : X ⟶ X') (Y : B) : IsCastIso (interchanger f (runitInv Y)) := by
  rw [runitInv_eqToHom]; exact isCast_interchanger_eqToHom_snd _ _
/-- `Σ_{f, a•_{Y,Z,W}}` is a cast. -/
theorem isCast_interchanger_assocInv_snd {X X' : B} (f : X ⟶ X') (Y Z W : B) : IsCastIso (interchanger f (assocInv Y Z W)) := by
  rw [assocInv_eqToHom]; exact isCast_interchanger_eqToHom_snd _ _
/-- `Σ_{f, L_Y}` is a cast. -/
theorem isCast_interchanger_lunit_snd {X X' : B} (f : X ⟶ X') (Y : B) : IsCastIso (interchanger f (lunit Y)) := by
  rw [lunit_eqToHom]; exact isCast_interchanger_eqToHom_snd _ _

end MonoidalBicategory
end CastFactors

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section LowerLeft

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .lower A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The LHS Σ-word.** `σ_{A,A}(M, U)` is, up to casts, the two interchanger letters `Σ_{C',C'}` (in the frame `L•_I ◁ b_{I,I} ◁ -`, whiskered
by the rest of the necklace) and `Σ_{E',E'}` (in the frame `… ◁ P_{A,A} ◁ (b_{aA,aA} ◁ -) ▷ L_I`): `s2`, `Θ` and the unit crossings are
casts, the two-sided `braidNat`s are the interchangers by Schommer-Pries's Lemma 2.29 (`braidNat_eq_interchanger`). -/
theorem sigmaLower_hom_castWord :
    CastWord₂ (sigmaLower d d M (𝟙 A)).hom
      ((lunitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ lunit (unitObj B)))
      (lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (cyclicShift A d.dual A d.dual ◁
        ((braid (d.dual ⊗ A) (d.dual ⊗ A) ◁ (interchanger d.ev d.ev).hom) ▷ lunit (unitObj B)))))) := by
  refine ⟨?p, ?q, ?r, ?main⟩
  case main =>
    conv_lhs =>
      unfold sigmaLower s1 s4
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.hom, eqToIso.inv,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        braidNat_eq_interchanger,
        IsCast.eq_eqToHom (isCast_cyclicShiftBraid _ _ _ _), IsCast.eq_eqToHom (isCast_s2_snd_id d d M),
        IsCast.eq_eqToHom isCast_braidUnitLunitInvIso, IsCast.eq_eqToHom isCast_braidUnitLunitIso,
        IsCast.eq_eqToHom (IsCastIso.inv isCast_braidUnitLunitInvIso), IsCast.eq_eqToHom (IsCastIso.inv isCast_braidUnitLunitIso),
        whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

end LowerLeft

section LowerRight

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .lower A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The inverse of the opening `κ°(M, U)` as a Σ-word**: `Σ_{E',E'}` (k19⁻¹), `Σ_{C',C'}` (k7⁻¹), `Σ_{C',M} ⊗ U_{a}` (k3⁻¹), each in its frame;
every other cell of `kappaCoreLower d d M (𝟙 A)` is a cast (`CastsK`, `CastsB`, the kit). -/
theorem kappaCoreLower_inv_castWord₃ :
    CastWord₃ (kappaCoreLower d d M (𝟙 A)).inv
      (lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (assocInv (A ⊗ d.dual) A d.dual ◁
        (braid ((A ⊗ d.dual) ⊗ A) d.dual ◁ (assocInv d.dual (A ⊗ d.dual) A ◁ ((assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ◁
          (assoc (d.dual ⊗ A) d.dual A ◁ ((interchanger d.ev d.ev).hom ▷ runit (unitObj B))))))))))
      (lunitInv (unitObj B) ◁ ((interchanger d.coev d.coev).hom ▷ (assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫
        (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)))
      (d.coev ◁ ((lunitInv A ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).map₂ ((interchanger d.coev M).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷
        ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)))) := by
  refine ⟨?p, ?q, ?r, ?s, ?main⟩
  case main =>
    conv_lhs =>
      unfold kappaCoreLower
      simp only [castIso_eq_eqToIso_choose (isCast_k2 _ _), castIso_eq_eqToIso_choose (isCast_k3_id d d),
        castIso_eq_eqToIso_choose (isCast_k5 _), castIso_eq_eqToIso_choose (isCast_k6 _ _), castIso_eq_eqToIso_choose (isCast_k8 _ _ _),
        castIso_eq_eqToIso_choose (isCast_k9 _ _), castIso_eq_eqToIso_choose (isCast_k10_id d d), castIso_eq_eqToIso_choose (isCast_k11 _ _ _),
        castIso_eq_eqToIso_choose (isCast_k12 _ _ _), castIso_eq_eqToIso_choose (isCast_k13_fst_id d d M),
        castIso_eq_eqToIso_choose (isCast_k13_snd_id d d M), castIso_eq_eqToIso_choose (isCast_k14 _ _),
        castIso_eq_eqToIso_choose (isCast_k16 _ _), castIso_eq_eqToIso_choose (isCast_k18 _),
        castIso_eq_eqToIso_choose (xqs_isCast_lunitInvTensor _ _), castIso_eq_eqToIso_choose (isCast_pentagonInvPair _ _ _ _),
        castIso_eq_eqToIso_choose (isCast_rightTwoUnitor _ _), castIso_eq_eqToIso_choose isCast_unitorsAgreeIso,
        castIso_eq_eqToIso_choose (isCast_sigmaPlus _ _), castIso_eq_eqToIso_choose (isCast_sigmaMinus _ _),
        castIso_eq_eqToIso_choose (isCast_braidNat_id_snd _), castIso_eq_eqToIso_choose (isCast_braidNat_id_fst _),
        castIso_eq_eqToIso_choose (isCast_blockUnitMerge _ _),
        pswB_unitBlockMerge_eq d.coev d.coev, pswB_unitBlockMerge_eq d.ev d.ev, blockInterchange_eq_interchanger_symm]
      unfold k3
      simp only [blockInterchange_eq_interchanger_symm, castIso_eq_eqToIso_choose (isCast_tensorRightComp _ _ _)]
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.hom, eqToIso.inv, Iso.symm_symm_eq,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod,
        whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **The opening `κ°(U, M)` as a Σ-word**: `Σ_{C',C'}⁻¹` (k7), `Σ_{M,E'}⁻¹ ⊗ U_{a}` (k10), `Σ_{E',E'}⁻¹` (k19). -/
theorem kappaCoreLower_hom_castWord₃ :
    CastWord₃ (kappaCoreLower d d (𝟙 A) M).hom
      (lunitInv (unitObj B) ◁ ((interchanger d.coev d.coev).inv ▷ (assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫
        (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)))
      (lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (assocInv (A ⊗ d.dual) A d.dual ◁
        ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).map₂ ((interchanger M d.ev).inv ×ₘ 𝟙 (𝟙 d.dual)) ▷
          ((runit A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)))))))
      (lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (assocInv (A ⊗ d.dual) A d.dual ◁
        (braid ((A ⊗ d.dual) ⊗ A) d.dual ◁ (assocInv d.dual (A ⊗ d.dual) A ◁ ((assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ◁
          (assoc (d.dual ⊗ A) d.dual A ◁ ((interchanger d.ev d.ev).inv ▷ runit (unitObj B)))))))))) := by
  refine ⟨?p, ?q, ?r, ?s, ?main⟩
  case main =>
    conv_lhs =>
      unfold kappaCoreLower
      simp only [castIso_eq_eqToIso_choose (isCast_k2 _ _), castIso_eq_eqToIso_choose (isCast_k3_id d d),
        castIso_eq_eqToIso_choose (isCast_k5 _), castIso_eq_eqToIso_choose (isCast_k6 _ _), castIso_eq_eqToIso_choose (isCast_k8 _ _ _),
        castIso_eq_eqToIso_choose (isCast_k9 _ _), castIso_eq_eqToIso_choose (isCast_k10_id d d), castIso_eq_eqToIso_choose (isCast_k11 _ _ _),
        castIso_eq_eqToIso_choose (isCast_k12 _ _ _), castIso_eq_eqToIso_choose (isCast_k13_fst_id d d M),
        castIso_eq_eqToIso_choose (isCast_k13_snd_id d d M), castIso_eq_eqToIso_choose (isCast_k14 _ _),
        castIso_eq_eqToIso_choose (isCast_k16 _ _), castIso_eq_eqToIso_choose (isCast_k18 _),
        castIso_eq_eqToIso_choose (xqs_isCast_lunitInvTensor _ _), castIso_eq_eqToIso_choose (isCast_pentagonInvPair _ _ _ _),
        castIso_eq_eqToIso_choose (isCast_rightTwoUnitor _ _), castIso_eq_eqToIso_choose isCast_unitorsAgreeIso,
        castIso_eq_eqToIso_choose (isCast_sigmaPlus _ _), castIso_eq_eqToIso_choose (isCast_sigmaMinus _ _),
        castIso_eq_eqToIso_choose (isCast_braidNat_id_snd _), castIso_eq_eqToIso_choose (isCast_braidNat_id_fst _),
        castIso_eq_eqToIso_choose (isCast_blockUnitMerge _ _),
        pswB_unitBlockMerge_eq d.coev d.coev, pswB_unitBlockMerge_eq d.ev d.ev, blockInterchange_eq_interchanger_symm]
      unfold k10
      simp only [blockInterchange_eq_interchanger_symm, castIso_eq_eqToIso_choose (isCast_tensorRightComp _ _ _)]
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.hom, eqToIso.inv, Iso.symm_symm_eq,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod,
        whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **The strand transport with its unit boxes as a Σ-word**: `(Σ⁺_M)⁻¹ ; τ°_M ; Σ⁻_M` is, up to casts, the zigzag exchange at `E'` (t3, in its
frame), the interchanger `Σ_{M,T'}` (t5, `blockInterchange M T'⁻¹ = Σ_{M,T'}` by (i)) and the zigzag exchange at `C'` (t6); `Σ±`, t2, t4 are casts. -/
theorem strandTransport_castWord₃ :
    CastWord₃ ((sigmaPlus d M).inv ≫ (strandTransport d M).hom ≫ (sigmaMinus d M).hom)
      (d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (zigzagExchangeEv d).hom)))
      (d.coev ◁ ((interchanger M d.TDual).hom ▷ (braid A d.dual ≫ d.ev)))
      ((zigzagExchangeCoev d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)) := by
  refine ⟨?p, ?q, ?r, ?s, ?main⟩
  case main =>
    conv_lhs =>
      unfold strandTransport
      simp only [castIso_eq_eqToIso_choose (isCast_k2 _ _), castIso_eq_eqToIso_choose (isCast_k3_id d d),
        castIso_eq_eqToIso_choose (isCast_k5 _), castIso_eq_eqToIso_choose (isCast_k6 _ _), castIso_eq_eqToIso_choose (isCast_k8 _ _ _),
        castIso_eq_eqToIso_choose (isCast_k9 _ _), castIso_eq_eqToIso_choose (isCast_k10_id d d), castIso_eq_eqToIso_choose (isCast_k11 _ _ _),
        castIso_eq_eqToIso_choose (isCast_k12 _ _ _), castIso_eq_eqToIso_choose (isCast_k13_fst_id d d M),
        castIso_eq_eqToIso_choose (isCast_k13_snd_id d d M), castIso_eq_eqToIso_choose (isCast_k14 _ _),
        castIso_eq_eqToIso_choose (isCast_k16 _ _), castIso_eq_eqToIso_choose (isCast_k18 _),
        castIso_eq_eqToIso_choose (xqs_isCast_lunitInvTensor _ _), castIso_eq_eqToIso_choose (isCast_pentagonInvPair _ _ _ _),
        castIso_eq_eqToIso_choose (isCast_rightTwoUnitor _ _), castIso_eq_eqToIso_choose isCast_unitorsAgreeIso,
        castIso_eq_eqToIso_choose (isCast_sigmaPlus _ _), castIso_eq_eqToIso_choose (isCast_sigmaMinus _ _),
        castIso_eq_eqToIso_choose (isCast_braidNat_id_snd _), castIso_eq_eqToIso_choose (isCast_braidNat_id_fst _),
        castIso_eq_eqToIso_choose (isCast_blockUnitMerge _ _),
        pswB_unitBlockMerge_eq d.coev d.coev, pswB_unitBlockMerge_eq d.ev d.ev, blockInterchange_eq_interchanger_symm]
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.hom, eqToIso.inv, Iso.symm_symm_eq,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod,
        whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

end LowerRight

end ShadowDatum


section Exchange

variable {B : Type u} [Bicategory.{w, v} B]

/-- Changing the 1-cell of a left whisker along an equation is a cast conjugation. -/
theorem whiskerLeft_eq_of_eq {X Y Z : B} {e e' : X ⟶ Y} (h : e = e') {f g : Y ⟶ Z} (θ : f ⟶ g) :
    e ◁ θ = eqToHom (by rw [h]) ≫ e' ◁ θ ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- Changing the 1-cell of a right whisker along an equation is a cast conjugation. -/
theorem whiskerRight_eq_of_eq {X Y Z : B} {f g : X ⟶ Y} (θ : f ⟶ g) {e e' : Y ⟶ Z} (h : e = e') :
    θ ▷ e = eqToHom (by rw [h]) ≫ θ ▷ e' ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- `L = c ≫ θ ≫ c` from `θ = c ≫ L ≫ c`. -/
private theorem cw_symm {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} (h : CastWord₁ θ L) : CastWord₁ L θ := by
  obtain ⟨p, q, hθ⟩ := h
  exact ⟨p.symm, q.symm, by
    rw [hθ]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]⟩

end Exchange

section Whisk
variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

theorem whiskerLeft_whiskerRight_eq' {X Y Z W : B} (e : X ⟶ Y) {f g : Y ⟶ Z} (θ : f ⟶ g) (h : Z ⟶ W) :
    e ◁ (θ ▷ h) = eqToHom (Category.assoc e f h).symm ≫ (e ◁ θ) ▷ h ≫ eqToHom (Category.assoc e g h) := by
  rw [whisker_assoc]; simp [Bicategory.Strict.associator_eqToIso]

theorem whiskerLeft_whiskerLeft_eq {X Y Z W : B} (e : X ⟶ Y) (e' : Y ⟶ Z) {f g : Z ⟶ W} (θ : f ⟶ g) :
    e ◁ (e' ◁ θ) = eqToHom (Category.assoc e e' f).symm ≫ (e ≫ e') ◁ θ ≫ eqToHom (Category.assoc e e' g) := by
  rw [comp_whiskerLeft]; simp [Bicategory.Strict.associator_eqToIso]

theorem whiskerRight_whiskerRight_eq {X Y Z W : B} {f g : X ⟶ Y} (θ : f ⟶ g) (h : Y ⟶ Z) (k : Z ⟶ W) :
    (θ ▷ h) ▷ k = eqToHom (Category.assoc f h k) ≫ θ ▷ (h ≫ k) ≫ eqToHom (Category.assoc g h k).symm := by
  rw [whiskerRight_comp]; simp [Bicategory.Strict.associator_eqToIso]

/-- `θ = c ≫ e ◁ θ ≫ c` when `e = 𝟙`. -/
private theorem cw_id_whiskerLeft {X Z : B} {e : X ⟶ X} (he : e = 𝟙 X) {f g : X ⟶ Z} (θ : f ⟶ g) : CastWord₁ θ (e ◁ θ) := by
  subst he
  exact ⟨(Category.id_comp _).symm, Category.id_comp _, by
    simp only [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]⟩

end Whisk

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section LowerExchange

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .lower A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The tail of `κ°(M, U)⁻¹` between its letters: the frame of `K₂` (the circuit tail) equals the frame after `K₁` (the necklace tail
with the evaluations in the circuit order), by the underlying equations of the cast cells k8–k18. -/
theorem kappaInv_tail_eq :
    assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
        ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev =
      ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫
        assocInv d.dual (A ⊗ d.dual) A ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
        ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) := by
  have e8 := (isCast_k8 d d M).choose
  have e9 := (isCast_k9 d (𝟙 A)).choose
  have e10 := (isCast_k10_id d d).choose
  have e11 := (isCast_k11 d d (𝟙 A)).choose
  have e12 := (isCast_k12 d d (𝟙 A)).choose
  have e13 := (isCast_k13_fst_id d d M).choose
  have e14 := (isCast_k14 d d).choose
  have e15 := (isCast_pentagonInvPair d.dual A d.dual A).choose
  have e16 := (isCast_k16 d d).choose
  have e17 := (isCast_rightTwoUnitor d.dual A).choose
  have e18 := (isCast_k18 d).choose
  unfold rightTwoUnitorSrc rightTwoUnitorTgt at e17
  rw [reassoc_of% e8, reassoc_of% e9, reassoc_of% e10, reassoc_of% e11, reassoc_of% e12,
    ← Category.assoc ((𝟙 (A ⊗ d.dual) ⊗ₘ M ⊗ₘ 𝟙 d.dual)), e13, reassoc_of% e14, e15]
  simp only [Category.assoc]
  rw [reassoc_of% e16, ← reassoc_of% e17, e18]

/-- The necklace tail (the frame of the LHS letter `L_C`) equals the frame before `K₁` (`P` unfolded, `E' ⊗ E'` split, `L_I = R_I`). -/
theorem necklaceTail_eq :
    ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ lunit (unitObj B) =
      ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫
        assocInv d.dual (A ⊗ d.dual) A ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
        ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B) := by
  rw [tensorHom_eq_comp d.ev d.ev, (isCast_unitorsAgreeIso (B := B)).choose]
  simp only [cyclicShift, Category.assoc]

/-- **First closed step of the residue: the letter `Σ_{C',C'}` of `κ°(M,U)⁻¹` is the LHS letter.** Exchanging `K₁` (which acts in the tail)
with `K₂` (which acts on the cups) by `whisker_exchange`, `κ°(M,U)⁻¹ = cast ≫ K₂* ≫ cast ≫ K₁* ≫ cast ≫ K₃ ≫ cast` with `K₂*` the
`Σ_{C',C'}` letter in the necklace frame — the frame of the LHS letter `L_C` (`lhsLetterC_frame`, `necklaceTail_eq`) — and `K₁*` the
`Σ_{E',E'}` letter behind the split cups. -/
theorem kappaCoreLower_inv_castWord₃_exchanged :
    CastWord₃ (kappaCoreLower d d M (𝟙 A)).inv
      (lunitInv (unitObj B) ◁ ((interchanger d.coev d.coev).hom ▷
        (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫
          assocInv d.dual (A ⊗ d.dual) A ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
          ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B))))
      (lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁
        (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (assocInv (A ⊗ d.dual) A d.dual ◁
        (braid ((A ⊗ d.dual) ⊗ A) d.dual ◁ (assocInv d.dual (A ⊗ d.dual) A ◁ ((assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ◁
          (assoc (d.dual ⊗ A) d.dual A ◁ ((interchanger d.ev d.ev).hom ▷ runit (unitObj B))))))))))
      (d.coev ◁ ((lunitInv A ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).map₂ ((interchanger d.coev M).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷
        ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)))) := by
  obtain ⟨p, q, r, s, h⟩ := kappaCoreLower_inv_castWord₃ d M
  refine ⟨?p, rfl, ?r, ?s, ?main⟩
  case main =>
    rw [h, whiskerLeft_eq_of_eq (tensorHom_eq_comp d.coev d.coev),
      whiskerRight_eq_of_eq (interchanger d.coev d.coev).hom (kappaInv_tail_eq d M)]
    simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [← whiskerLeft_comp_assoc, whisker_exchange, whiskerLeft_comp_assoc]

/-- **The LHS letter `L_C` is `K₂*`**, the `Σ_{C',C'}` letter of `κ°(M,U)⁻¹` in the necklace frame (`lhsLetterC_frame`, `necklaceTail_eq`). -/
theorem lhsLetterC_castWord :
    CastWord₁
      ((lunitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ lunit (unitObj B)))
      (lunitInv (unitObj B) ◁ ((interchanger d.coev d.coev).hom ▷
        (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫
          assocInv d.dual (A ⊗ d.dual) A ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
          ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B)))) := by
  refine ⟨?p, ?q, ?main⟩
  case main =>
    conv_lhs =>
      rw [lhsLetterC_frame, whiskerRight_eq_of_eq (interchanger d.coev d.coev).hom (necklaceTail_eq d M)]
      simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans, eqToHom_trans_assoc]

end LowerExchange

section Zigzag

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .lower A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **(t3) opened.** The zigzag exchange at `E'` is, up to casts, the single letter `Σ_{E',E'}⁻¹` in the frame of the zigzag word:
`CastsB` (v) `pswB_zetaEvR_trans_zetaEvL_symm_hom` conjugated by the five-fold splittings (casts, `CastsK`). -/
theorem zigzagExchangeEv_hom_castWord₁ :
    CastWord₁ (zigzagExchangeEv d).hom
      ((𝟙 d.dual ⊗ₘ lunitInv A) ◁ (𝟙 d.dual ⊗ₘ (d.coev ⊗ₘ 𝟙 A)) ◁ (𝟙 d.dual ⊗ₘ assoc A d.dual A) ◁ assocInv d.dual A (d.dual ⊗ A) ◁
        ((interchanger d.ev d.ev).inv ▷ lunit (unitObj B))) :=
  CastWord₁.conj₂ (IsCastIso.whiskerRightIso (isCast_tensorLeftFivefold _ _ _ _ _ _) _)
    ⟨_, _, d.toOneDualizableData.toDualPair.pswB_zetaEvR_trans_zetaEvL_symm_hom⟩
    (IsCastIso.whiskerRightIso (isCast_tensorRightFivefold _ _ _ _ _ _).symm _)

/-- **(t6) opened.** The zigzag exchange at `C'` is, up to casts, the single letter `Σ_{C',C'}` in the frame of the zigzag word
(`CastsB` (v) `pswB_zetaCoevL_trans_zetaCoevR_symm_hom`). -/
theorem zigzagExchangeCoev_hom_castWord₁ :
    CastWord₁ (zigzagExchangeCoev d).hom
      (runitInv (unitObj B) ◁ ((interchanger d.coev d.coev).hom ▷
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ lunit d.dual)))) :=
  CastWord₁.conj₂ (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftFivefold _ _ _ _ _ _))
    ⟨_, _, d.toOneDualizableData.toDualPair.pswB_zetaCoevL_trans_zetaCoevR_symm_hom⟩
    (IsCastIso.whiskerLeftIso _ (isCast_tensorRightFivefold _ _ _ _ _ _).symm)

end Zigzag

section StepOne

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .lower A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem tailNoBox_eq :
    assocInv (A ⊗ d.dual) A d.dual ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫
        (𝟙 A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev =
      assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫ assocInv d.dual (A ⊗ d.dual) A ≫
        (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
        ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) := by
  have e9 := (isCast_k9 d (𝟙 A)).choose
  have e10 := (isCast_k10_id d d).choose
  have e11 := (isCast_k11 d d (𝟙 A)).choose
  have e12 := (isCast_k12 d d (𝟙 A)).choose
  have e14 := (isCast_k14 d d).choose
  have e15 := (isCast_pentagonInvPair d.dual A d.dual A).choose
  have e16 := (isCast_k16 d d).choose
  have e17 := (isCast_rightTwoUnitor d.dual A).choose
  have e18 := (isCast_k18 d).choose
  unfold rightTwoUnitorSrc rightTwoUnitorTgt at e17
  have eid : (𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (A ⊗ d.dual) = 𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) := by
    have h1 : 𝟙 A ⊗ₘ 𝟙 d.dual = 𝟙 (A ⊗ d.dual) := MonoidalBicategory.tensor_map_id (A, d.dual)
    rw [h1]; exact MonoidalBicategory.tensor_map_id (A ⊗ d.dual, A ⊗ d.dual)
  rw [reassoc_of% e9, reassoc_of% e10, reassoc_of% e11, reassoc_of% e12, eid, Category.id_comp, reassoc_of% e14, e15]
  simp only [Category.assoc]
  rw [reassoc_of% e16, ← reassoc_of% e17, e18]

/-- K₃ transported to the necklace frame: `Σ_{C',M} ⊗ U_a` (k3⁻¹) is `Σ_{C', M ⊗ U_a}` behind the right cup, by (D-i). -/
theorem K₃_castWord₁ :
    CastWord₁
      (d.coev ◁ ((lunitInv A ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).map₂ ((interchanger d.coev M).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷
        ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev))))
      (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ d.coev) ◁ ((interchanger d.coev (M ⊗ₘ 𝟙 d.dual)).hom ▷
        (assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫ assocInv d.dual (A ⊗ d.dual) A ≫
          (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
          ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))))) := by
  have hR : (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ 𝟙 d.dual) ≫
        braid A d.dual ≫ d.ev =
      assoc (A ⊗ d.dual) A d.dual ≫ (assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫
        assocInv d.dual (A ⊗ d.dual) A ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
        ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)) := by
    rw [← tailNoBox_eq d]; symm
    rw [← Category.assoc, ← (isCast_assocUnit (A ⊗ d.dual) A d.dual).choose, Category.id_comp]
  have hL : lunitInv A ⊗ₘ 𝟙 d.dual = lunitInv (A ⊗ d.dual) ≫ assocInv (unitObj B) A d.dual :=
    (xqs_isCast_lunitInvTensor A d.dual).choose
  have hN : d.coev ≫ lunitInv (A ⊗ d.dual) = lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev) :=
    (xqs_isCast_lunitInvNaturality d.coev).choose
  refine ⟨?p, ?q, ?main⟩
  case main =>
    conv_lhs =>
      rw [whiskerRight_eq_of_eq _ hR, whiskerRight_comp_eq, whiskerLeft_eq_of_eq hL, comp_whiskerLeft]
      simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans, eqToHom_trans_assoc,
        Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
      rw [whiskerLeft_whiskerRight_eq' (assocInv (unitObj B) A d.dual), whiskerLeft_whiskerRight_eq' (assocInv (unitObj B) A d.dual),
        interchanger_tensorHom_id_assoc_conj]
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
        MonoidalBicategory.DualPair.eqToHom_whiskerRight', eqToHom_trans, eqToHom_trans_assoc]
      rw [whiskerLeft_whiskerLeft_eq d.coev, whiskerLeft_eq_of_eq hN, comp_whiskerLeft]
      simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans, eqToHom_trans_assoc,
        Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]

/-- `κ°(M,U)⁻¹` with `K₃` transported into the necklace frame and exchanged with `K₁*`: the letters are `Σ_{C',C'}` (K₂*) and then,
adjacent in one frame, `Σ_{C', M⊗U_a}` (K₃'', on the cups/box segment with the evaluation tail still in necklace order) followed by
`Σ_{E',E'}` (K₁*', behind the cups with the box already before the inner cup). -/
theorem kappaInv_castWord₂_exch₂ :
    CastWord₂ (kappaCoreLower d d M (𝟙 A)).inv
      (lunitInv (unitObj B) ◁ ((interchanger d.coev d.coev).hom ▷
        (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫
          assocInv d.dual (A ⊗ d.dual) A ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
          ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B))))
      (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ d.coev) ◁ ((interchanger d.coev (M ⊗ₘ 𝟙 d.dual)).hom ▷
        (assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫ assocInv d.dual (A ⊗ d.dual) A ≫
          (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
          ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B)))) ≫
       lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ d.coev) ◁ (((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁
        (assocInv (A ⊗ d.dual) A d.dual ◁ (braid ((A ⊗ d.dual) ⊗ A) d.dual ◁ (assocInv d.dual (A ⊗ d.dual) A ◁
          ((assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ◁ (assoc (d.dual ⊗ A) d.dual A ◁ ((interchanger d.ev d.ev).hom ▷ runit (unitObj B)))))))))) := by
  obtain ⟨p, q, r, s, h⟩ := kappaCoreLower_inv_castWord₃_exchanged d M
  obtain ⟨p', q', h'⟩ := K₃_castWord₁ d M
  have hbox : (𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual) = 𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual) := by
    rw [show 𝟙 A ⊗ₘ 𝟙 d.dual = 𝟙 (A ⊗ d.dual) from MonoidalBicategory.tensor_map_id (A, d.dual)]
  refine ⟨?p, ?q, ?r, ?main⟩
  case main =>
    conv_lhs =>
      rw [h, h', comp_whiskerLeft, whiskerLeft_eq_of_eq hbox]
      simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
      rw [whiskerLeft_whiskerLeft_eq (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))]
      simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, whisker_exchange, whiskerLeft_comp, whiskerLeft_comp_assoc]
    conv_rhs => simp only [Category.assoc]

/-- (t3) in its frame in the strand transport: `C' ◁ (M⊗1) ◁ b ◁ (zigzag letter)`. -/
theorem T₁_castWord₁ :
    CastWord₁ (d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (zigzagExchangeEv d).hom)))
      (d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((𝟙 d.dual ⊗ₘ lunitInv A) ◁ (𝟙 d.dual ⊗ₘ (d.coev ⊗ₘ 𝟙 A)) ◁
        (𝟙 d.dual ⊗ₘ assoc A d.dual A) ◁ assocInv d.dual A (d.dual ⊗ A) ◁ ((interchanger d.ev d.ev).inv ▷ lunit (unitObj B)))))) :=
  CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _ (zigzagExchangeEv_hom_castWord₁ d)))

/-- F₁: the frame of `K₁*'` (necklace-side, the box before the inner cup) equals the frame of the t3 letter (circuit-side). -/
theorem frameF₁_eq :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev) ≫ ((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫
        assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫ assocInv d.dual (A ⊗ d.dual) A ≫
        (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A =
      d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ (𝟙 d.dual ⊗ₘ lunitInv A) ≫ (𝟙 d.dual ⊗ₘ (d.coev ⊗ₘ 𝟙 A)) ≫
        (𝟙 d.dual ⊗ₘ assoc A d.dual A) ≫ assocInv d.dual A (d.dual ⊗ A) := by
  have hN : d.coev ≫ lunitInv (A ⊗ d.dual) = lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev) :=
    (xqs_isCast_lunitInvNaturality d.coev).choose
  have hN₂ : (M ⊗ₘ 𝟙 d.dual) ≫ lunitInv (A ⊗ d.dual) = lunitInv (A ⊗ d.dual) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) :=
    (xqs_isCast_lunitInvNaturality (M ⊗ₘ 𝟙 d.dual)).choose
  have hL : lunitInv A ⊗ₘ 𝟙 d.dual = lunitInv (A ⊗ d.dual) ≫ assocInv (unitObj B) A d.dual :=
    (xqs_isCast_lunitInvTensor A d.dual).choose
  have hA : (d.coev ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual =
      assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) := tensorHom_assoc_comp_assocInv d.coev (𝟙 A) (𝟙 d.dual)
  have h1 : 𝟙 A ⊗ₘ 𝟙 d.dual = 𝟙 (A ⊗ d.dual) := MonoidalBicategory.tensor_map_id (A, d.dual)
  have hB₁ := braid_natural_id_snd (Y := d.dual) (d.coev ⊗ₘ 𝟙 A)
  have hB₂ := braid_natural_id_snd (Y := d.dual) (lunitInv A)
  have e15 := (isCast_pentagonInvPair d.dual A d.dual A).choose
  have eU := (isCast_assocUnit d.dual A (d.dual ⊗ A)).choose
  simp only [Category.assoc]
  rw [← reassoc_of% hN, ← reassoc_of% hN₂, ← h1, reassoc_of% hA, ← reassoc_of% hL, reassoc_of% hB₁, reassoc_of% hB₂, e15]
  simp only [Category.assoc]
  rw [← eU, Category.comp_id]

/-- **The first true cancellation: `K₁*'` against (t3).** In any frame-matching composite, the `Σ_{E',E'}` letter of `κ°(M,U)⁻¹` (behind
the cups, the box before the inner cup) followed by a cast and the `Σ_{E',E'}⁻¹` letter of the zigzag exchange at `E'` is a cast. -/
theorem K₁T₁_cancel (h : lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev) ≫ ((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫
      assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫ assocInv d.dual (A ⊗ d.dual) A ≫
      (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) =
    d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ (𝟙 d.dual ⊗ₘ lunitInv A) ≫ (𝟙 d.dual ⊗ₘ (d.coev ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual A) ≫
      assocInv d.dual A (d.dual ⊗ A) ≫ ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ≫ lunit (unitObj B)) :
    lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ d.coev) ◁ (((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁
        (assocInv (A ⊗ d.dual) A d.dual ◁ (braid ((A ⊗ d.dual) ⊗ A) d.dual ◁ (assocInv d.dual (A ⊗ d.dual) A ◁
          ((assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ◁ (assoc (d.dual ⊗ A) d.dual A ◁ ((interchanger d.ev d.ev).hom ▷ runit (unitObj B))))))))) ≫
      eqToHom h ≫
      d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((𝟙 d.dual ⊗ₘ lunitInv A) ◁ (𝟙 d.dual ⊗ₘ (d.coev ⊗ₘ 𝟙 A)) ◁
        (𝟙 d.dual ⊗ₘ assoc A d.dual A) ◁ assocInv d.dual A (d.dual ⊗ A) ◁ ((interchanger d.ev d.ev).inv ▷ lunit (unitObj B))))) =
    eqToHom (by simp only [Category.assoc]; rw [reassoc_of% (frameF₁_eq d M), (isCast_unitorsAgreeIso (B := B)).choose]) := by
  have e20 : lunit (unitObj B) = runit (unitObj B) := (isCast_unitorsAgreeIso (B := B)).choose
  simp only [whiskerLeft_whiskerLeft_eq, whiskerLeft_comp, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]
  rw [whiskerLeft_eq_of_eq (frameF₁_eq d M).symm, whiskerRight_eq_of_eq _ e20]
  simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, eqToHom_trans]

/-- (t6) in its frame in the strand transport: `(zigzag letter) ▷ ((M ⊗ 1) ≫ b ≫ E')`. -/
theorem T₃_castWord₁ :
    CastWord₁ ((zigzagExchangeCoev d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev))
      ((runitInv (unitObj B) ◁ ((interchanger d.coev d.coev).hom ▷
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ lunit d.dual)))) ▷
        ((M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)) :=
  CastWord₁.whiskerRight (zigzagExchangeCoev_hom_castWord₁ d) _

/-- F₂ (head): the inner loop written on the right strand after `a` equals the inner loop written on the left strand before `a⁻¹`:
`a ⊙ (U_A ⊗ a•) ⊙ (U_A ⊗ (E' ⊗ U_a)) ⊙ (U_A ⊗ L_a) = a• ⊙ U ⊙ (a ⊗ U_a) ⊙ ((U_A ⊗ E') ⊗ U_a) ⊙ (R_A ⊗ U_a)` (all casts but `E'`, GM2). -/
theorem frameF₂_head_eq :
    assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ lunit d.dual) =
      assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
        ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) := by
  have hid : (𝟙 (A ⊗ d.dual) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual = 𝟙 (((A ⊗ d.dual) ⊗ A) ⊗ d.dual) := by
    rw [show 𝟙 (A ⊗ d.dual) ⊗ₘ 𝟙 A = 𝟙 ((A ⊗ d.dual) ⊗ A) from MonoidalBicategory.tensor_map_id _]
    exact MonoidalBicategory.tensor_map_id _
  have hM : runit A ⊗ₘ 𝟙 d.dual = assoc A (unitObj B) d.dual ≫ (𝟙 A ⊗ₘ lunit d.dual) :=
    middleTwoUnitorSrc_eq_middleTwoUnitorTgt A d.dual
  have hT := (isCast_assocNat (𝟙 A) d.ev (𝟙 d.dual)).choose
  obtain ⟨p1, hp1⟩ := MonoidalBicategory.IsCastHom.tensorHom (IsCastHom.id A) (⟨_, assocInv_eqToHom d.dual A d.dual⟩ : IsCastHom (assocInv d.dual A d.dual))
  obtain ⟨p2, hp2⟩ := MonoidalBicategory.IsCastHom.tensorHom (⟨_, assoc_eqToHom A d.dual A⟩ : IsCastHom (assoc A d.dual A)) (IsCastHom.id d.dual)
  rw [hid, Category.id_comp, hM, reassoc_of% hT, hp1, hp2, assoc_eqToHom, assoc_eqToHom, assocInv_eqToHom]
  simp only [eqToHom_trans_assoc]

/-- F₂: the frame of t6's letter (after `runitInv I ◁ Σ ▷ -`) equals the frame of `K'₁` (after `lunitInv I ◁ Σ⁻¹ ▷ -`). -/
theorem frameF₂_eq :
    (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ lunit d.dual)) ≫
        (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev =
      assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
        ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev := by
  rw [frameF₂_head_eq]; simp only [Category.assoc]

/-- **The second true cancellation: (t6) against `K'₁`.** `Σ_{C',C'}` of the zigzag exchange at `C'`, a cast, then `Σ_{C',C'}⁻¹` of `κ°(U,M)`
is a cast. -/
theorem T₃K'₁_cancel (h : (runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫
      assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ lunit d.dual)) ≫
        (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev =
    lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫
      assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
        ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) :
    (runitInv (unitObj B) ◁ ((interchanger d.coev d.coev).hom ▷
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ lunit d.dual)))) ▷
        ((M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) ≫
      eqToHom h ≫
      lunitInv (unitObj B) ◁ ((interchanger d.coev d.coev).inv ▷ (assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫
        (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)) =
    eqToHom (by rw [(pswB_isCast_lunitInvIsoRunitInv (B := B)).choose]; simp only [Category.assoc]; rw [reassoc_of% (frameF₂_head_eq d)]) := by
  have eLR : runitInv (unitObj B) = lunitInv (unitObj B) := (pswB_isCast_lunitInvIsoRunitInv (B := B)).choose.symm
  rw [whiskerLeft_whiskerRight_assoc_eq, whiskerRight_whiskerRight_eq, whiskerLeft_eq_of_eq eLR, whiskerRight_eq_of_eq _ (frameF₂_eq d M)]
  simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]

end StepOne

section StepFour
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .lower A) (M : A ⟶ A)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **(t5) split by (C):** `Σ_{M,T'}`, `T' = R•_a ⊙ (U_a ⊗ C') ⊙ a• ⊙ (E' ⊗ U_a) ⊙ L_a`, is up to casts `Σ_{M, U_a ⊗ C'}` followed by
`Σ_{M, E' ⊗ U_a}` in their frames; the three other factors `Σ_{M,R•}`, `Σ_{M,a•}`, `Σ_{M,L}` are casts. -/
theorem interchanger_TDual_castWord₂ :
    CastWord₂ (interchanger M d.TDual).hom
      ((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((interchanger M (𝟙 d.dual ⊗ₘ d.coev)).hom ▷
        (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))
      ((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.coev)) ◁ ((𝟙 A ⊗ₘ assocInv d.dual A d.dual) ◁
        ((interchanger M (d.ev ⊗ₘ 𝟙 d.dual)).hom ▷ (𝟙 A ⊗ₘ lunit d.dual))))) := by
  refine ⟨?p, ?q, ?r, ?main⟩
  case main =>
    conv_lhs =>
      rw [interchanger_comp_right_eqToHom, interchanger_comp_right_eqToHom, interchanger_comp_right_eqToHom,
        interchanger_comp_right_eqToHom]
      rw [IsCast.eq_eqToHom (isCast_interchanger_runitInv_snd M d.dual), IsCast.eq_eqToHom (isCast_interchanger_assocInv_snd M d.dual A d.dual),
        IsCast.eq_eqToHom (isCast_interchanger_lunit_snd M d.dual)]
      simp only [comp_whiskerRight, whiskerLeft_comp, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
        MonoidalBicategory.DualPair.eqToHom_whiskerRight', Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id]

/-- (t5) in its frame in the strand transport, split: `T₂ = C' ◁ (Σ_{M,T'} ▷ (b ⊙ E'))` is `T₂ₐ` (Σ_{M,U_a⊗C'}) then `T₂ᵦ` (Σ_{M,E'⊗U_a}). -/
theorem T₂_castWord₂ :
    CastWord₂ (d.coev ◁ ((interchanger M d.TDual).hom ▷ (braid A d.dual ≫ d.ev)))
      (d.coev ◁ (((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((interchanger M (𝟙 d.dual ⊗ₘ d.coev)).hom ▷
        (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ▷ (braid A d.dual ≫ d.ev)))
      (d.coev ◁ (((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.coev)) ◁ ((𝟙 A ⊗ₘ assocInv d.dual A d.dual) ◁
        ((interchanger M (d.ev ⊗ₘ 𝟙 d.dual)).hom ▷ (𝟙 A ⊗ₘ lunit d.dual))))) ▷ (braid A d.dual ≫ d.ev))) :=
  CastWord₂.whiskerLeft _ (CastWord₂.whiskerRight (interchanger_TDual_castWord₂ d M) _)

/-- `K'₂`'s letter `Σ_{M,E'}⁻¹ ⊗ U_a`, conjugated by `a•_{A,a⊗A,a}` and `a_{A,I,a}`, is `Σ_{M, E' ⊗ U_a}⁻¹` ((D-i), inverted). -/
theorem K'₂_letter_castWord₁ :
    CastWord₁ ((assocInv A (d.dual ⊗ A) d.dual ◁ (tensorFun B).map₂ ((interchanger M d.ev).inv ×ₘ 𝟙 (𝟙 d.dual))) ▷
        assoc A (unitObj B) d.dual)
      (interchanger M (d.ev ⊗ₘ 𝟙 d.dual)).inv := by
  have h : CastWord₁ (whiskerRightIso (whiskerLeftIso (assocInv A (d.dual ⊗ A) d.dual)
      ((tensorFun B).map₂Iso (Iso.prod (interchanger M d.ev) (Iso.refl (𝟙 d.dual))))) (assoc A (unitObj B) d.dual)).hom
      (interchanger M (d.ev ⊗ₘ 𝟙 d.dual)).hom :=
    ⟨interchanger_tensorHom_id_src_eq_assoc M d.ev d.dual, (interchanger_tensorHom_id_tgt_eq_assoc M d.ev d.dual).symm, by
      simp only [whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod, Iso.refl_hom]
      exact interchanger_tensorHom_id_assoc_conj M d.ev d.dual⟩
  have h' := CastWord₁.inv_of_hom h
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod, Iso.refl_inv] using h'

/-- F₃ (frame before the `Σ_{M,E'⊗U_a}` pair): the frame of `T₂ᵦ`'s letter equals the frame of `K'₂`'s letter. -/
theorem frameF₃_eq :
    d.coev ≫ (𝟙 A ⊗ₘ runitInv d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.coev)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) =
      lunitInv (unitObj B) ≫ (d.coev ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
        (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ assoc A (d.dual ⊗ A) d.dual := by
  have e1 : 𝟙 A ⊗ₘ runitInv d.dual = runitInv (A ⊗ d.dual) ≫ assoc A d.dual (unitObj B) := (isCast_runitInvTensor A d.dual).choose
  have e2 : assoc A d.dual (unitObj B) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.coev)) = ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual) :=
    (tensorHom_assoc_comp_assoc (𝟙 A) (𝟙 d.dual) d.coev).symm
  have e3 : d.coev ≫ runitInv (A ⊗ d.dual) = runitInv (unitObj B) ≫ (d.coev ⊗ₘ 𝟙 (unitObj B)) :=
    (xqs_isCast_runitInvNaturality d.coev).choose
  have eLR : lunitInv (unitObj B) = runitInv (unitObj B) := (pswB_isCast_lunitInvIsoRunitInv (B := B)).choose
  obtain ⟨p1, hp1⟩ := MonoidalBicategory.IsCastHom.tensorHom (IsCastHom.id A)
    (⟨_, assocInv_eqToHom d.dual A d.dual⟩ : IsCastHom (assocInv d.dual A d.dual))
  obtain ⟨p2, hp2⟩ := MonoidalBicategory.IsCastHom.tensorHom (⟨_, assoc_eqToHom A d.dual A⟩ : IsCastHom (assoc A d.dual A))
    (IsCastHom.id d.dual)
  rw [e1, Category.assoc, reassoc_of% e2, id_tensorHom_id, reassoc_of% e3, eLR, tensorHom_eq_comp d.coev d.coev, id_tensorHom_id,
    Category.id_comp, hp1, hp2]
  simp only [Category.assoc, assoc_eqToHom, assocInv_eqToHom, eqToHom_trans]

/-- The tail after the `Σ_{M,E'⊗U_a}` pair: `(U_A ⊗ L_a) ⊙ b ⊙ E' = a• ⊙ (R_A ⊗ U_a) ⊙ b ⊙ E'`. -/
theorem tailF₃_eq :
    (𝟙 A ⊗ₘ lunit d.dual) ≫ braid A d.dual ≫ d.ev =
      assocInv A (unitObj B) d.dual ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev := by
  have hM : runit A ⊗ₘ 𝟙 d.dual = assoc A (unitObj B) d.dual ≫ (𝟙 A ⊗ₘ lunit d.dual) :=
    middleTwoUnitorSrc_eq_middleTwoUnitorTgt A d.dual
  rw [hM]
  simp only [Category.assoc, assocInv_eqToHom, assoc_eqToHom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- `K'₂`'s inner letter in its tail: `(Σ_{M,E'}⁻¹ ⊗ U_a) ▷ ((R_A ⊗ U_a) ⊙ b ⊙ E')` is `a ◁ (Σ_{M,E'⊗U_a}⁻¹ ▷ (a• ⊙ (R_A ⊗ U_a) ⊙ b ⊙ E'))`. -/
theorem K'₂_inner_castWord₁ :
    CastWord₁ ((tensorFun B).map₂ ((interchanger M d.ev).inv ×ₘ 𝟙 (𝟙 d.dual)) ▷ ((runit A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev))
      (assoc A (d.dual ⊗ A) d.dual ◁ ((interchanger M (d.ev ⊗ₘ 𝟙 d.dual)).inv ▷
        (assocInv A (unitObj B) d.dual ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev))) := by
  have hR₀ : (runit A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev =
      assoc A (unitObj B) d.dual ≫ assocInv A (unitObj B) d.dual ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev := by
    rw [assoc_eqToHom, assocInv_eqToHom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hid : assoc A (d.dual ⊗ A) d.dual ≫ assocInv A (d.dual ⊗ A) d.dual = 𝟙 ((A ⊗ (d.dual ⊗ A)) ⊗ d.dual) := by
    rw [assoc_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_refl]
  refine (CastWord₁.whiskerRight_congr _ hR₀).trans ((CastWord₁.whiskerRight_comp _ _ _).trans
    ((((cw_id_whiskerLeft hid _).whiskerRight _).whiskerRight _).trans
    ((((CastWord₁.comp_whiskerLeft _ _ _).whiskerRight _).whiskerRight _).trans
    (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerRight _).trans
    ((((K'₂_letter_castWord₁ d M).whiskerLeft _).whiskerRight _).trans
    (CastWord₁.whiskerLeft_whiskerRight _ _ _))))))

/-- `K'₂` with its letter conjugated to `Σ_{M,E'⊗U_a}⁻¹` (K'₂'). -/
theorem K'₂_castWord₁ :
    CastWord₁ (lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (assocInv (A ⊗ d.dual) A d.dual ◁
        ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).map₂ ((interchanger M d.ev).inv ×ₘ 𝟙 (𝟙 d.dual)) ▷
          ((runit A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)))))))
      (lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (assocInv (A ⊗ d.dual) A d.dual ◁
        ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((interchanger M (d.ev ⊗ₘ 𝟙 d.dual)).inv ▷
          (assocInv A (unitObj B) d.dual ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)))))))) :=
  (((((K'₂_inner_castWord₁ d M).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **The third true cancellation: `T₂ᵦ` against `K'₂`.** `Σ_{M,E'⊗U_a}` of the split (t5), a cast, then `Σ_{M,E'⊗U_a}⁻¹` of `κ°(U,M)` is a cast. -/
theorem T₂ᵦK'₂_cancel (h : d.coev ≫ ((𝟙 A ⊗ₘ runitInv d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.coev)) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫
        ((𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ≫ (M ⊗ₘ 𝟙 (unitObj B ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ lunit d.dual)) ≫ braid A d.dual ≫ d.ev =
      lunitInv (unitObj B) ≫ (d.coev ⊗ₘ d.coev) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
        (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ assoc A (d.dual ⊗ A) d.dual ≫ ((𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ≫ (M ⊗ₘ 𝟙 (unitObj B ⊗ d.dual))) ≫
        assocInv A (unitObj B) d.dual ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) :
    d.coev ◁ (((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.coev)) ◁ ((𝟙 A ⊗ₘ assocInv d.dual A d.dual) ◁
        ((interchanger M (d.ev ⊗ₘ 𝟙 d.dual)).hom ▷ (𝟙 A ⊗ₘ lunit d.dual))))) ▷ (braid A d.dual ≫ d.ev)) ≫
      eqToHom h ≫
      lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (assocInv (A ⊗ d.dual) A d.dual ◁
        ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ◁ (assoc A (d.dual ⊗ A) d.dual ◁ ((interchanger M (d.ev ⊗ₘ 𝟙 d.dual)).inv ▷
          (assocInv A (unitObj B) d.dual ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev))))))) =
    eqToHom (by simp only [Category.assoc]; rw [reassoc_of% (frameF₃_eq d), tailF₃_eq]) := by
  simp only [whiskerLeft_whiskerRight_assoc_eq, whiskerRight_whiskerRight_eq, whiskerLeft_whiskerLeft_eq, whiskerLeft_comp,
    comp_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', MonoidalBicategory.DualPair.eqToHom_whiskerRight',
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [whiskerLeft_eq_of_eq (frameF₃_eq d), whiskerRight_eq_of_eq _ (tailF₃_eq d)]
  simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, eqToHom_trans]

/-- **(M1), K-side.** `K₃''`'s inner letter `Σ_{C',M⊗U_a} ▷ REST₀` slid through the necklace braid: by (D-i) it is `Σ_{C',M} ⊗ U_a`, by (F) it
crosses `b_{(A⊗a)⊗A, a}` to `U_a ⊗ Σ_{C',M}`, and by (D-ii) that is `Σ_{U_a⊗C', M}` behind `b_{I⊗A,a}`. -/
theorem K₃''_inner_castWord₁ :
    CastWord₁ ((interchanger d.coev (M ⊗ₘ 𝟙 d.dual)).hom ▷
        (assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫ assocInv d.dual (A ⊗ d.dual) A ≫
          (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
          ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B)))
      (assocInv (unitObj B) A d.dual ◁ (braid (unitObj B ⊗ A) d.dual ◁ (assocInv d.dual (unitObj B) A ◁
        ((interchanger (𝟙 d.dual ⊗ₘ d.coev) M).hom ▷
          ((assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
            ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B)))))) := by
  have hT1 : assoc (A ⊗ d.dual) A d.dual ≫ (assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫
        assocInv d.dual (A ⊗ d.dual) A ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
        ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B)) =
      braid ((A ⊗ d.dual) ⊗ A) d.dual ≫ assocInv d.dual (A ⊗ d.dual) A ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫
        assoc (d.dual ⊗ A) d.dual A ≫ ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B) := by
    rw [← Category.assoc, assoc_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hb : braid (unitObj B ⊗ A) d.dual =
      braid (unitObj B ⊗ A) d.dual ≫ assocInv d.dual (unitObj B) A ≫ assoc d.dual (unitObj B) A := by
    rw [assocInv_eqToHom, assoc_eqToHom, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have c1 : CastWord₁ (interchanger d.coev (M ⊗ₘ 𝟙 d.dual)).hom
      ((assocInv (unitObj B) A d.dual ◁ (tensorFun B).map₂ ((interchanger d.coev M).hom ×ₘ 𝟙 (𝟙 d.dual))) ▷
        assoc (A ⊗ d.dual) A d.dual) :=
    cw_symm ⟨interchanger_tensorHom_id_src_eq_assoc d.coev M d.dual, (interchanger_tensorHom_id_tgt_eq_assoc d.coev M d.dual).symm,
      interchanger_tensorHom_id_assoc_conj d.coev M d.dual⟩
  have c2 : CastWord₁ ((tensorFun B).map₂ ((interchanger d.coev M).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷ braid ((A ⊗ d.dual) ⊗ A) d.dual)
      (braid (unitObj B ⊗ A) d.dual ◁ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (interchanger d.coev M).hom)) :=
    ⟨_, _, tensor_map₂_id_whiskerRight_braid _⟩
  have c3 : CastWord₁ ((assoc d.dual (unitObj B) A ◁ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (interchanger d.coev M).hom)) ▷
        assocInv d.dual (A ⊗ d.dual) A) (interchanger (𝟙 d.dual ⊗ₘ d.coev) M).hom :=
    ⟨_, _, id_tensorHom_interchanger_assoc_conj d.dual d.coev M⟩
  have s1 := c1.whiskerRight (assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫ assocInv d.dual (A ⊗ d.dual) A ≫
    (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
    ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B))
  have s2 := s1.trans (CastWord₁.whiskerRight_comp' _ _ _)
  have s3 := s2.trans (CastWord₁.whiskerRight_congr _ hT1)
  have s4 := s3.trans (CastWord₁.whiskerRight_comp _ _ _)
  have s5 := s4.trans ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerRight _)
  have s6 := s5.trans ((c2.whiskerLeft _).whiskerRight _)
  have s7 := s6.trans (CastWord₁.whiskerLeft_whiskerRight _ _ _)
  have s8 := s7.trans ((CastWord₁.whiskerRight_comp _ _ _).whiskerLeft _)
  have s9 := s8.trans ((((CastWord₁.whiskerLeft_congr hb _).whiskerRight _).whiskerRight _).whiskerLeft _)
  have s10 := s9.trans ((((CastWord₁.comp_whiskerLeft _ _ _).whiskerRight _).whiskerRight _).whiskerLeft _)
  have s11 := s10.trans (((((CastWord₁.comp_whiskerLeft _ _ _).whiskerLeft _).whiskerRight _).whiskerRight _).whiskerLeft _)
  have s12 := s11.trans (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerRight _).whiskerLeft _)
  have s13 := s12.trans ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerRight _).whiskerLeft _)
  have s14 := s13.trans ((((c3.whiskerLeft _).whiskerLeft _).whiskerRight _).whiskerLeft _)
  have s15 := s14.trans ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _)
  have s16 := s15.trans (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _)
  exact s16

/-- **(M1), T-side.** `T₂ₐ`'s inner letter `Σ_{M,U_a⊗C'}` slid through the braid `b_{A,a}` of the V-frame (F'): it becomes
`Σ_{U_a⊗C',M}⁻¹` behind `b_{A,a⊗I}`. -/
theorem T₂ₐ_inner_castWord₁ :
    CastWord₁ (((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((interchanger M (𝟙 d.dual ⊗ₘ d.coev)).hom ▷
        (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ▷ (braid A d.dual ≫ d.ev))
      ((𝟙 A ⊗ₘ runitInv d.dual) ◁ (braid A (d.dual ⊗ unitObj B) ◁ ((interchanger (𝟙 d.dual ⊗ₘ d.coev) M).inv ▷
        (((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 A) ≫ d.ev)))) := by
  have hb' : (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ braid A d.dual ≫ d.ev =
      braid A (d.dual ⊗ (A ⊗ d.dual)) ≫ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 A) ≫ d.ev := by
    rw [← Category.assoc, braid_natural_id_fst, Category.assoc]
  have c4 : CastWord₁ ((interchanger M (𝟙 d.dual ⊗ₘ d.coev)).hom ▷ braid A (d.dual ⊗ (A ⊗ d.dual)))
      (braid A (d.dual ⊗ unitObj B) ◁ (interchanger (𝟙 d.dual ⊗ₘ d.coev) M).inv) :=
    ⟨_, _, interchanger_whiskerRight_braid M (𝟙 d.dual ⊗ₘ d.coev)⟩
  have t1 := CastWord₁.whiskerLeft_whiskerRight (𝟙 A ⊗ₘ runitInv d.dual) ((interchanger M (𝟙 d.dual ⊗ₘ d.coev)).hom ▷
    (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) (braid A d.dual ≫ d.ev)
  have t2 := t1.trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)
  have t3 := t2.trans ((CastWord₁.whiskerRight_congr _ hb').whiskerLeft _)
  have t4 := t3.trans ((CastWord₁.whiskerRight_comp _ _ _).whiskerLeft _)
  have t5 := t4.trans ((c4.whiskerRight _).whiskerLeft _)
  have t6 := t5.trans ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _)
  exact t6

/-- F₄ (frame before the `Σ_{U_a⊗C',M}` pair): the frame of the slid `K₃''` equals the frame of the slid `T₂ₐ`. -/
theorem frameF₄_eq :
    lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev) ≫ assocInv (unitObj B) A d.dual ≫ braid (unitObj B ⊗ A) d.dual ≫
        assocInv d.dual (unitObj B) A =
      d.coev ≫ (𝟙 A ⊗ₘ runitInv d.dual) ≫ braid A (d.dual ⊗ unitObj B) := by
  have hN : d.coev ≫ lunitInv (A ⊗ d.dual) = lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev) :=
    (xqs_isCast_lunitInvNaturality d.coev).choose
  have hL : lunitInv A ⊗ₘ 𝟙 d.dual = lunitInv (A ⊗ d.dual) ≫ assocInv (unitObj B) A d.dual := (xqs_isCast_lunitInvTensor A d.dual).choose
  have hB₁ : (lunitInv A ⊗ₘ 𝟙 d.dual) ≫ braid (unitObj B ⊗ A) d.dual = braid A d.dual ≫ (𝟙 d.dual ⊗ₘ lunitInv A) :=
    braid_natural_id_snd (lunitInv A)
  have hB₂ : (𝟙 A ⊗ₘ runitInv d.dual) ≫ braid A (d.dual ⊗ unitObj B) = braid A d.dual ≫ (runitInv d.dual ⊗ₘ 𝟙 A) :=
    braid_natural_id_fst (runitInv d.dual)
  obtain ⟨p1, hp1⟩ := MonoidalBicategory.IsCastHom.tensorHom (IsCastHom.id d.dual) (IsCastHom.lunitInv A)
  obtain ⟨p2, hp2⟩ := MonoidalBicategory.IsCastHom.tensorHom (IsCastHom.runitInv d.dual) (IsCastHom.id A)
  rw [← reassoc_of% hN, ← reassoc_of% hL, reassoc_of% hB₁, hB₂, hp1, hp2, assocInv_eqToHom, eqToHom_trans]

/-- The tail after the `Σ_{U_a⊗C',M}` pair: the necklace's two evaluations equal the V-frame's `(a• ⊙ (E'⊗U_a) ⊙ L_a) ⊗ U_A ⊙ E'`. -/
theorem tailF₄_eq :
    (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫ ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫
        runit (unitObj B) =
      ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 A) ≫ d.ev := by
  have hA : ((d.ev ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ≫ assoc (unitObj B) d.dual A = assoc (d.dual ⊗ A) d.dual A ≫ (d.ev ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) :=
    tensorHom_assoc_comp_assoc d.ev (𝟙 d.dual) (𝟙 A)
  have hLn : (𝟙 (unitObj B) ⊗ₘ d.ev) ≫ lunit (unitObj B) = lunit (d.dual ⊗ A) ≫ d.ev := id_tensorHom_comp_lunit d.ev
  have e20 : lunit (unitObj B) = runit (unitObj B) := (isCast_unitorsAgreeIso (B := B)).choose
  obtain ⟨p1, hp1⟩ := MonoidalBicategory.IsCastHom.tensorHom (IsCastHom.lunit d.dual) (IsCastHom.id A)
  have hT : lunit d.dual ⊗ₘ 𝟙 A = assoc (unitObj B) d.dual A ≫ lunit (d.dual ⊗ A) := by
    rw [hp1, assoc_eqToHom, lunit_eqToHom, eqToHom_trans]
  rw [comp_tensorHom_id, comp_tensorHom_id]
  simp only [Category.assoc]
  rw [hT]
  simp only [Category.assoc]
  rw [reassoc_of% hA, id_tensorHom_id, ← hLn, e20]

/-- **The fourth true cancellation: `K₃''` against `T₂ₐ`.** `Σ_{C',M⊗U_a}` of `κ°(M,U)⁻¹` slid through the necklace braid and
`Σ_{M,U_a⊗C'}` of the split (t5) slid through the V-braid are `Σ_{U_a⊗C',M}` and its inverse in one frame. -/
theorem K₃''T₂ₐ_cancel (h : lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev) ≫ assocInv (unitObj B) A d.dual ≫ braid (unitObj B ⊗ A) d.dual ≫
        assocInv d.dual (unitObj B) A ≫ ((𝟙 (d.dual ⊗ unitObj B) ⊗ₘ M) ≫ ((𝟙 d.dual ⊗ₘ d.coev) ⊗ₘ 𝟙 A)) ≫
        (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫ ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫
        runit (unitObj B) =
      d.coev ≫ (𝟙 A ⊗ₘ runitInv d.dual) ≫ braid A (d.dual ⊗ unitObj B) ≫ ((𝟙 (d.dual ⊗ unitObj B) ⊗ₘ M) ≫ ((𝟙 d.dual ⊗ₘ d.coev) ⊗ₘ 𝟙 A)) ≫
        ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 A) ≫ d.ev) :
    lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ d.coev) ◁ (assocInv (unitObj B) A d.dual ◁ (braid (unitObj B ⊗ A) d.dual ◁
        (assocInv d.dual (unitObj B) A ◁ ((interchanger (𝟙 d.dual ⊗ₘ d.coev) M).hom ▷
          ((assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
            ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B))))))) ≫
      eqToHom h ≫
      d.coev ◁ ((𝟙 A ⊗ₘ runitInv d.dual) ◁ (braid A (d.dual ⊗ unitObj B) ◁ ((interchanger (𝟙 d.dual ⊗ₘ d.coev) M).inv ▷
        (((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 A) ≫ d.ev)))) =
    eqToHom (by rw [reassoc_of% (frameF₄_eq d), tailF₄_eq]) := by
  simp only [whiskerLeft_whiskerLeft_eq, whiskerLeft_comp,
    MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [whiskerLeft_eq_of_eq (frameF₄_eq d), whiskerRight_eq_of_eq _ (tailF₄_eq d)]
  simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, Category.id_comp, eqToHom_trans]

end StepFour

section StepSix
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .lower A) (M : A ⟶ A)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **Step 6: the LHS evaluation letter is `K'₃`.** `b_{a⊗A,a⊗A} ◁ Σ_{E',E'}` is `Σ_{E',E'}⁻¹ ▷ b_{I,I}` (F'), `b_{I,I} = U`, `L_I = R_I`,
and the cyclic shift is the necklace's five cells. -/
theorem L_E_castWord₁ :
    CastWord₁ (lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (cyclicShift A d.dual A d.dual ◁
        ((braid (d.dual ⊗ A) (d.dual ⊗ A) ◁ (interchanger d.ev d.ev).hom) ▷ lunit (unitObj B))))))
      (lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (assocInv (A ⊗ d.dual) A d.dual ◁
        (braid ((A ⊗ d.dual) ⊗ A) d.dual ◁ (assocInv d.dual (A ⊗ d.dual) A ◁ ((assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ◁
          (assoc (d.dual ⊗ A) d.dual A ◁ ((interchanger d.ev d.ev).inv ▷ runit (unitObj B)))))))))) := by
  have hbu : braid (unitObj B) (unitObj B) ≫ lunit (unitObj B) = runit (unitObj B) := by
    rw [braid_unit_unit, Category.id_comp, (isCast_unitorsAgreeIso (B := B)).choose]
  have hcs : cyclicShift A d.dual A d.dual = assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫
      assocInv d.dual (A ⊗ d.dual) A ≫ (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A := rfl
  have c5 : CastWord₁ (braid (d.dual ⊗ A) (d.dual ⊗ A) ◁ (interchanger d.ev d.ev).hom)
      ((interchanger d.ev d.ev).inv ▷ braid (unitObj B) (unitObj B)) :=
    ⟨_, _, braid_whiskerLeft_interchanger d.ev d.ev⟩
  have y := ((c5.whiskerRight (lunit (unitObj B))).trans (CastWord₁.whiskerRight_comp' _ _ _)).trans
    (CastWord₁.whiskerRight_congr _ hbu)
  have v1 := CastWord₁.whiskerLeft_congr hcs ((braid (d.dual ⊗ A) (d.dual ⊗ A) ◁ (interchanger d.ev d.ev).hom) ▷ lunit (unitObj B))
  have v2 := v1.trans (CastWord₁.comp_whiskerLeft _ _ _)
  have v3 := v2.trans ((CastWord₁.comp_whiskerLeft _ _ _).whiskerLeft _)
  have v4 := v3.trans (((CastWord₁.comp_whiskerLeft _ _ _).whiskerLeft _).whiskerLeft _)
  have v5 := v4.trans ((((CastWord₁.comp_whiskerLeft _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _)
  have v6 := v5.trans (((((y.whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _)
  exact ((v6.whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- `K₃''` slid (outer frame `L•_I ◁ (U_I ⊗ C') ◁ -`). -/
theorem K₃''_castWord₁ :
    CastWord₁ (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ d.coev) ◁ ((interchanger d.coev (M ⊗ₘ 𝟙 d.dual)).hom ▷
        (assocInv (A ⊗ d.dual) A d.dual ≫ braid ((A ⊗ d.dual) ⊗ A) d.dual ≫ assocInv d.dual (A ⊗ d.dual) A ≫
          (assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
          ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B)))))
      (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ d.coev) ◁ (assocInv (unitObj B) A d.dual ◁ (braid (unitObj B ⊗ A) d.dual ◁
        (assocInv d.dual (unitObj B) A ◁ ((interchanger (𝟙 d.dual ⊗ₘ d.coev) M).hom ▷
          ((assocInv d.dual A d.dual ⊗ₘ 𝟙 A) ≫ assoc (d.dual ⊗ A) d.dual A ≫
            ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B)))))))) :=
  ((K₃''_inner_castWord₁ d M).whiskerLeft _).whiskerLeft _

/-- `T₂ₐ` slid (outer frame `C' ◁ -`). -/
theorem T₂ₐ_castWord₁ :
    CastWord₁ (d.coev ◁ (((𝟙 A ⊗ₘ runitInv d.dual) ◁ ((interchanger M (𝟙 d.dual ⊗ₘ d.coev)).hom ▷
        (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ▷ (braid A d.dual ≫ d.ev)))
      (d.coev ◁ ((𝟙 A ⊗ₘ runitInv d.dual) ◁ (braid A (d.dual ⊗ unitObj B) ◁ ((interchanger (𝟙 d.dual ⊗ₘ d.coev) M).inv ▷
        (((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 A) ≫ d.ev))))) :=
  (T₂ₐ_inner_castWord₁ d M).whiskerLeft _

end StepSix

section Involutive
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .lower A) (M : A ⟶ A)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The LHS Σ-word with the box on the other factor**: `σ_{A,A}(U, M)` is `Σ_{C',C'}` then `Σ_{E',E'}` in the frames of
`sigmaLower d d (𝟙 A) M` (`s2` is the cast `isCast_s2_fst_id`). -/
theorem sigmaLower_swap_hom_castWord :
    CastWord₂ (sigmaLower d d (𝟙 A) M).hom
      ((lunitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ lunit (unitObj B)))
      (lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (cyclicShift A d.dual A d.dual ◁
        ((braid (d.dual ⊗ A) (d.dual ⊗ A) ◁ (interchanger d.ev d.ev).hom) ▷ lunit (unitObj B)))))) := by
  refine ⟨?p, ?q, ?r, ?main⟩
  case main =>
    conv_lhs =>
      unfold sigmaLower s1 s4
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.hom, eqToIso.inv,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        braidNat_eq_interchanger,
        IsCast.eq_eqToHom (isCast_cyclicShiftBraid _ _ _ _), IsCast.eq_eqToHom (isCast_s2_fst_id d d M),
        IsCast.eq_eqToHom isCast_braidUnitLunitInvIso, IsCast.eq_eqToHom isCast_braidUnitLunitIso,
        IsCast.eq_eqToHom (IsCastIso.inv isCast_braidUnitLunitInvIso), IsCast.eq_eqToHom (IsCastIso.inv isCast_braidUnitLunitIso),
        whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
        MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `b_{Aa,Aa} ≫ box_{U,M} ≫ P ≫ (E' ⊗ E') ≫ L_I = box_{M,U} ≫ P ≫ ((U ⊗ E') ≫ (E' ⊗ U)) ≫ L_I` (`s2` of `σ(M,U)`, `Θ`, the QS.2 equation of `b_{(E',E')}`). -/
theorem frame_E1 :
    braid (A ⊗ d.dual) (A ⊗ d.dual) ≫ ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫
        (d.ev ⊗ₘ d.ev) ≫ lunit (unitObj B) =
      ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫
        ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ≫ lunit (unitObj B) := by
  have s2eq := (isCast_s2_snd_id d d M).choose
  have th := (isCast_cyclicShiftBraid A d.dual A d.dual).choose
  have hcaps := braid_comp_interchanger_target d.ev d.ev
  rw [braid_unit_unit, Category.comp_id] at hcaps
  set P := cyclicShift A d.dual A d.dual with hP
  rw [tensorHom_eq_comp d.ev d.ev, reassoc_of% s2eq, reassoc_of% th]
  simp only [Category.assoc]
  rw [reassoc_of% hcaps]

/-- `(E' ⊗ E') = (E' ⊗ U) ≫ (U ⊗ E')` in the tail (GM1). -/
theorem frame_E3 :
    ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ lunit (unitObj B) =
      ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫
        ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ lunit (unitObj B) := by
  rw [tensorHom_eq_comp d.ev d.ev]

/-- The frame of the exchanged `Σ_{E',E'}⁻¹` letter equals the frame of the `Σ_{E',E'}` letter of `σ(U, M)` (QS.2 at `b_{(C',C')}`, `s2` of `σ(U,M)`, `Θ`). -/
theorem frame_E4 :
    ((lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)))) ≫ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))) ≫
        cyclicShift A d.dual A d.dual =
      (((lunitInv (unitObj B) ≫ (d.coev ⊗ₘ d.coev)) ≫ ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ cyclicShift A d.dual A d.dual) ≫
        braid (d.dual ⊗ A) (d.dual ⊗ A) := by
  have s2eq := (isCast_s2_fst_id d d M).choose
  have th := (isCast_cyclicShiftBraid A d.dual A d.dual).choose
  have hcups := interchanger_source_comp_braid d.coev d.coev
  rw [braid_unit_unit, Category.id_comp] at hcups
  set P := cyclicShift A d.dual A d.dual with hP
  rw [tensorHom_eq_comp d.coev d.coev]
  simp only [Category.assoc]
  rw [← reassoc_of% hcups, reassoc_of% s2eq, th]

/-- **Involutivity of the lower swap**: `σ_{A,A}(M, U) ≫ σ_{A,A}(U, M)` is a cast (transcribed from the mirror hand's
`sigmaMirror_hom_comp_swap_hom_isCast`). -/
theorem sigmaLower_hom_comp_swap_hom_isCast :
    IsCast ((sigmaLower d d M (𝟙 A)).hom ≫ (sigmaLower d d (𝟙 A) M).hom) := by
  have ha : CastWord₁
      ((lunitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ lunit (unitObj B)))
      (lunitInv (unitObj B) ◁ ((interchanger d.coev d.coev).inv ▷
        (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫
          ((𝟙 (d.dual ⊗ A) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ≫ lunit (unitObj B)))) :=
    ((((CastWord₁.of_eq (braid_whiskerLeft_interchanger d.coev d.coev)).whiskerLeft (lunitInv (unitObj B))).whiskerRight _).trans
      (CastWord₁.whiskerLeft_whiskerRight _ _ _)).trans
      ((CastWord₁.whiskerLeft _ (CastWord₁.whiskerRight_comp' _ _ _)).trans
        (CastWord₁.whiskerLeft _ (CastWord₁.whiskerRight_congr _ (frame_E1 d M))))
  have hb : CastWord₁
      (lunitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (cyclicShift A d.dual A d.dual ◁
        ((braid (d.dual ⊗ A) (d.dual ⊗ A) ◁ (interchanger d.ev d.ev).hom) ▷ lunit (unitObj B))))))
      ((lunitInv (unitObj B) ≫ ((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev))) ◁
        (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (cyclicShift A d.dual A d.dual ◁
          ((interchanger d.ev d.ev).inv ▷ lunit (unitObj B))))) :=
    ((CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _
      (((CastWord₁.of_eq (braid_whiskerLeft_interchanger d.ev d.ev)).trans
        (CastWord₁.whiskerRight_id _ braid_unit_unit)).whiskerRight _))))).trans
      (CastWord₁.comp_whiskerLeft' _ _ _)).trans
      (CastWord₁.whiskerLeft_congr (by rw [tensorHom_eq_comp d.coev d.coev]) _)
  have hc : CastWord₁
      ((lunitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ lunit (unitObj B)))
      ((lunitInv (unitObj B) ◁ (interchanger d.coev d.coev).hom) ▷
        (((M ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ≫ cyclicShift A d.dual A d.dual ≫
          ((d.ev ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ lunit (unitObj B))) :=
    (((CastWord₁.whiskerLeft_id braid_unit_unit _).whiskerLeft _).whiskerRight _).trans
      (CastWord₁.whiskerRight_congr _ (frame_E3 d M))
  have hw := CastWord₄.of_comp ((sigmaLower_hom_castWord d M).congr_left ha |>.congr_right hb)
    ((sigmaLower_swap_hom_castWord d M).congr_left hc)
  have hx := hw.exchange_mid
  have hy := hx.congr₂ (CastWord₁.whiskerLeft_whiskerRight _ _ _)
  have hz := (hy.congr₃ (((CastWord₁.comp_whiskerLeft' _ _ _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).trans
      (CastWord₁.whiskerLeft_congr (frame_E4 d M) _))).congr₄
    (((((CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _
      (CastWord₁.whiskerLeft_whiskerRight _ _ _))))).trans (CastWord₁.comp_whiskerLeft' _ _ _)).trans
        (CastWord₁.comp_whiskerLeft' _ _ _)).trans (CastWord₁.comp_whiskerLeft' _ _ _)).trans
          (CastWord₁.comp_whiskerLeft' _ _ _))
  exact CastWord₄.isCast_of_inv_inv (e₁ := whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (interchanger d.coev d.coev).symm _))
    (e₂ := whiskerLeftIso _ (whiskerRightIso (interchanger d.ev d.ev).symm (lunit (unitObj B)))) hz

/-- **The lower swap is involutive**: `sigmaLower d d (𝟙 A) M = (sigmaLower d d M (𝟙 A)).symm`. -/
theorem sigmaLower_swap_eq_symm : sigmaLower d d (𝟙 A) M = (sigmaLower d d M (𝟙 A)).symm := by
  ext
  rw [Iso.symm_hom, ← cancel_epi (sigmaLower d d M (𝟙 A)).hom, Iso.hom_inv_id,
    (sigmaLower_hom_comp_swap_hom_isCast d M).eq_of rfl, eqToHom_refl]

end Involutive

end ShadowDatum

end Cattrace
