import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK5bS2bR_UnitPsi
import Cattrace.Bicategory.Monoidal.QuasistrictCasts
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.GraySwallowtailForm
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide
import Cattrace.Paper.CoherentDualPairZigzagEv
import Cattrace.Paper.CoherentDualPairZigzagCoev
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts
import Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts

/-! # `PairSwapWordEquationCastsB`: the generic cast letters shared by the two pair-swap word equations (G2)

Under the quasistrict ruling (`SETUP.md`, `coord/changes/quasistrict.md`; G1's kit `Cattrace.Bicategory.Monoidal.Quasistrict`) the
structure cells of the pair-swap words `sigmaLower`/`sigmaMirror` and `necklaceTransport`/`necklaceTransportMirror`
(`Cattrace.Paper.PairSwapStrandTransportDefs`, `…MirrorDefs`) are casts (`IsCastIso`), apart from the interchangers `Σ` at the
generating events, and the word equations reduce to an equation among interchangers. This module holds the letters both the lower and the
mirror word use, so that each is proved once:

* **(i)** `blockInterchange f g = (interchanger f g).symm` — since v3 taken from G1's `QuasistrictInterchangerLaws` section (G)
  (`blockInterchange_eq_interchanger_symm`, `blockInterchange_hom_eq_interchanger_inv`); kept here: `pswB_unitBlockMerge_eq` (the `inv` form
  `blockInterchange_inv_eq_interchanger_hom` is `NecklaceSigma.HEqTransport`'s since v5) (`isCast_blockUnitMerge` is `NecklaceSigma.Tensorator`'s, G4), and the `DualPair` identifications
  `pswB_evInterchangeFst_eq`, `pswB_evInterchangeSnd_symm_eq`, `pswB_coevInterchangeFst_eq`, `pswB_coevInterchangeSnd_symm_eq`.
* **(iii)** `υ_I = unitorsAgreeIso` is a cast — since v3 taken from G4's `SlotUnitForms.XiCoreK5bS2bR_UnitPsi` (`isCast_unitorsAgreeIso`,
  `isCast_unitorsAgreeStep₁/₂/₃`), and the generic right cancellation along a cast unit from G1's `QuasistrictCasts`
  (`isCast_rightCancelIso`); v2's `pswB_` copies of these seven are deleted (one source of truth).
* **(iv)** the two-argument naturality cell `braidNat f g` of the braiding is a cast when one argument is a cast 1-cell (`IsCastHom`:
  `𝟙`, `𝟙 ⊗ₘ 𝟙`, the unitors), and the merges `unitBlockMerge` / the cubical tensorators at a cast 1-cell are casts.
* **(v)** the zigzag exchanges `ζ_E^{A'} ≪≫ (ζ_E^A)⁻¹` and `ζ_C^A ≪≫ (ζ_C^{A'})⁻¹` of `CoherentDualPairZigzagEv/Coev` (the letters `t3`, `t6`
  of `strandTransport` and `t3°`, `t6°` of `strandTransportMirror`) are the interchanger `Σ_{e,e}`, resp. `Σ_{c,c}⁻¹`, whiskered by the frame
  1-cells of the zigzag words, conjugated by two casts (`zetaEvL_trans_zetaEvR_symm_eq`, `zetaCoevR_trans_zetaCoevL_symm_eq`), and the
  same for the other order (`zetaEvR_trans_zetaEvL_symm_eq`, `zetaCoevL_trans_zetaCoevR_symm_eq`); their `hom` forms.
* **(vi)** `θ_I = braidUnitThetaIso` is a cast (`pswB_isCast_braidUnitThetaIso`); since v5 the unit crossings themselves are the two three-block
  helpers' rows: `β_I = braidUnitBetaIso` and `braidUnitLunit(Inv)Iso` (`s1`, `s4`) in the landed lower helper
  `Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts` (`isCast_braidUnitBetaIso`, `isCast_braidUnitLunitInvIso`, `isCast_braidUnitLunitIso`),
  `braidUnitRunit(Inv)Iso` (`s1°`, `s4°`) in the mirror helper `Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts`
  (`isCast_braidUnitRunitInvIso`, `isCast_braidUnitRunitIso`); both imported here;
* the shared vocabulary of the two assemblies (v2): `CastWord₁`, `CastWord₂`, `CastWord₃` (a 2-cell is a word of one, two, three letters up to
  casts), `castIso_eq_eqToIso_choose`, and the frame conjugations `whiskerLeft_eq_id_eq`, `whiskerLeft_braidUnit_eq`,
  `whiskerLeft_whiskerRight_assoc_eq`, `lhsLetterC_frame` (the lower hand's text, moved here so that both assemblies use one definition).

Strictness is activated per section by `attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`, never
globally (`Cattrace.Bicategory.Monoidal.Quasistrict` §"Activation"). Imports: G3's `QuasistrictCastsG3` (`xqs_isCast_leftCancelIso`,
`xqs_coh`), the erasenat hand's `SlotUnitForms.XiUnitCastTools` (`IsCastHom`, `isCast_braidUnitUIso`, the cubical `eqToHom` casts). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The tensorator at a cubical pair whose later left component is a cast 1-cell. -/
theorem pswB_isCast_mapComp_cubical_fst_castHom {X X' X'' Y Y' Y'' : B} (g : X ⟶ X') (g' : Y ⟶ Y') {k : X' ⟶ X''}
    (hk : IsCastHom k) (f' : Y' ⟶ Y'') : IsCastIso ((tensorFun B).mapComp (g ×ₘ g') (k ×ₘ f')) := by
  obtain ⟨p, rfl⟩ := hk
  exact isCast_mapComp_cubical_fst_eqToHom g g' p f'

/-- The tensorator at a cubical pair whose earlier right component is a cast 1-cell. -/
theorem pswB_isCast_mapComp_cubical_snd_castHom {X X' X'' Y Y' Y'' : B} (g : X ⟶ X') {k : Y ⟶ Y'} (hk : IsCastHom k)
    (f : X' ⟶ X'') (f' : Y' ⟶ Y'') : IsCastIso ((tensorFun B).mapComp (g ×ₘ k) (f ×ₘ f')) := by
  obtain ⟨q, rfl⟩ := hk
  exact isCast_mapComp_cubical_snd_eqToHom g q f f'

/-- `unitBlockMerge f g` is a cast when `f` is a cast 1-cell (e.g. `𝟙 X ⊗ₘ 𝟙 Y`). -/
theorem pswB_isCast_unitBlockMerge_castHom_fst {X Y Y' : B} {f : X ⟶ X} (hf : IsCastHom f) (g : Y ⟶ Y') :
    IsCastIso (unitBlockMerge f g) :=
  isCast_unitBlockMerge_of _ _ (pswB_isCast_mapComp_cubical_fst_castHom _ _ hf _)

/-- `unitBlockMerge f g` is a cast when `g` is a cast 1-cell. -/
theorem pswB_isCast_unitBlockMerge_castHom_snd {X X' Y : B} (f : X ⟶ X') {g : Y ⟶ Y} (hg : IsCastHom g) :
    IsCastIso (unitBlockMerge f g) :=
  isCast_unitBlockMerge_of _ _ (pswB_isCast_mapComp_cubical_snd_castHom _ hg _ _)

/-- (iv) QS.2 at a cast second argument (e.g. `𝟙 Y ⊗ₘ 𝟙 Y'`), any first argument. -/
theorem pswB_isCast_braidNat_castHom_snd {X X' Y Y' : B} (f : X ⟶ X') {g : Y ⟶ Y'} (hg : IsCastHom g) :
    IsCastIso (braidNat f g) := by
  obtain ⟨q, rfl⟩ := hg
  subst q
  exact isCast_braidNat_id_snd f

/-- (iv) QS.2 at a cast first argument, any second argument. -/
theorem pswB_isCast_braidNat_castHom_fst {X X' Y Y' : B} {f : X ⟶ X'} (hf : IsCastHom f) (g : Y ⟶ Y') :
    IsCastIso (braidNat f g) := by
  obtain ⟨p, rfl⟩ := hf
  subst p
  exact isCast_braidNat_id_fst g

/-- (vi) `θ_I = u_I ; υ_I ; λ⁻¹` is a cast. -/
theorem pswB_isCast_braidUnitThetaIso : IsCastIso (braidUnitThetaIso (B := B)) := by
  unfold braidUnitThetaIso
  exact (isCast_braidUnitUIso _).trans (isCast_unitorsAgreeIso.trans (IsCastIso.leftUnitor _).symm)

end BraidedMonoidalBicategory

section Merges

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

open MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `unitBlockMerge f g = Σ_{f,g}⁻¹ ; blockUnitMerge f g`. -/
theorem pswB_unitBlockMerge_eq {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    unitBlockMerge f g = (interchanger f g).symm ≪≫ blockUnitMerge f g := by
  rw [← blockInterchange_eq_interchanger_symm]
  ext; simp [blockInterchange]

namespace MonoidalBicategory.DualPair

variable {L R : B} (p : DualPair L R)

theorem pswB_evInterchangeSnd_symm_eq : p.evInterchangeSnd.symm = unitBlockMerge p.ev p.ev := by
  ext; simp [evInterchangeSnd, unitBlockMerge]
theorem pswB_evInterchangeFst_eq : p.evInterchangeFst = blockUnitMerge p.ev p.ev := by
  ext; simp [evInterchangeFst, blockUnitMerge]
theorem pswB_coevInterchangeFst_eq : p.coevInterchangeFst = unitBlockMerge p.coev p.coev := by
  ext; simp [coevInterchangeFst, unitBlockMerge]
theorem pswB_coevInterchangeSnd_symm_eq : p.coevInterchangeSnd.symm = blockUnitMerge p.coev p.coev := by
  ext; simp [coevInterchangeSnd, blockUnitMerge]

end MonoidalBicategory.DualPair

end Merges

section MergesCor

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

open MonoidalBicategory

end MergesCor

namespace MonoidalBicategory

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `l•_I ≅ r•_I` (`lunitInvIsoRunitInv` of `CoherentDualPair`) is a cast. -/
theorem pswB_isCast_lunitInvIsoRunitInv : IsCastIso (Swallowtail.lunitInvIsoRunitInv (B := B)) := by
  unfold Swallowtail.lunitInvIsoRunitInv
  apply_rules [IsCastIso.trans, IsCastIso.symm, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.leftUnitor,
    IsCastIso.rightUnitor, IsCastIso.associator, isCast_runitEquiv_unit, isCast_lunitEquiv_counit, isCast_unitorsAgreeIso]

end Monoidal

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Hex

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- (iv) at the tensor of two identities, first argument: `braidNat (𝟙 a ⊗ₘ 𝟙 A) g` is a cast. -/
theorem pswB_isCast_braidNat_tensorId_fst {a A Y Y' : B} (g : Y ⟶ Y') : IsCastIso (braidNat (𝟙 a ⊗ₘ 𝟙 A) g) :=
  pswB_isCast_braidNat_castHom_fst (IsCastHom.tensorHom (IsCastHom.id a) (IsCastHom.id A)) g

/-- (iv) at the tensor of two identities, second argument: `braidNat f (𝟙 a ⊗ₘ 𝟙 A)` is a cast. -/
theorem pswB_isCast_braidNat_tensorId_snd {X X' a A : B} (f : X ⟶ X') : IsCastIso (braidNat f (𝟙 a ⊗ₘ 𝟙 A)) :=
  pswB_isCast_braidNat_castHom_snd f (IsCastHom.tensorHom (IsCastHom.id a) (IsCastHom.id A))

end Hex


end BraidedMonoidalBicategory

namespace MonoidalBicategory

namespace DualPair

open Swallowtail

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {L R : B} (p : DualPair L R)

/-! ### (v) The zigzag exchanges are interchangers, first in any monoidal bicategory -/

/-- `evInterchangeFst ≪≫ evInterchangeSnd = Σ_{e,e}`. -/
theorem pswB_evInterchangeFst_trans_evInterchangeSnd : p.evInterchangeFst ≪≫ p.evInterchangeSnd = interchanger p.ev p.ev := by
  rw [← evInterchange_eq_fst_trans_snd, evInterchange_eq_interchanger]

/-- `coevInterchangeFst ≪≫ coevInterchangeSnd = Σ_{c,c}⁻¹`. -/
theorem pswB_coevInterchangeFst_trans_coevInterchangeSnd :
    p.coevInterchangeFst ≪≫ p.coevInterchangeSnd = (interchanger p.coev p.coev).symm := by
  rw [← coevInterchange_eq_fst_trans_snd, coevInterchange_eq_interchanger_symm]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! #### The cells of the zigzag words other than the interchangers are casts -/

/-- Decompose a `≪≫`/`≪⊗≫`/whiskering chain of isomorphisms into its cells, without unfolding any cell (`with_reducible`). -/
macro "pswB_split" : tactic => `(tactic| repeat' first
  | with_reducible apply IsCastIso.bicategoricalIsoComp | with_reducible apply IsCastIso.trans
  | with_reducible apply IsCastIso.whiskerLeftIso | with_reducible apply IsCastIso.whiskerRightIso | with_reducible apply IsCastIso.symm)

/-- Cast closure for the `≪≫`/`≪⊗≫` chains of the zigzag cells: the kit's cast leaves (`Quasistrict`), `υ_I`, the closure under
`≪≫`, `.symm`, the whiskerings and `⊗` on 2-cells, and G3's `xqs_coh` for the coherence isomorphisms of `≪⊗≫`. -/
macro "pswB_cast" : tactic => `(tactic| repeat' first
  | with_reducible apply IsCastIso.bicategoricalIsoComp | with_reducible apply IsCastIso.trans
  | with_reducible apply IsCastIso.whiskerLeftIso | with_reducible apply IsCastIso.whiskerRightIso | with_reducible apply IsCastIso.symm
  | exact isCast_assocCounit _ _ _ | exact isCast_assocUnit _ _ _ | exact isCast_rightTwoUnitor _ _ | exact isCast_leftTwoUnitor _ _
  | exact isCast_middleTwoUnitor _ _ | exact isCast_pentagonator _ _ _ _ | exact isCast_runitNat _ | exact isCast_lunitNat _
  | exact isCast_assocNat _ _ _ | exact isCast_assocInvNat _ _ _ | exact isCast_lunitEquiv_unit _ | exact isCast_lunitEquiv_counit _
  | exact isCast_runitEquiv_unit _ | exact isCast_runitEquiv_counit _ | exact isCast_mapId _ | exact isCast_tensorLeftComp _ _ _
  | exact isCast_tensorRightComp _ _ _ | exact isCast_tensorIdLeft _ _ _ | exact isCast_tensorIdRight _ _ _
  | exact IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_fst _ _ _)
  | exact IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_snd _ _ _)
  | exact isCast_unitorsAgreeIso
  | exact IsCastIso.refl _ | exact IsCastIso.associator _ _ _ | exact IsCastIso.leftUnitor _ | exact IsCastIso.rightUnitor _
  | apply IsCastIso.tensor_map₂_prod
  | xqs_coh)

/-- `e ≅ l•_{LR} ⊙ (I ⊗ e) ⊙ l_I` is a cast. -/
theorem pswB_isCast_evUnitL : IsCastIso p.evUnitL := by unfold evUnitL; pswB_cast

/-- `e ≅ r•_{LR} ⊙ (e ⊗ I) ⊙ r_I` is a cast. -/
theorem pswB_isCast_evUnitR : IsCastIso p.evUnitR := by unfold evUnitR; pswB_cast

/-- `c ≅ l•_I ⊙ (I ⊗ c) ⊙ l_{RL}` is a cast. -/
theorem pswB_isCast_coevUnitL : IsCastIso p.coevUnitL := by unfold coevUnitL; pswB_cast

/-- `c ≅ r•_I ⊙ (c ⊗ I) ⊙ r_{RL}` is a cast. -/
theorem pswB_isCast_coevUnitR : IsCastIso p.coevUnitR := by unfold coevUnitR; pswB_cast

/-- `(l_X ⊗ Y) ⊙ l•_{X⊗Y} ≅ a_{I,X,Y}` is a cast. -/
theorem pswB_isCast_lunitTensorLunitInv (X Y : B) : IsCastIso (lunitTensorLunitInv X Y) := by
  unfold lunitTensorLunitInv; pswB_cast

/-- `(X ⊗ r_Y) ⊙ r•_{X⊗Y} ≅ a•_{X,Y,I}` is a cast. -/
theorem pswB_isCast_tensorRunitRunitInv (X Y : B) : IsCastIso (tensorRunitRunitInv X Y) := by
  unfold tensorRunitRunitInv; pswB_cast

/-- `(r•_X ⊗ Y) ⊙ a_{X,I,Y} ≅ X ⊗ l•_Y` is a cast. -/
theorem pswB_isCast_runitInvAssoc (X Y : B) : IsCastIso (runitInvAssoc X Y) := by
  unfold runitInvAssoc; pswB_cast

/-- `r_{X⊗Y} ⊙ (X ⊗ r•_Y) ≅ a_{X,Y,I}` is a cast. -/
theorem pswB_isCast_runitAssoc (X Y : B) : IsCastIso (runitAssoc X Y) := by
  unfold runitAssoc; pswB_cast

/-- `l_{X⊗Y} ⊙ (l•_X ⊗ Y) ≅ a•_{I,X,Y}` is a cast. -/
theorem pswB_isCast_lunitAssocInv (X Y : B) : IsCastIso (lunitAssocInv X Y) := by
  unfold lunitAssocInv; pswB_cast

/-- The pentagonator in its `pentagonInvLeft` form is a cast. -/
theorem pswB_isCast_pentagonInvLeft (X Y Z W : B) : IsCastIso (pentagonInvLeft X Y Z W) := by
  unfold pentagonInvLeft; pswB_cast

/-- The pentagonator in its `pentagonInvRight` form is a cast. -/
theorem pswB_isCast_pentagonInvRight (X Y Z W : B) : IsCastIso (pentagonInvRight X Y Z W) := by
  unfold pentagonInvRight; pswB_cast

/-- The naturality of `a` at `(e, U_L, U_R)` with the unit constraint is a cast. -/
theorem pswB_isCast_evAssocStep : IsCastIso p.evAssocStep := by unfold evAssocStep; pswB_cast

/-- The naturality of `a•` at `(U_L, U_R, e)` with the unit constraint is a cast. -/
theorem pswB_isCast_evAssocInvStep : IsCastIso p.evAssocInvStep := by unfold evAssocInvStep; pswB_cast

/-- The naturality of `a` at `(U_R, U_L, c)` with the unit constraint is a cast. -/
theorem pswB_isCast_coevAssocStep : IsCastIso p.coevAssocStep := by unfold coevAssocStep; pswB_cast

/-- The naturality of `a•` at `(c, U_R, U_L)` with the unit constraint is a cast. -/
theorem pswB_isCast_coevAssocInvStep : IsCastIso p.coevAssocInvStep := by unfold coevAssocInvStep; pswB_cast

/-- The first half of `evInterchange`, `(e ⊗ U_{LR}) ⊙ (I ⊗ e) ≅ e ⊗ e`, is a cast: its tensorator is cubical. -/
theorem pswB_isCast_evInterchangeFst : IsCastIso p.evInterchangeFst := by unfold evInterchangeFst; pswB_cast

/-- The second half of `coevInterchange`, `c ⊗ c ≅ (c ⊗ I) ⊙ (U_{RL} ⊗ c)`, is a cast: its tensorator is cubical. -/
theorem pswB_isCast_coevInterchangeSnd : IsCastIso p.coevInterchangeSnd := by unfold coevInterchangeSnd; pswB_cast

/-! #### (v) The `ev` zigzag exchange -/

/-- The first seven cells of `ζ_E^{A'}` (`zetaEvLPre`) are casts: `evInterchangeFst` is cubical. -/
theorem pswB_isCast_zetaEvLPre : IsCastIso p.zetaEvLPre := by
  unfold zetaEvLPre
  pswB_split
  all_goals first
    | exact p.pswB_isCast_evUnitL
    | exact pswB_isCast_lunitTensorLunitInv _ _
    | exact p.pswB_isCast_evAssocStep
    | exact pswB_isCast_pentagonInvRight _ _ _ _
    | exact pswB_isCast_runitInvAssoc _ _
    | exact p.pswB_isCast_evInterchangeFst
    | pswB_cast

/-- The first three cells of `ζ_E^A` (`zetaEvRPre`) are casts. -/
theorem pswB_isCast_zetaEvRPre : IsCastIso p.zetaEvRPre := by
  unfold zetaEvRPre
  pswB_split
  all_goals first
    | exact p.pswB_isCast_evUnitR
    | exact pswB_isCast_tensorRunitRunitInv _ _
    | exact p.pswB_isCast_evAssocInvStep
    | pswB_cast

/-- The cast before `Σ_{e,e}` in `ζ_E^{A'} ≪≫ (ζ_E^A)⁻¹`: `zetaEvLPre` with `evInterchangeFst` undone. -/
theorem pswB_isCast_zetaEvLPre_trans :
    IsCastIso (p.zetaEvLPre ≪≫
      whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
        (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
          (whiskerRightIso p.evInterchangeFst.symm (lunit (unitObj B))))))) :=
  p.pswB_isCast_zetaEvLPre.trans (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso p.pswB_isCast_evInterchangeFst.symm _)))))

/-- The cast after `Σ_{e,e}` in `ζ_E^{A'} ≪≫ (ζ_E^A)⁻¹`: `υ_I` on the unit cell, then `zetaEvRPre` inverted. -/
theorem pswB_isCast_zetaEvRPre_exchange :
    IsCastIso (whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerLeftIso ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B))) unitorsAgreeIso)))) ≪≫
      p.zetaEvRPre.symm) :=
  (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerLeftIso _ isCast_unitorsAgreeIso))))).trans p.pswB_isCast_zetaEvRPre.symm

/-- The frame of the `ev`-zigzag words, source side: `(U_L ⊗ T_R) ⊙ e` is `(L ⊗ l•_R) ⊙ (L ⊗ (c ⊗ R)) ⊙ (L ⊗ a_{R,L,R}) ⊙ a•_{L,R,LR}`
followed by `(e ⊗ U_{LR}) ⊙ (I ⊗ e)` and `l_I` (a 1-cell equation of the strict `B`). -/
theorem pswB_zigzagEv_frame_src :
    p.cuspLTensorRTarget ≫ p.ev =
      (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫
        ((p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev)) ≫ lunit (unitObj B) := by
  obtain ⟨h, -⟩ := p.pswB_isCast_zetaEvLPre_trans
  exact h

/-- The frame of the `ev`-zigzag words, target side: the frame followed by `(U_{LR} ⊗ e) ⊙ (e ⊗ I)` and `l_I` is `(T_L ⊗ U_R) ⊙ e`. -/
theorem pswB_zigzagEv_frame_tgt :
    (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫
        ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B))) ≫ lunit (unitObj B) =
      p.tensorLCuspRTarget ≫ p.ev := by
  obtain ⟨h, -⟩ := p.pswB_isCast_zetaEvRPre_exchange
  exact h

/-- `evInterchangeSnd` is `evInterchangeFst` undone, then `Σ_{e,e}`. -/
theorem pswB_evInterchangeSnd_hom_eq :
    p.evInterchangeSnd.hom = p.evInterchangeFst.inv ≫ (interchanger p.ev p.ev).hom := by
  rw [Iso.eq_inv_comp, ← Iso.trans_hom, pswB_evInterchangeFst_trans_evInterchangeSnd]

/-- **(v)** (`t3°`) The `ev` zigzag exchange in the mirror order, `ζ_E^{A'} ≪≫ (ζ_E^A)⁻¹ : (U_L ⊗ T_R) ⊙ e ≅ (T_L ⊗ U_R) ⊙ e`, is
`Σ_{e,e}` on the strand `(e ⊗ U_{LR}) ⊙ (I ⊗ e) ⇒ (U_{LR} ⊗ e) ⊙ (e ⊗ I)`, whiskered by the frame of the zigzag word (left, one factor at
a time) and by `l_I` (right), between the casts of the frame equations. Proof: `zetaEvL_eq`, `zetaEvR_eq`; `υ_I` slides past the
second half of the interchanger (`unitorsAgree_evInterchangeSnd_exchange`); the first half is cubical, so a cast, and the two halves
compose to `Σ_{e,e}` (`evInterchange_eq_interchanger`); the remaining cells are casts (`pswB_isCast_zetaEvLPre_trans`,
`pswB_isCast_zetaEvRPre_exchange`). -/
theorem pswB_zetaEvL_trans_zetaEvR_symm_eq :
    p.zetaEvL ≪≫ p.zetaEvR.symm =
      eqToIso p.pswB_zigzagEv_frame_src ≪≫
        whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
          (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
            (whiskerRightIso (interchanger p.ev p.ev) (lunit (unitObj B)))))) ≪≫
        eqToIso p.pswB_zigzagEv_frame_tgt := by
  have h₁ := p.pswB_isCast_zetaEvLPre_trans.eq_eqToIso p.pswB_zigzagEv_frame_src
  have h₂ := p.pswB_isCast_zetaEvRPre_exchange.eq_eqToIso p.pswB_zigzagEv_frame_tgt
  rw [← h₁, ← h₂]
  -- `υ_I` slides past the second half of the interchanger (the library's exchange, at the level of isomorphisms)
  have hex : ∀ {Z : L ⊗ R ⟶ unitObj B} (γ : _ ≅ Z),
      whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
        (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
          (whiskerLeftIso (p.ev ⊗ₘ p.ev) unitorsAgreeIso)))) ≪≫
        (whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
        (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
          (whiskerRightIso p.evInterchangeSnd.symm (runit (unitObj B))))))).symm ≪≫ γ =
      whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
        (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
          (whiskerRightIso p.evInterchangeSnd (lunit (unitObj B)))))) ≪≫
        whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
        (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
          (whiskerLeftIso ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B))) unitorsAgreeIso)))) ≪≫ γ := fun γ => by
    rw [← Iso.trans_assoc, ← Iso.trans_assoc]
    congr 1
    exact Iso.ext (by simp only [Iso.trans_hom, Iso.symm_hom]; exact p.unitorsAgree_evInterchangeSnd_exchange)
  -- the second half of the interchanger is the (cast) first half undone, then `Σ_{e,e}`
  have hmid : ∀ {Z : L ⊗ R ⟶ unitObj B} (γ : _ ≅ Z),
      whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
        (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
          (whiskerRightIso p.evInterchangeSnd (lunit (unitObj B)))))) ≪≫ γ =
      whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
        (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
          (whiskerRightIso p.evInterchangeFst.symm (lunit (unitObj B)))))) ≪≫
        whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
        (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
          (whiskerRightIso (interchanger p.ev p.ev) (lunit (unitObj B)))))) ≪≫ γ := fun γ => by
    rw [← Iso.trans_assoc]
    congr 1
    exact Iso.ext (by
      simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, ← Bicategory.whiskerLeft_comp,
        ← Bicategory.comp_whiskerRight, pswB_evInterchangeSnd_hom_eq])
  delta zigzagEvWord
  rw [zetaEvL_eq, zetaEvR_eq, Iso.trans_symm]
  simp only [Iso.trans_assoc]
  rw [hex, hmid]

/-- (v) (`t3°`) in `hom` form. -/
theorem pswB_zetaEvL_trans_zetaEvR_symm_hom :
    (p.zetaEvL ≪≫ p.zetaEvR.symm).hom =
      eqToHom p.pswB_zigzagEv_frame_src ≫
        (𝟙 L ⊗ₘ lunitInv R) ◁ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁ (𝟙 L ⊗ₘ assoc R L R) ◁ assocInv L R (L ⊗ R) ◁
          ((interchanger p.ev p.ev).hom ▷ lunit (unitObj B)) ≫
        eqToHom p.pswB_zigzagEv_frame_tgt := by
  rw [pswB_zetaEvL_trans_zetaEvR_symm_eq]; rfl

/-- **(v)** (`t3`) The `ev` zigzag exchange in the lower order, `ζ_E^A ≪≫ (ζ_E^{A'})⁻¹ : (T_L ⊗ U_R) ⊙ e ≅ (U_L ⊗ T_R) ⊙ e`, is
`Σ_{e,e}⁻¹` whiskered by the frame, between the inverse casts. -/
theorem pswB_zetaEvR_trans_zetaEvL_symm_eq :
    p.zetaEvR ≪≫ p.zetaEvL.symm =
      eqToIso p.pswB_zigzagEv_frame_tgt.symm ≪≫
        whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
          (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
            (whiskerRightIso (interchanger p.ev p.ev).symm (lunit (unitObj B)))))) ≪≫
        eqToIso p.pswB_zigzagEv_frame_src.symm := by
  have h : p.zetaEvR ≪≫ p.zetaEvL.symm = (p.zetaEvL ≪≫ p.zetaEvR.symm).symm := by
    rw [Iso.trans_symm, Iso.symm_symm_eq]
  rw [h, pswB_zetaEvL_trans_zetaEvR_symm_eq]
  ext
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerRightIso_hom, Category.assoc]

/-- (v) (`t3`) in `hom` form. -/
theorem pswB_zetaEvR_trans_zetaEvL_symm_hom :
    (p.zetaEvR ≪≫ p.zetaEvL.symm).hom =
      eqToHom p.pswB_zigzagEv_frame_tgt.symm ≫
        (𝟙 L ⊗ₘ lunitInv R) ◁ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁ (𝟙 L ⊗ₘ assoc R L R) ◁ assocInv L R (L ⊗ R) ◁
          ((interchanger p.ev p.ev).inv ▷ lunit (unitObj B)) ≫
        eqToHom p.pswB_zigzagEv_frame_src.symm := by
  rw [pswB_zetaEvR_trans_zetaEvL_symm_eq]; rfl

/-! #### (v) The `coev` zigzag exchange -/

/-- The first seven cells of `ζ_C^A` (`zetaCoevR`), before `coevInterchangeFst`: a cast (the bracketing of `≪⊗≫` apart). -/
def pswB_zetaCoevRPre :
    p.coev ≫ p.cuspRTensorLTarget ≅
      runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ p.coev) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ L))) ≫
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) :=
  whiskerRightIso p.coevUnitL _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ p.coev)
      (whiskerRightIso (lunitAssocInv R L)
        (((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ≫ (assoc R L R ⊗ₘ 𝟙 L) ≫ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫
          (runit R ⊗ₘ 𝟙 L)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ p.coev)
      (whiskerRightIso p.coevAssocInvStep
        ((assoc R L R ⊗ₘ 𝟙 L) ≫ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit R ⊗ₘ 𝟙 L)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ p.coev)
      (whiskerLeftIso (p.coev ⊗ₘ 𝟙 (R ⊗ L)) (whiskerLeftIso (assocInv (R ⊗ L) R L)
        (whiskerLeftIso (assoc R L R ⊗ₘ 𝟙 L) (whiskerLeftIso ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L)
          (middleTwoUnitor R L)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ p.coev)
      (whiskerLeftIso (p.coev ⊗ₘ 𝟙 (R ⊗ L)) (whiskerLeftIso (assocInv (R ⊗ L) R L)
        (whiskerLeftIso (assoc R L R ⊗ₘ 𝟙 L)
          (whiskerRightIso (assocNat (𝟙 R) p.ev (𝟙 L)) (𝟙 R ⊗ₘ lunit L)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ p.coev)
      (whiskerLeftIso (p.coev ⊗ₘ 𝟙 (R ⊗ L))
        (whiskerRightIso (pentagonInvLeft R L R L)
          ((𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))))) ≪⊗≫
    whiskerRightIso Swallowtail.lunitInvIsoRunitInv
      ((𝟙 (unitObj B) ⊗ₘ p.coev) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ L)) ≫ assoc R L (R ⊗ L) ≫
        (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) ≪⊗≫
    Iso.refl _

/-- `ζ_C^A` is `pswB_zetaCoevRPre` followed by the first half of the interchanger. -/
theorem pswB_zetaCoevR_eq :
    p.zetaCoevR = p.pswB_zetaCoevRPre ≪≫
      whiskerLeftIso (runitInv (unitObj B))
        (whiskerRightIso p.coevInterchangeFst
          (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) :=
  Iso.ext (by
    dsimp only [zetaCoevR, pswB_zetaCoevRPre, bicategoricalIsoComp, Iso.trans, Iso.refl, whiskerLeftIso, whiskerRightIso]
    bicategory)

/-- The first seven cells of `ζ_C^A` are casts. -/
theorem pswB_isCast_zetaCoevRPre : IsCastIso p.pswB_zetaCoevRPre := by
  unfold pswB_zetaCoevRPre
  pswB_split
  all_goals first
    | exact p.pswB_isCast_coevUnitL
    | exact pswB_isCast_lunitAssocInv _ _
    | exact p.pswB_isCast_coevAssocInvStep
    | exact pswB_isCast_pentagonInvLeft _ _ _ _
    | exact pswB_isCast_lunitInvIsoRunitInv
    | pswB_cast

/-- The first three cells of `ζ_C^{A'}` (`zetaCoevL`), before the inverse of `coevInterchangeSnd`: a cast (the bracketing of `≪⊗≫`
apart). -/
def pswB_zetaCoevLPre :
    p.coev ≫ p.tensorRCuspLTarget ≅
      runitInv (unitObj B) ≫ ((p.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R ⊗ L) ⊗ₘ p.coev)) ≫
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) :=
  whiskerRightIso p.coevUnitR _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (p.coev ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (runitAssoc R L)
        ((𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫
          (𝟙 R ⊗ₘ lunit L)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (p.coev ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso p.coevAssocStep.symm
        ((𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)))) ≪⊗≫
    Iso.refl _

/-- `ζ_C^{A'}` is `pswB_zetaCoevLPre` followed by the inverse of the second half of the interchanger. -/
theorem pswB_zetaCoevL_eq :
    p.zetaCoevL = p.pswB_zetaCoevLPre ≪≫
      whiskerLeftIso (runitInv (unitObj B))
        (whiskerRightIso p.coevInterchangeSnd.symm
          (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) :=
  Iso.ext (by
    dsimp only [zetaCoevL, pswB_zetaCoevLPre, bicategoricalIsoComp, Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso,
      whiskerRightIso]
    bicategory)

/-- The first three cells of `ζ_C^{A'}` are casts. -/
theorem pswB_isCast_zetaCoevLPre : IsCastIso p.pswB_zetaCoevLPre := by
  unfold pswB_zetaCoevLPre
  pswB_split
  all_goals first
    | exact p.pswB_isCast_coevUnitR
    | exact pswB_isCast_runitAssoc _ _
    | exact p.pswB_isCast_coevAssocStep
    | pswB_cast

/-- The frame of the `coev`-zigzag words, source side: `c ⊙ (T_R ⊗ U_L)` is `r•_I`, then `(I ⊗ c) ⊙ (c ⊗ U_{RL})`, then
`a_{R,L,RL} ⊙ (R ⊗ a•_{L,R,L}) ⊙ (R ⊗ (e ⊗ L)) ⊙ (R ⊗ l_L)`. -/
theorem pswB_zigzagCoev_frame_src :
    p.coev ≫ p.cuspRTensorLTarget =
      runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ p.coev) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ L))) ≫
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) := by
  obtain ⟨h, -⟩ := p.pswB_isCast_zetaCoevRPre
  exact h

/-- The frame of the `coev`-zigzag words, target side: `r•_I`, then `(c ⊗ I) ⊙ (U_{RL} ⊗ c)`, then the tail, is `c ⊙ (U_R ⊗ T_L)`. -/
theorem pswB_zigzagCoev_frame_tgt :
    runitInv (unitObj B) ≫ ((p.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R ⊗ L) ⊗ₘ p.coev)) ≫
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) =
      p.coev ≫ p.tensorRCuspLTarget := by
  obtain ⟨h, -⟩ := p.pswB_isCast_zetaCoevLPre.symm
  exact h

/-- The two halves of `coevInterchange` compose to `Σ_{c,c}⁻¹`, in `hom` form. -/
theorem pswB_coevInterchangeFst_hom_comp_coevInterchangeSnd_hom :
    p.coevInterchangeFst.hom ≫ p.coevInterchangeSnd.hom = (interchanger p.coev p.coev).inv := by
  rw [← Iso.trans_hom, pswB_coevInterchangeFst_trans_coevInterchangeSnd]; rfl

/-- `coevInterchangeFst` is `Σ_{c,c}⁻¹` followed by `coevInterchangeSnd` undone. -/
theorem pswB_coevInterchangeFst_hom_eq :
    p.coevInterchangeFst.hom = (interchanger p.coev p.coev).inv ≫ p.coevInterchangeSnd.inv := by
  rw [Iso.eq_comp_inv, ← Iso.trans_hom, pswB_coevInterchangeFst_trans_coevInterchangeSnd]; rfl

/-- **(v)** (`t6°`) The `coev` zigzag exchange in the mirror order, `ζ_C^A ≪≫ (ζ_C^{A'})⁻¹ : c ⊙ (T_R ⊗ U_L) ≅ c ⊙ (U_R ⊗ T_L)`, is
`Σ_{c,c}⁻¹` on the strand `(I ⊗ c) ⊙ (c ⊗ U_{RL}) ⇒ (c ⊗ I) ⊙ (U_{RL} ⊗ c)`, whiskered by `r•_I` (left) and by the tail of the zigzag
word (right), between the casts of the frame equations. Proof: `pswB_zetaCoevR_eq` splits off `coevInterchangeFst`; the second half of the
interchanger is cubical, so a cast, and the two halves compose to `Σ_{c,c}⁻¹` (`coevInterchange_eq_interchanger_symm`); the remaining cells
are casts (`pswB_isCast_zetaCoevRPre`, `pswB_isCast_zetaCoevLPre`; `pswB_zetaCoevR_eq`, `pswB_zetaCoevL_eq`). -/
theorem pswB_zetaCoevR_trans_zetaCoevL_symm_eq :
    p.zetaCoevR ≪≫ p.zetaCoevL.symm =
      eqToIso p.pswB_zigzagCoev_frame_src ≪≫
        whiskerLeftIso (runitInv (unitObj B))
          (whiskerRightIso (interchanger p.coev p.coev).symm
            (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) ≪≫
        eqToIso p.pswB_zigzagCoev_frame_tgt := by
  have h₁ := p.pswB_isCast_zetaCoevRPre.eq_eqToIso p.pswB_zigzagCoev_frame_src
  have h₂ := p.pswB_isCast_zetaCoevLPre.symm.eq_eqToIso p.pswB_zigzagCoev_frame_tgt
  rw [← h₁, ← h₂]
  -- the two halves of the interchanger, whiskered, compose to `Σ_{c,c}⁻¹` whiskered
  have hFS : ∀ {Z : unitObj B ⟶ R ⊗ L} (γ : _ ≅ Z),
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso p.coevInterchangeFst
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) ≪≫
        (whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso p.coevInterchangeSnd.symm
          (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)))).symm ≪≫ γ =
      whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (interchanger p.coev p.coev).symm
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) ≪≫ γ := fun γ => by
    rw [← Iso.trans_assoc]
    congr 1
    exact Iso.ext (by
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
        whiskerRightIso_inv, ← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight,
        pswB_coevInterchangeFst_hom_comp_coevInterchangeSnd_hom])
  delta zigzagCoevWord
  rw [pswB_zetaCoevR_eq, pswB_zetaCoevL_eq, Iso.trans_symm]
  simp only [Iso.trans_assoc]
  rw [hFS]

/-- (v) (`t6°`) in `hom` form. -/
theorem pswB_zetaCoevR_trans_zetaCoevL_symm_hom :
    (p.zetaCoevR ≪≫ p.zetaCoevL.symm).hom =
      eqToHom p.pswB_zigzagCoev_frame_src ≫
        runitInv (unitObj B) ◁ ((interchanger p.coev p.coev).inv ▷
          (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) ≫
        eqToHom p.pswB_zigzagCoev_frame_tgt := by
  rw [pswB_zetaCoevR_trans_zetaCoevL_symm_eq]; rfl

/-- **(v)** (`t6`) The `coev` zigzag exchange in the lower order, `ζ_C^{A'} ≪≫ (ζ_C^A)⁻¹ : c ⊙ (U_R ⊗ T_L) ≅ c ⊙ (T_R ⊗ U_L)`, is
`Σ_{c,c}` whiskered by `r•_I` and the tail, between the inverse casts. -/
theorem pswB_zetaCoevL_trans_zetaCoevR_symm_eq :
    p.zetaCoevL ≪≫ p.zetaCoevR.symm =
      eqToIso p.pswB_zigzagCoev_frame_tgt.symm ≪≫
        whiskerLeftIso (runitInv (unitObj B))
          (whiskerRightIso (interchanger p.coev p.coev)
            (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) ≪≫
        eqToIso p.pswB_zigzagCoev_frame_src.symm := by
  have h : p.zetaCoevL ≪≫ p.zetaCoevR.symm = (p.zetaCoevR ≪≫ p.zetaCoevL.symm).symm := by
    rw [Iso.trans_symm, Iso.symm_symm_eq]
  rw [h, pswB_zetaCoevR_trans_zetaCoevL_symm_eq]
  ext
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerRightIso_hom, Iso.symm_inv, Category.assoc]

/-- (v) (`t6`) in `hom` form. -/
theorem pswB_zetaCoevL_trans_zetaCoevR_symm_hom :
    (p.zetaCoevL ≪≫ p.zetaCoevR.symm).hom =
      eqToHom p.pswB_zigzagCoev_frame_tgt.symm ≫
        runitInv (unitObj B) ◁ ((interchanger p.coev p.coev).hom ▷
          (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) ≫
        eqToHom p.pswB_zigzagCoev_frame_src.symm := by
  rw [pswB_zetaCoevL_trans_zetaCoevR_symm_eq]; rfl

end DualPair

end MonoidalBicategory

section CastWord

variable {B : Type u} [Bicategory.{w, v} B]

/-- `θ` is the two-letter word `L₁ ; L₂` up to casts: `θ = eqToHom ≫ L₁ ≫ eqToHom ≫ L₂ ≫ eqToHom` for some equalities of 1-cells. -/
def CastWord₂ {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) {a₁ b₁ a₂ b₂ : X ⟶ Y} (L₁ : a₁ ⟶ b₁) (L₂ : a₂ ⟶ b₂) : Prop :=
  ∃ (p : f = a₁) (q : b₁ = a₂) (r : b₂ = g), θ = eqToHom p ≫ L₁ ≫ eqToHom q ≫ L₂ ≫ eqToHom r

/-- `θ` is the one-letter word `L` up to casts. -/
def CastWord₁ {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) {a b : X ⟶ Y} (L : a ⟶ b) : Prop :=
  ∃ (p : f = a) (q : b = g), θ = eqToHom p ≫ L ≫ eqToHom q

/-- `θ` is the three-letter word `L₁ ; L₂ ; L₃` up to casts. -/
def CastWord₃ {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} (L₁ : a₁ ⟶ b₁) (L₂ : a₂ ⟶ b₂) (L₃ : a₃ ⟶ b₃) : Prop :=
  ∃ (p : f = a₁) (q : b₁ = a₂) (r : b₂ = a₃) (s : b₃ = g), θ = eqToHom p ≫ L₁ ≫ eqToHom q ≫ L₂ ≫ eqToHom r ≫ L₃ ≫ eqToHom s

/-- A cast isomorphism is `eqToIso` of the 1-cell equality it carries (`h.choose`), as a rewrite rule. -/
theorem castIso_eq_eqToIso_choose {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} [Bicategory.Strict B] (h : IsCastIso e) : e = eqToIso h.choose :=
  h.eq_eqToIso _

/-- Conjugating a one-letter word by casts gives a one-letter word with the same letter (`c₁ ≫ θ ≫ c₂`). -/
theorem CastWord₁.conj {X Y : B} {f₁ f₂ g₂ g₁ : X ⟶ Y} {c₁ : f₁ ⟶ f₂} {θ : f₂ ⟶ g₂} {c₂ : g₂ ⟶ g₁} {a b : X ⟶ Y} {L : a ⟶ b}
    (h₁ : IsCast c₁) (h : CastWord₁ θ L) (h₂ : IsCast c₂) : CastWord₁ (c₁ ≫ θ ≫ c₂) L := by
  obtain ⟨p₁, rfl⟩ := h₁
  obtain ⟨p₂, rfl⟩ := h₂
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p₁.trans p, q.trans p₂, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- Conjugating a one-letter word written as two factors by casts (`c₁ ≫ z₁ ≫ z₂ ≫ c₂`, the bracketing of `Iso.trans_hom`). -/
theorem CastWord₁.conj₂ {X Y : B} {f₁ f₂ m g₂ g₁ : X ⟶ Y} {c₁ : f₁ ⟶ f₂} {z₁ : f₂ ⟶ m} {z₂ : m ⟶ g₂} {c₂ : g₂ ⟶ g₁} {a b : X ⟶ Y}
    {L : a ⟶ b} (h₁ : IsCast c₁) (h : CastWord₁ (z₁ ≫ z₂) L) (h₂ : IsCast c₂) : CastWord₁ (c₁ ≫ z₁ ≫ z₂ ≫ c₂) L := by
  rw [← Category.assoc z₁]
  exact CastWord₁.conj h₁ h h₂


end CastWord

section Frames

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Whiskering with a 1-cell equal to an identity is a cast conjugation (`B` strict). -/
theorem whiskerLeft_eq_id_eq {X Z : B} {e : X ⟶ X} (he : e = 𝟙 X) {f g : X ⟶ Z} (θ : f ⟶ g) :
    e ◁ θ = eqToHom (by rw [he, Category.id_comp]) ≫ θ ≫ eqToHom (by rw [he, Category.id_comp]) := by
  subst he
  simp [Bicategory.Strict.leftUnitor_eqToIso]

/-- The frame `b_{I,I} ◁ -` is a cast conjugation (`braid_unit_unit`). -/
theorem whiskerLeft_braidUnit_eq {Z : B} {f g : unitObj B ⊗ unitObj B ⟶ Z} (θ : f ⟶ g) :
    braid (unitObj B) (unitObj B) ◁ θ =
      eqToHom (by rw [braid_unit_unit, Category.id_comp]) ≫ θ ≫ eqToHom (by rw [braid_unit_unit, Category.id_comp]) :=
  whiskerLeft_eq_id_eq braid_unit_unit θ

/-- Re-association of a whiskered letter is a cast conjugation (`whisker_assoc`, `B` strict). -/
theorem whiskerLeft_whiskerRight_assoc_eq {X Y Z W : B} (e : X ⟶ Y) {f g : Y ⟶ Z} (θ : f ⟶ g) (h : Z ⟶ W) :
    (e ◁ θ) ▷ h = eqToHom (Category.assoc e f h) ≫ e ◁ (θ ▷ h) ≫ eqToHom (Category.assoc e g h).symm := by
  rw [whisker_assoc]
  simp [Bicategory.Strict.associator_eqToIso]

/-- **The LHS letter `Σ_{C',C'}` in the opened frame.** `L_C = (L•_I ◁ b_{I,I} ◁ Σ) ▷ T` equals, up to casts, `L•_I ◁ (Σ ▷ T)` — the frame of
`K₂` of `kappaCoreLower_inv_castWord₃`. -/
theorem lhsLetterC_frame {Z : B} {f g : unitObj B ⊗ unitObj B ⟶ Z} (θ : f ⟶ g) (T : Z ⟶ unitObj B) :
    (lunitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ θ)) ▷ T =
      eqToHom (by rw [braid_unit_unit]; simp) ≫ lunitInv (unitObj B) ◁ (θ ▷ T) ≫ eqToHom (by rw [braid_unit_unit]; simp) := by
  rw [whiskerLeft_whiskerRight_assoc_eq, whiskerLeft_braidUnit_eq]
  simp only [whiskerLeft_comp, comp_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
    MonoidalBicategory.DualPair.eqToHom_whiskerRight', Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Frames

end Cattrace
