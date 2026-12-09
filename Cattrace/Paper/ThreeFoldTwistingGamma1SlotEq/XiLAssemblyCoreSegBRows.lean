import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.BricksB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.BridgeB39p3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TmplB1Words
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBoxLadder
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegABoxRows
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegASrcRows
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts

/-! # `XiLAssemblyCoreSegBRows`: the cast rows of SEG-B's two block passages (`lem_gamma1_slot_xi`, the left Ξ core)

G2 hand for the SEG-B block squares (hand-off from the G3 left holder), 2026-10-31; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBRows` (prefix `xlcB_`; no `sorry`; landed imports only). SEG-B's two block
passages — `E*_8` through the ten braid letters of `xL_B1W0` against `xlc_srcThrough d (xL_B1W0 d)`, and `P` through them against
`xlc_boxThrough d P (xL_B1W0 d)` — are closed, as SEG-A's were (`XiLAssemblyCoreSegABox`, `XiLAssemblyCoreSegASrcRows`), by `IsCastIso.ext`:
both sides are casts between the same 1-cells under the quasistrict fields. This module holds every cast row the two squares need that is
not already landed:

* the helper cells of G4's across-bricks (`SrcAcross`, `Hex`): `srcNestCounit`, `srcRegroupInv`, `srcRegroupR`, `srcRegroupRInv` (tensorators,
  `middleTwoUnitorRev'`, `assocNat`, units — rows `xlcB_isCast_srcNestCounit`, `xlcB_isCast_srcRegroupInv`, `xlcB_isCast_srcRegroupR`,
  `xlcB_isCast_srcRegroupRInv`), and `srcBottomPast S E` at a cast 1-cell `E` (`xlcB_isCast_srcBottomPast_castHom`: QS.2 for
  `lunitInvNaturality`, `blockInterchange S (eqToHom _)`, `tensorIdLeft`, `assocNat`);
* the six source across-bricks of SEG-B (`BricksB`): the forms `srcAcrossZ`, `srcAcrossZNest`, `srcAcrossW`, `srcAcrossWR`, `srcAcrossWBare`
  (`srcAcrossCore(Bare)` = `compNat` of the end cells, `assocInvNat`, `whiskerNatRight (braidNat evZ evW) (𝟙 T)` with one of `evZ`, `evW` an
  identity — QS.2 — and `assocNat`), hence `g1eBSrcWAcross1–6`, `g1eBSrcZAcross1–2` (`xlcB_isCast_g1eBSrc*Across*`);
* the one-hole transports of SEG-B (instances of G2's `Word.transport_isCast`, `TransportCast`): `Word.transport (xL_srcIns d) (xL_B1W0 d)`,
  `Word.transport (xla_boxIns d P) (xL_B1W0 d)` (the template `xL_B1W0` has one hole, strand 5), and G4's box transports
  `g1eBCarry39Aux2–9` (`P` across `s6, s4, s3, s2, G2b, G2a`; `G2a`, `G2b` past `G1`);
* the right factors: `xlc_srcThrough d (xL_B1W0 d)` (`xlc_isCast_srcThrough_of`) and `xlc_boxThrough d P (xL_B1W0 d)` (the `xL_B1W0` twin of
  `xlcb_isCast_boxThrough`, from `xlcb_isCast_boxConvT/S`).

The passes of `E*_8`/`P` past the letters `s8, s7, s5, G1` are `tlComp₂₂` towers over `srcBottomPast d.evDual E` / `blockInterchange P E` with
`E` the letter (`xlc_isCast_srcBottomPast_word`, `isCast_blockInterchange_eval_snd`, landed), and the frames are `α_`, whiskers and `rebr`
(`xlc_isCast_conj`, `rebr_isCast`, landed): the three `_of` theorems of the block squares compose these rows and are written against the frozen
statements of `XiLAssemblyCoreSegBBlocks`. Strictness is activated per section by
`attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`, never globally. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Helpers

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace MonoidalBicategory

/-- The counit of the re-nesting `Φ ⊙ Φ• ≅ U` (`Hex`) is a cast: a tensorator, `tlWhisk` of the unit of `a`, the unit constraint, `λ_`,
the unit of `a`, under `≪⊗≫`. -/
theorem xlcB_isCast_srcNestCounit (z₁ z₂ r Y : B) : IsCastIso (srcNestCounit z₁ z₂ r Y) := by
  unfold srcNestCounit
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.refl _) (by xiu_cast_coh) ?_
  exact IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ ((IsCastIso.whiskerRightIso ((isCast_tensorLeftComp _ _ _).trans
    ((isCast_tlWhisk _ (isCast_assocUnit _ _ _).symm).trans (isCast_mapId _))) _).trans (IsCastIso.leftUnitor _))) (by xiu_cast_coh)
    (isCast_assocUnit _ _ _).symm

/-- `srcRegroupInv` (the regrouping in the direction of the generated words, `Hex`) is a cast: `ρ_`, the counit of the re-nesting, `α_`,
`srcRegroup` (`xlc_isCast_srcRegroup`). -/
theorem xlcB_isCast_srcRegroupInv {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y : B) : IsCastIso (srcRegroupInv S r Y) := by
  unfold srcRegroupInv
  exact (IsCastIso.rightUnitor _).symm.trans ((IsCastIso.whiskerLeftIso _ (xlcB_isCast_srcNestCounit _ _ _ _).symm).trans
    ((IsCastIso.associator _ _ _).symm.trans (IsCastIso.whiskerRightIso (TwoDualizableData.xlc_isCast_srcRegroup S r Y).symm _)))

/-- `srcRegroupR` (the right-insertion regrouping, `SrcAcross`) is a cast: the three-fold tensorator, `middleTwoUnitorRev'`
(`xqs_isCast_middleTwoUnitorRev'`), `assocNat`, the tensorator, under `≪⊗≫`. -/
theorem xlcB_isCast_srcRegroupR {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W T : B) : IsCastIso (srcRegroupR S W T) := by
  unfold srcRegroupR
  refine IsCastIso.bicategoricalIsoComp (isCast_tensorLeftComp₃ _ _ _ _).symm (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_middleTwoUnitorRev' W T) _) (by xiu_cast_coh) ?_
  exact IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocNat _ _ _).symm _)) (by xiu_cast_coh)
    (IsCastIso.whiskerRightIso (isCast_tensorRightComp _ _ _) _)

/-- `srcRegroupRInv` (`SrcAcross`) is a cast: `ρ_`, the counit of the re-nesting, `α_`, `srcRegroupR`. -/
theorem xlcB_isCast_srcRegroupRInv {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W T : B) : IsCastIso (srcRegroupRInv S W T) := by
  unfold srcRegroupRInv
  exact (IsCastIso.rightUnitor _).symm.trans ((IsCastIso.whiskerLeftIso _ (xlcB_isCast_srcNestCounit _ _ _ _).symm).trans
    ((IsCastIso.associator _ _ _).symm.trans (IsCastIso.whiskerRightIso (xlcB_isCast_srcRegroupR S W T).symm _)))

/-- `srcBottomPast S E` (`NecklaceMoves`) at a cast 1-cell `E` is a cast: `lunitInvNaturality E` (QS.2), `blockInterchange S (eqToHom _)`,
`tensorIdLeft`, `assocNat`, under `≪⊗≫`. -/
theorem xlcB_isCast_srcBottomPast_castHom {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E : R ⟶ R'} (hE : IsCastHom E) :
    IsCastIso (srcBottomPast S E) := by
  obtain ⟨p, rfl⟩ := hE
  unfold srcBottomPast
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.refl _) (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_lunitInvNaturality _) _) (by xiu_cast_coh) ?_
  refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_blockInterchange_eqToHom_snd S p) _))
    (by xiu_cast_coh) ?_
  exact IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.trans (IsCastIso.whiskerRightIso (isCast_tensorIdLeft _ _ _).symm _) (isCast_assocNat _ _ _)))) (by xiu_cast_coh) (IsCastIso.refl _)

end MonoidalBicategory

end Helpers

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Bricks

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The Z-bundle forms -/

theorem xlcB_isCast_srcAcrossZ1 (Z₁ Zr W T : B) : IsCastIso (srcAcrossZ1 d Z₁ Zr W T) := by
  unfold srcAcrossZ1
  exact (IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso (xqs_isCast_tlComp₂₁ _ (xlcB_isCast_srcRegroupInv _ _ _).symm) _).trans
    ((isCast_assocInvNat _ _ _).trans (IsCastIso.whiskerLeftIso _ (isCast_tensorIdRight _ _ _).symm)))

theorem xlcB_isCast_srcAcrossZ7 (Z₁ Zr W T : B) : IsCastIso (srcAcrossZ7 d Z₁ Zr W T) := by
  unfold srcAcrossZ7
  exact xlc_isCast_tlComp₂₂ _ ((IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso (isCast_assocNat _ _ _) _).trans
    ((IsCastIso.associator _ _ _).trans (IsCastIso.whiskerLeftIso _ (xqs_isCast_tlComp₂₁ _ (xlc_isCast_srcRegroup _ _ _).symm)))))

/-- The Z-bundle source brick (`g1eBSrcZAcross1`) is a cast: `srcAcrossCore` of two cast end cells, `braidNat _ (𝟙 W)` (QS.2). -/
theorem xlcB_isCast_srcAcrossZ (Z₁ Zr W T : B) : IsCastIso (srcAcrossZ d Z₁ Zr W T) := by
  unfold srcAcrossZ srcAcrossCore
  exact IsCastIso.symm (isCast_compNat (isCast_compNat (isCast_compNat (xlcB_isCast_srcAcrossZ1 d Z₁ Zr W T) (isCast_assocInvNat _ _ _))
    (xlc_isCast_whiskerNatRight_id (isCast_braidNat_id_snd _) _)) (isCast_compNat (isCast_assocNat _ _ _) (xlcB_isCast_srcAcrossZ7 d Z₁ Zr W T)))

theorem xlcB_isCast_srcAcrossZNest1 (Z₁ Zr W T : B) {Zrn : B} {E_r : Zrn ⟶ Zr ⊗ (W ⊗ T)} (hE : IsCastHom E_r) :
    IsCastIso (srcAcrossZNest1 d Z₁ Zr W T E_r) := by
  unfold srcAcrossZNest1
  exact (IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _
    ((IsCastIso.whiskerLeftIso _ ((IsCastIso.whiskerRightIso (isCast_tensorLeftComp _ _ _).symm _).trans (IsCastIso.associator _ _ _))).trans
      ((IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso (xlcB_isCast_srcBottomPast_castHom _ hE).symm _).trans
        ((IsCastIso.associator _ _ _).trans (IsCastIso.whiskerLeftIso _ (xlcB_isCast_srcRegroupInv _ _ _).symm)))))) _).trans
    ((IsCastIso.associator _ _ _).trans ((IsCastIso.whiskerLeftIso _ (isCast_assocInvNat _ _ _)).trans
      ((IsCastIso.associator _ _ _).symm.trans (IsCastIso.whiskerLeftIso _ (isCast_tensorIdRight _ _ _).symm)))))

theorem xlcB_isCast_srcAcrossZNest7 (Z₁ Zr W T : B) {Zrn' : B} {E'_r : Zr ⊗ T ⟶ Zrn'} (hE : IsCastHom E'_r) :
    IsCastIso (srcAcrossZNest7 d Z₁ Zr W T E'_r) := by
  unfold srcAcrossZNest7
  exact xlc_isCast_tlComp₂₂ _ ((IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso (isCast_assocNat _ _ _) _).trans
    ((IsCastIso.associator _ _ _).trans ((IsCastIso.whiskerLeftIso _ (xlc_isCast_tlComp₂₂ _
      ((IsCastIso.whiskerLeftIso _ ((IsCastIso.whiskerLeftIso _ (isCast_tensorLeftComp _ _ _).symm).trans (IsCastIso.associator _ _ _).symm)).trans
        ((IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso (xlc_isCast_srcRegroup _ _ _).symm _).trans
          (xlcB_isCast_srcBottomPast_castHom _ hE).symm))))).trans (IsCastIso.associator _ _ _).symm))))

/-- The nested Z-bundle source brick (`g1eBSrcZAcross2`) is a cast when the (un)nesting letters are casts. -/
theorem xlcB_isCast_srcAcrossZNest (Z₁ Zr W T : B) {Zrn Zrn' : B} {E_r : Zrn ⟶ Zr ⊗ (W ⊗ T)} {E'_r : Zr ⊗ T ⟶ Zrn'}
    (hE : IsCastHom E_r) (hE' : IsCastHom E'_r) : IsCastIso (srcAcrossZNest d Z₁ Zr W T E_r E'_r) := by
  unfold srcAcrossZNest srcAcrossCore
  exact IsCastIso.symm (isCast_compNat (isCast_compNat (isCast_compNat (xlcB_isCast_srcAcrossZNest1 d Z₁ Zr W T hE) (isCast_assocInvNat _ _ _))
    (xlc_isCast_whiskerNatRight_id (isCast_braidNat_id_snd _) _))
    (isCast_compNat (isCast_assocNat _ _ _) (xlcB_isCast_srcAcrossZNest7 d Z₁ Zr W T hE')))

/-! ### The W-bundle forms -/

theorem xlcB_isCast_srcAcrossW1 (Z₁ Zr W T : B) : IsCastIso (srcAcrossW1 d Z₁ Zr W T) := by
  unfold srcAcrossW1
  exact (IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso
    (xqs_isCast_tlComp₂₁ _ (xqs_isCast_tlComp₂₁ _ (xlcB_isCast_srcRegroupRInv _ _ _).symm)) _).trans (isCast_assocInvNat _ _ _))

theorem xlcB_isCast_srcAcrossW7 (Z₁ Zr W T : B) : IsCastIso (srcAcrossW7 d Z₁ Zr W T) := by
  unfold srcAcrossW7
  exact (IsCastIso.whiskerRightIso (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) ((isCast_tensorIdLeft _ _ _).trans (isCast_mapId _))) _).trans
    ((IsCastIso.whiskerLeftIso _ ((IsCastIso.whiskerLeftIso _ (isCast_tensorLeftComp _ _ _).symm).trans (IsCastIso.associator _ _ _).symm)).trans
      ((IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso (xlcB_isCast_srcRegroupR _ _ _).symm _).trans
        (xlc_isCast_tlComp₂₂ _ (xlcB_isCast_srcBottomPast_castHom _ ⟨_, assoc_eqToHom _ _ _⟩).symm))))

/-- The W-bundle source brick, `Z` two strands (`g1eBSrcWAcross3–6`), is a cast: `braidNat (𝟙 ⊗ 𝟙) _` (QS.2 after `id_tensorHom_id`). -/
theorem xlcB_isCast_srcAcrossW (Z₁ Zr W T : B) : IsCastIso (srcAcrossW d Z₁ Zr W T) := by
  unfold srcAcrossW srcAcrossCore
  exact IsCastIso.symm (isCast_compNat (isCast_compNat (isCast_compNat (xlcB_isCast_srcAcrossW1 d Z₁ Zr W T) (isCast_assocInvNat _ _ _))
    (xlc_isCast_whiskerNatRight_id (xlc_isCast_braidNat_idid_fst _ _ _) _))
    (isCast_compNat (isCast_assocNat _ _ _) (xlcB_isCast_srcAcrossW7 d Z₁ Zr W T)))

theorem xlcB_isCast_srcAcrossWR1 (Z W₁ W₂ T : B) : IsCastIso (srcAcrossWR1 d Z W₁ W₂ T) := by
  unfold srcAcrossWR1
  exact xlc_isCast_tlComp₂₂ _ ((IsCastIso.associator _ _ _).symm.trans
    ((IsCastIso.whiskerRightIso (xqs_isCast_tlComp₂₁ _ (xlcB_isCast_srcRegroupRInv _ _ _).symm) _).trans (isCast_assocInvNat _ _ _)))

theorem xlcB_isCast_srcAcrossWR7 (Z W₁ W₂ T : B) : IsCastIso (srcAcrossWR7 d Z W₁ W₂ T) := by
  unfold srcAcrossWR7
  exact (IsCastIso.whiskerRightIso (isCast_tensorIdRight _ _ _) _).trans ((IsCastIso.associator _ _ _).symm.trans
    ((IsCastIso.whiskerRightIso (isCast_assocNat _ _ _) _).trans ((IsCastIso.associator _ _ _).trans
      (IsCastIso.whiskerLeftIso _ (xqs_isCast_tlComp₂₁ _ (xlcB_isCast_srcRegroupR _ _ _).symm)))))

/-- The W-bundle source brick, `Z` single, `W` two strands (`g1eBSrcWAcross1`), is a cast: `braidNat (𝟙 Z) _` (QS.2). -/
theorem xlcB_isCast_srcAcrossWR (Z W₁ W₂ T : B) : IsCastIso (srcAcrossWR d Z W₁ W₂ T) := by
  unfold srcAcrossWR srcAcrossCore
  exact IsCastIso.symm (isCast_compNat (isCast_compNat (isCast_compNat (xlcB_isCast_srcAcrossWR1 d Z W₁ W₂ T) (isCast_assocInvNat _ _ _))
    (xlc_isCast_whiskerNatRight_id (isCast_braidNat_id_fst _) _))
    (isCast_compNat (isCast_assocNat _ _ _) (xlcB_isCast_srcAcrossWR7 d Z W₁ W₂ T)))

theorem xlcB_isCast_srcAcrossWBare1 (Z W T : B) : IsCastIso (srcAcrossWBare1 d Z W T) := by
  unfold srcAcrossWBare1
  exact xqs_isCast_tlComp₂₁ _ (xlcB_isCast_srcRegroupRInv _ _ _).symm

theorem xlcB_isCast_srcAcrossWBare7 (Z W T : B) : IsCastIso (srcAcrossWBare7 d Z W T) := by
  unfold srcAcrossWBare7
  exact (IsCastIso.whiskerRightIso (isCast_tensorIdRight _ _ _) _).trans (xlcB_isCast_srcRegroupR _ _ _).symm

/-- The bare W-bundle source brick, `Z` and `W` single (`g1eBSrcWAcross2`), is a cast: `srcAcrossCoreBare` of two cast end cells, the unitors
of its padding, `braidNat (𝟙 Z) _` (QS.2). -/
theorem xlcB_isCast_srcAcrossWBare (Z W T : B) : IsCastIso (srcAcrossWBare d Z W T) := by
  unfold srcAcrossWBare srcAcrossCoreBare
  exact (IsCastIso.whiskerRightIso ((IsCastIso.whiskerRightIso (IsCastIso.whiskerRightIso (IsCastIso.leftUnitor _).symm _) _).trans
      (IsCastIso.whiskerLeftIso _ (IsCastIso.rightUnitor _).symm)) _).trans
    (IsCastIso.symm (isCast_compNat (isCast_compNat (isCast_compNat ((xlcB_isCast_srcAcrossWBare1 d Z W T).trans (IsCastIso.leftUnitor _).symm)
      (isCast_assocInvNat _ _ _)) (xlc_isCast_whiskerNatRight_id (isCast_braidNat_id_fst _) _))
      (isCast_compNat (isCast_assocNat _ _ _) ((xlcB_isCast_srcAcrossWBare7 d Z W T).trans (IsCastIso.leftUnitor _).symm))))

/-! ### The six literal bricks of SEG-B's `E*_8` block -/

variable (M N P : A ⟶ A)

theorem xlcB_isCast_g1eBSrcWAcross1 : IsCastIso (g1eBSrcWAcross1 d M N P) := by
  unfold g1eBSrcWAcross1; exact xlcB_isCast_srcAcrossWR d _ _ _ _
theorem xlcB_isCast_g1eBSrcWAcross2 : IsCastIso (g1eBSrcWAcross2 d M N P) := by
  unfold g1eBSrcWAcross2; exact xlcB_isCast_srcAcrossWBare d _ _ _
theorem xlcB_isCast_g1eBSrcWAcross3 : IsCastIso (g1eBSrcWAcross3 d M N P) := by
  unfold g1eBSrcWAcross3; exact xlcB_isCast_srcAcrossW d _ _ _ _
theorem xlcB_isCast_g1eBSrcWAcross4 : IsCastIso (g1eBSrcWAcross4 d M N P) := by
  unfold g1eBSrcWAcross4; exact xlcB_isCast_srcAcrossW d _ _ _ _
theorem xlcB_isCast_g1eBSrcWAcross5 : IsCastIso (g1eBSrcWAcross5 d M N P) := by
  unfold g1eBSrcWAcross5; exact xlcB_isCast_srcAcrossW d _ _ _ _
theorem xlcB_isCast_g1eBSrcWAcross6 : IsCastIso (g1eBSrcWAcross6 d M N P) := by
  unfold g1eBSrcWAcross6; exact xlcB_isCast_srcAcrossW d _ _ _ _
theorem xlcB_isCast_g1eBSrcZAcross1 : IsCastIso (g1eBSrcZAcross1 d M N P) := by
  unfold g1eBSrcZAcross1; exact xlcB_isCast_srcAcrossZ d _ _ _ _
theorem xlcB_isCast_g1eBSrcZAcross2 : IsCastIso (g1eBSrcZAcross2 d M N P) := by
  unfold g1eBSrcZAcross2
  exact xlcB_isCast_srcAcrossZNest d _ _ _ _
    (IsCastHom.comp (IsCastHom.tensorHom (IsCastHom.id _) ⟨_, assocInv_eqToHom _ _ _⟩) ⟨_, assocInv_eqToHom _ _ _⟩)
    (IsCastHom.comp ⟨_, assoc_eqToHom _ _ _⟩ (IsCastHom.tensorHom (IsCastHom.id _) ⟨_, assoc_eqToHom _ _ _⟩))

end Bricks

section Transports

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A) (M N P : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Instance of `Word.transport_isCast` at the source insertion on the one-hole template `xL_B1W0 d` (the transport inside
`xlc_srcThrough d (xL_B1W0 d)`). -/
theorem xlcB_transport_isCast_srcIns : IsCastIso (Word.transport (xL_srcIns d) (xL_B1W0 d)) := by
  exact Word.transport_isCast _ _

/-- Instance of `Word.transport_isCast` at the box insertion on `xL_B1W0 d` (the transport inside `xlc_boxThrough d P (xL_B1W0 d)`). -/
theorem xlcB_transport_isCast_boxIns : IsCastIso (Word.transport (xla_boxIns d P) (xL_B1W0 d)) := by
  exact Word.transport_isCast _ _

/-- G4's box transports of SEG-B (`P` across `s6, s4, s3, s2, G2b, G2a`; `G2a`, `G2b` past `G1`) are `Word.transport P w` on one-hole
templates: casts. -/
theorem xlcB_isCast_aux2 : IsCastIso (g1eBCarry39Aux2 d M N P) := by
  unfold g1eBCarry39Aux2; exact Word.transport_isCast _ _
theorem xlcB_isCast_aux3 : IsCastIso (g1eBCarry39Aux3 d M N P) := by
  unfold g1eBCarry39Aux3; exact Word.transport_isCast _ _
theorem xlcB_isCast_aux4 : IsCastIso (g1eBCarry39Aux4 d M N P) := by
  unfold g1eBCarry39Aux4; exact Word.transport_isCast _ _
theorem xlcB_isCast_aux5 : IsCastIso (g1eBCarry39Aux5 d M N P) := by
  unfold g1eBCarry39Aux5; exact Word.transport_isCast _ _
theorem xlcB_isCast_aux6 : IsCastIso (g1eBCarry39Aux6 d M N P) := by
  unfold g1eBCarry39Aux6; exact Word.transport_isCast _ _
theorem xlcB_isCast_aux7 : IsCastIso (g1eBCarry39Aux7 d M N P) := by
  unfold g1eBCarry39Aux7; exact Word.transport_isCast _ _
theorem xlcB_isCast_aux8 : IsCastIso (g1eBCarry39Aux8 d M N P) := by
  unfold g1eBCarry39Aux8; exact Word.transport_isCast _ _
theorem xlcB_isCast_aux9 : IsCastIso (g1eBCarry39Aux9 d M N P) := by
  unfold g1eBCarry39Aux9; exact Word.transport_isCast _ _

/-- The transport-form source passage at `xL_B1W0` is a cast (`xlc_isCast_srcThrough_of` with the transport instance). -/
theorem xlcB_isCast_srcThrough : IsCastIso (xlc_srcThrough d (xL_B1W0 d)) :=
  xlc_isCast_srcThrough_of d _ (xlcB_transport_isCast_srcIns d)

/-- The transport-form box passage at `xL_B1W0` is a cast: the `xL_B1W0` twin of `xlcb_isCast_boxThrough` — the one-hole transport
between the two box conversions (`xlcb_isCast_boxConvT/S`), under `α_`. -/
theorem xlcB_isCast_boxThrough : IsCastIso (xlc_boxThrough d P (xL_B1W0 d)) := by
  have hT := xlcB_transport_isCast_boxIns d P
  have hCT := xlcb_isCast_boxConvT d P
  have hCS := xlcb_isCast_boxConvS d P
  unfold xlc_boxThrough
  exact (IsCastIso.associator _ _ _).trans ((IsCastIso.whiskerLeftIso _ ((IsCastIso.associator _ _ _).trans
    ((IsCastIso.whiskerLeftIso _ hCT.symm).trans ((IsCastIso.associator _ _ _).symm.trans
    ((IsCastIso.whiskerRightIso hT.symm _).trans (IsCastIso.associator _ _ _)))))).trans
    ((IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso hCS.symm _).trans (IsCastIso.associator _ _ _))))

end Transports

end TwoDualizableData

end Cattrace
