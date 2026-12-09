import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK5bS2bR_UnitPsi
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Bicategory.Monoidal.BraidingNatRunitInv
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase

/-!
# The (O°) dictionary: every landed hand-cut cell of `kappaTopMirror ≫ omegaTopMirror` and
`closedAssocMirror ≫ kappaBotMirror ≫ omegaBotMirror` read under the quasistrict model

DAG node `lem_three_block_cyclic_shift_compat`, the erase+sort mode's second test (the (O°) instance,
`lean/.sandbox/G4/quasistrict/o_mirror/openingsAgreeMirror_input.py`, tables `HAND_LEFT` / `HAND_RIGHT`). Under the
quasistrict ruling (`coord/changes/quasistrict.md`; the kit `Cattrace.Bicategory.Monoidal.Quasistrict`) every trivialized
structure cell is a cast, so each landed cell of the two sides is either

* a **cast**: `isCast_<cell> : IsCastIso (<cell> …)` and the rewrite rules `<cell>_hom_eqToHom : (<cell> …).hom = eqToHom _`,
  `<cell>_inv_eqToHom`, with the 1-cell equation `(isCast_<cell> …).choose` (proof irrelevance makes any proof of it
  interchangeable: `IsCast.ext`); or
* a **Σ** (one interchanger of two generating events, convention C1 of `NecklaceSigma.Tensorator`): the cell is identified
  with the engine's spelling (`<cell>_eq_sigma`, by `rfl`) and its `hom` is written `casts ≫ one blockInterchange e₁ e₂
  (whiskered) ≫ casts` with the events' full local 1-cells (`<cell>_hom_eq_sigma`). The Σ cells of the two sides are
  `k3Mirror`, `k10Mirror`, `w10Mirror` (under `𝟙 R' ⊗ −`: `tlComp₂₂`), the explicit `blockInterchange` cells of
  `omegaTopOpenRestMirror` / `omegaBotOpenRestMirror`, and the weak tensorator cells `compTensorRightId` (T7),
  `unitBlockMerge` (T3), `tensorIdCompLeft` (T6) at the instances listed in §6 — those whose "partner" is a unitor or an
  associator are casts (`isCast_*_of_eq`), the others are Σ's by the Tensorator's normal forms.

The three-block cells (`closedAssocMirror`, the `ω°` pieces) are in the part `Dictionary.ThreeBlock`, which imports this module.

The composite defs that contain no Σ (`k1Mirror`, `k14Mirror`, `w1Mirror`, `closeOpenMirror`, `strandShift*Mirror`, the
rebracketing cells, `closedAssocMirror`, `evalTailMirror`, `omegaTopTailMirror`, `omegaTopCloseMirror`,
`omegaBotRebracketFrontMirror`, `omegaBotRebracketBackMirror`) get the cast triple as wholes; those that contain Σ's
(`kappaMirror`, `innerOpenMirror`, `omegaTopOpenRestMirror`, `omegaTopOpenMirror`, `omegaBotOpenRestMirror`,
`omegaBotOpenMirror`, `omegaBotTailMirror`, `omegaBotCloseMirror`) are read cell by cell through their components.

Inputs: G1's kit (`Quasistrict`), the Tensorator normal forms (T2–T8; T6–T8 are hypotheses still being proved there), and
the landed `isCast_unitorsAgreeIso` (`SlotUnitForms.XiCoreK5bS2bR_UnitPsi`); this module imports only landed modules.
-/

universe w v u


open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### §1 Monoidal helpers: `υ_I`, the naturality of `R•`, Stay's `ρ` for `R•`, `𝟙 X ⊗ −` on cells, the weak
tensorator cells at a cast partner -/

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open BraidedMonoidalBicategory

namespace MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `L_I = R_I` as 1-cells (both `eqToHom` of `I ⊗ I = I`). -/
theorem lunit_unit_eq_runit_unit : lunit (unitObj B) = runit (unitObj B) := by
  rw [lunit_eqToHom, runit_eqToHom]

/-- `υ_I : L_I ≅ R_I` is a cast: `isCast_unitorsAgreeIso` of `SlotUnitForms.XiCoreK5bS2bR_UnitPsi` (landed with the rebr set), reused; its
rewrite rules, for the dictionary's leaves `k20°` and `closeOpenMirror`: -/
theorem unitorsAgreeIso_hom_eqToHom : (unitorsAgreeIso (B := B)).hom = eqToHom lunit_unit_eq_runit_unit :=
  isCast_unitorsAgreeIso.eq_of _
theorem unitorsAgreeIso_inv_eqToHom : (unitorsAgreeIso (B := B)).inv = eqToHom lunit_unit_eq_runit_unit.symm :=
  isCast_unitorsAgreeIso.inv.eq_of _

/-- The naturality 2-cell of `R•` at any 1-cell is a cast (GM2: `runitEquiv` is the identity adjoint equivalence
transported along `rightUnitSource_eq`). -/
theorem isCast_runitEquiv_inv_naturality {R R' : B} (E : R ⟶ R') :
    IsCastIso ((runitEquiv B).inv.naturality E) := by
  rw [MonoidalBicategory.runitEquiv_eq]
  exact ⟨_, Pseudofunctor.AdjEquiv.castId_inv_naturality_hom _ _⟩

/-- The landed casts reused here (the prune check of 2026-10-30 22:3xZ): `xqs_isCast_runitInvNaturality`, `xqs_isCast_tlComp₂₁`,
`xqs_isCast_middleTwoUnitorMirror` (`QuasistrictCastsG3`); `isCast_runitAssoc`, `isCast_runitInvTensor` (`BraidingNatRunitInv`);
`isCast_tlWhisk`, `isCast_tlComp₁₂`, `isCast_leftTwoUnitorAssocInv` (`SlotUnitForms.XiUnitLeafCasts`); `IsCastIso.tlComp₂₂`
(`NecklaceSigma.Erase`). The rewrite rules of
`runitInvTensor` (the cell (k4°)): -/
theorem runitInvTensor_hom_eqToHom (X Y : B) :
    (runitInvTensor X Y).hom = eqToHom (BraidedMonoidalBicategory.isCast_runitInvTensor X Y).choose :=
  (BraidedMonoidalBicategory.isCast_runitInvTensor X Y).eq_eqToHom
theorem runitInvTensor_inv_eqToHom (X Y : B) :
    (runitInvTensor X Y).inv = eqToHom (BraidedMonoidalBicategory.isCast_runitInvTensor X Y).choose.symm :=
  (BraidedMonoidalBicategory.isCast_runitInvTensor X Y).inv.eq_of _

/-- The C1 form of a cell under a strand: `tlComp₂₂ X h` is the tensorator casts around `𝟙 X ⊗ h`. -/
theorem tlComp₂₂_hom_eq_cast (X : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (h : a ≫ b ≅ a' ≫ b') :
    (tlComp₂₂ X h).hom =
      eqToHom (id_tensorHom_comp X a b).symm ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ h.hom) ≫
        eqToHom (id_tensorHom_comp X a' b') := by
  rw [tlComp₂₂, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    (isCast_tensorLeftComp X a b).eq_of (id_tensorHom_comp X a b).symm,
    (isCast_tensorLeftComp X a' b').inv.eq_of (id_tensorHom_comp X a' b')]
  rfl

/-- T6 at a cast middle argument: `tensorIdCompLeft f g h` with `g = eqToHom q` is a cast (its tensorator is cubical). -/
theorem isCast_tensorIdCompLeft_of_eq {X X' Y Y' Y'' : B} (f : X ⟶ X') {g : Y ⟶ Y'} (h : Y' ⟶ Y'') (q : Y = Y')
    (hg : g = eqToHom q) : IsCastIso (tensorIdCompLeft f g h) := by
  subst hg; subst q
  unfold tensorIdCompLeft
  exact (IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_snd (𝟙 X) f h)).symm.trans
    (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor f) (IsCastIso.refl _))

/-- T7 at a cast last argument: `compTensorRightId f g h` with `h = eqToHom q` is a cast. -/
theorem isCast_compTensorRightId_of_eq {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h : Y' ⟶ Y''} (q : Y' = Y'')
    (hh : h = eqToHom q) : IsCastIso (compTensorRightId f g h) := by
  subst hh; subst q
  unfold compTensorRightId
  exact (IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_fst g f (𝟙 X'))).symm.trans
    (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (IsCastIso.rightUnitor f))

/-- `𝟙 P ⊗ₘ a_{X,Y,Z}` is a cast 1-cell. -/
theorem id_tensorHom_assoc_eqToHom (P X Y Z : B) :
    𝟙 P ⊗ₘ assoc X Y Z = eqToHom (congrArg (P ⊗ ·) (tensorObj_assoc X Y Z)) := by
  rw [assoc_eqToHom, id_tensorHom_eqToHom]

end MonoidalBicategory

end Monoidal

/-! ### §2 The closure tactic -/

/-- Expand `≪⊗≫` and Mathlib's coherence isos, then close an `IsCastIso` goal by the cast closure: the rules given, G1's
kit, the Tensorator's casts (T2, T4, T5) and §1. -/
syntax "dict_closure" " [" Lean.Parser.Tactic.SolveByElim.arg,* "]" : tactic
macro_rules
  | `(tactic| dict_closure [$rules,*]) => `(tactic| (
      try simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
        BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.tensorRight_iso,
        BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
        BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, BicategoricalCoherence.assoc_iso,
        BicategoricalCoherence.assoc'_iso]
      apply_rules (transparency := .instances) (maxDepth := 4000) [$rules,*,
        Cattrace.MonoidalBicategory.isCast_unitorsAgreeIso, Cattrace.MonoidalBicategory.isCast_runitEquiv_inv_naturality,
        Cattrace.xqs_isCast_runitInvNaturality, Cattrace.BraidedMonoidalBicategory.isCast_runitInvTensor,
        Cattrace.BraidedMonoidalBicategory.isCast_runitAssoc, Cattrace.BraidedMonoidalBicategory.isCast_tlWhisk,
        Cattrace.IsCastIso.tlComp₂₂, Cattrace.BraidedMonoidalBicategory.isCast_tlComp₁₂,
        Cattrace.xqs_isCast_tlComp₂₁,
        Cattrace.MonoidalBicategory.isCast_blockUnitMerge, Cattrace.MonoidalBicategory.isCast_tensorIdCompRight,
        Cattrace.MonoidalBicategory.isCast_compTensorLeftId,
        Cattrace.MonoidalBicategory.isCast_assocUnit, Cattrace.MonoidalBicategory.isCast_assocCounit,
        Cattrace.MonoidalBicategory.isCast_lunitEquiv_unit, Cattrace.MonoidalBicategory.isCast_lunitEquiv_counit,
        Cattrace.MonoidalBicategory.isCast_runitEquiv_unit, Cattrace.MonoidalBicategory.isCast_runitEquiv_counit,
        Cattrace.MonoidalBicategory.isCast_assocNat, Cattrace.MonoidalBicategory.isCast_assocInvNat,
        Cattrace.MonoidalBicategory.isCast_lunitNat, Cattrace.MonoidalBicategory.isCast_runitNat,
        Cattrace.MonoidalBicategory.isCast_mapId, Cattrace.MonoidalBicategory.isCast_pentagonator,
        Cattrace.MonoidalBicategory.isCast_leftTwoUnitor, Cattrace.MonoidalBicategory.isCast_middleTwoUnitor,
        Cattrace.MonoidalBicategory.isCast_rightTwoUnitor, Cattrace.MonoidalBicategory.isCast_tensorLeftComp,
        Cattrace.MonoidalBicategory.isCast_tensorRightComp, Cattrace.MonoidalBicategory.isCast_tensorLeftComp₃,
        Cattrace.MonoidalBicategory.isCast_tensorRightComp₃, Cattrace.MonoidalBicategory.isCast_tensorIdLeft,
        Cattrace.MonoidalBicategory.isCast_tensorIdRight, Cattrace.MonoidalBicategory.isCast_pentRev,
        Cattrace.isCast_varSrcFirst, Cattrace.isCast_varTgtFirst,
        Cattrace.isCast_varSrcLast, Cattrace.isCast_varTgtLast,
        Cattrace.MonoidalBicategory.isCast_whiskerLeftEquivUnit, Cattrace.MonoidalBicategory.isCast_whiskerLeftEquivCounit,
        Cattrace.MonoidalBicategory.isCast_whiskerRightEquivUnit, Cattrace.MonoidalBicategory.isCast_whiskerRightEquivCounit,
        Cattrace.MonoidalBicategory.IsCastIso.tensor_map₂_prod, Cattrace.IsCastIso.eqToIso, Cattrace.IsCastIso.trans, Cattrace.IsCastIso.symm,
        Cattrace.IsCastIso.whiskerLeftIso, Cattrace.IsCastIso.whiskerRightIso, Cattrace.IsCastIso.associator,
        Cattrace.IsCastIso.leftUnitor, Cattrace.IsCastIso.rightUnitor, Cattrace.IsCastIso.refl]))

macro "dict_closure" : tactic => `(tactic| dict_closure [Cattrace.IsCastIso.refl])

/-- `dict_closure` with the braided kit (QS.2: `b_{(U,f)}`, `Σ` at identities) added; for sections with a braiding. -/
syntax "dict_closure_br" " [" Lean.Parser.Tactic.SolveByElim.arg,* "]" : tactic
macro_rules
  | `(tactic| dict_closure_br [$rules,*]) => `(tactic| dict_closure [$rules,*,
      Cattrace.BraidedMonoidalBicategory.isCast_braidNat_id_fst, Cattrace.BraidedMonoidalBicategory.isCast_braidNat_id_snd,
      Cattrace.BraidedMonoidalBicategory.isCast_blockInterchange_id_fst,
      Cattrace.BraidedMonoidalBicategory.isCast_blockInterchange_id_snd])
macro "dict_closure_br" : tactic => `(tactic| dict_closure_br [Cattrace.IsCastIso.refl])

/-- `dict_closure` restricted to the rules given plus the structural closure (no search over the whole kit): for the big
composites, whose cells are known. -/
syntax "dict_closure_only" " [" Lean.Parser.Tactic.SolveByElim.arg,* "]" : tactic
macro_rules
  | `(tactic| dict_closure_only [$rules,*]) => `(tactic| (
      try simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
        BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.tensorRight_iso,
        BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
        BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, BicategoricalCoherence.assoc_iso,
        BicategoricalCoherence.assoc'_iso]
      apply_rules (transparency := .instances) (maxDepth := 4000) [$rules,*,
        Cattrace.MonoidalBicategory.IsCastIso.tensor_map₂_prod, Cattrace.IsCastIso.eqToIso, Cattrace.IsCastIso.trans,
        Cattrace.IsCastIso.symm, Cattrace.IsCastIso.whiskerLeftIso, Cattrace.IsCastIso.whiskerRightIso,
        Cattrace.IsCastIso.associator, Cattrace.IsCastIso.leftUnitor, Cattrace.IsCastIso.rightUnitor, Cattrace.IsCastIso.refl]))

/-! ### §3 Braided helpers: `Σ` at a cast partner is a cast -/

section BraidedHelpers

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace BraidedMonoidalBicategory

theorem isCast_blockInterchange_of_eq_fst {X X' Y Y' : B} {f : X ⟶ X'} (g : Y ⟶ Y') (p : X = X') (hf : f = eqToHom p) :
    IsCastIso (blockInterchange f g) := by
  subst hf; exact isCast_blockInterchange_eqToHom_fst p g

/-- `Σ_{a, g}`, `Σ_{f, a}` at an associator are casts. -/
theorem isCast_blockInterchange_assoc_fst {Y Y' : B} (X₁ X₂ X₃ : B) (g : Y ⟶ Y') :
    IsCastIso (blockInterchange (assoc X₁ X₂ X₃) g) :=
  isCast_blockInterchange_of_eq_fst g _ (assoc_eqToHom X₁ X₂ X₃)
theorem isCast_blockInterchange_assoc_snd {X X' : B} (f : X ⟶ X') (Y₁ Y₂ Y₃ : B) :
    IsCastIso (blockInterchange f (assoc Y₁ Y₂ Y₃)) := by
  rw [assoc_eqToHom]; exact isCast_blockInterchange_eqToHom_snd f _

end BraidedMonoidalBicategory

end BraidedHelpers

/-! ### §4 The cells of `κ°` (`ShadowRearrangementUpper`): (k1°)–(k20°) -/

section Kappa

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace MonoidalBicategory

/-- (k15°) `pentagonInvPairMirror` is a cast. -/
theorem isCast_pentagonInvPairMirror (X Y Z W : B) : IsCastIso (pentagonInvPairMirror X Y Z W) := by
  unfold pentagonInvPairMirror; dict_closure_only [isCast_assocUnit, isCast_mapId, isCast_tensorLeftComp, isCast_pentRev]
theorem pentagonInvPairMirror_hom_eqToHom (X Y Z W : B) :
    (pentagonInvPairMirror X Y Z W).hom = eqToHom (isCast_pentagonInvPairMirror X Y Z W).choose :=
  (isCast_pentagonInvPairMirror X Y Z W).eq_eqToHom
theorem pentagonInvPairMirror_inv_eqToHom (X Y Z W : B) :
    (pentagonInvPairMirror X Y Z W).inv = eqToHom (isCast_pentagonInvPairMirror X Y Z W).choose.symm :=
  (isCast_pentagonInvPairMirror X Y Z W).inv.eq_of _

/-- (k17°) `leftTwoUnitorAssocInv` is a cast: `isCast_leftTwoUnitorAssocInv` of `XiUnitLeafCasts`; its rewrite rules: -/
theorem leftTwoUnitorAssocInv_hom_eqToHom (X Y : B) :
    (leftTwoUnitorAssocInv X Y).hom = eqToHom (isCast_leftTwoUnitorAssocInv X Y).choose :=
  (isCast_leftTwoUnitorAssocInv X Y).eq_eqToHom
theorem leftTwoUnitorAssocInv_inv_eqToHom (X Y : B) :
    (leftTwoUnitorAssocInv X Y).inv = eqToHom (isCast_leftTwoUnitorAssocInv X Y).choose.symm :=
  (isCast_leftTwoUnitorAssocInv X Y).inv.eq_of _

end MonoidalBicategory

namespace ShadowDatum

variable {R S : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) (N : S ⟶ R)

/-- (k1°): the regrouping of the box into its seven whiskered factors is a cast (`tensorLeftComp` chain). -/
theorem isCast_k1Mirror : IsCastIso (k1Mirror dR dS M N) := by unfold k1Mirror; dict_closure_only [isCast_tensorLeftComp]
theorem k1Mirror_hom_eqToHom : (k1Mirror dR dS M N).hom = eqToHom (isCast_k1Mirror dR dS M N).choose :=
  (isCast_k1Mirror dR dS M N).eq_eqToHom
theorem k1Mirror_inv_eqToHom : (k1Mirror dR dS M N).inv = eqToHom (isCast_k1Mirror dR dS M N).choose.symm :=
  (isCast_k1Mirror dR dS M N).inv.eq_of _

/-- (k2°) is `tlComp₂₂ R' (R•_M)`, a cast. -/
theorem k2Mirror_eq : k2Mirror dR M = tlComp₂₂ dR.dual ((runitEquiv B).inv.naturality M) := rfl
theorem isCast_k2Mirror : IsCastIso (k2Mirror dR M) := by
  unfold k2Mirror
  exact (isCast_tensorLeftComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (IsCastIso.refl _)
    (isCast_runitEquiv_inv_naturality M)).trans (isCast_tensorLeftComp _ _ _).symm)
theorem k2Mirror_hom_eqToHom : (k2Mirror dR M).hom = eqToHom (isCast_k2Mirror dR M).choose :=
  (isCast_k2Mirror dR M).eq_eqToHom
theorem k2Mirror_inv_eqToHom : (k2Mirror dR M).inv = eqToHom (isCast_k2Mirror dR M).choose.symm :=
  (isCast_k2Mirror dR M).inv.eq_of _

/-- (k3°) **is a Σ**: `Σ_{M, C'_S}⁻¹` under `𝟙 R' ⊗ −` — the engine's spelling (`top_box_top_src`'s interchanger). -/
theorem k3Mirror_eq_sigma : k3Mirror dR dS M = tlComp₂₂ dR.dual (blockInterchange M dS.coev).symm := rfl
/-- (k3°) in C1 form: casts around `𝟙 R' ⊗ Σ_{M, C'_S}⁻¹`. -/
theorem k3Mirror_hom_eq_sigma :
    (k3Mirror dR dS M).hom =
      eqToHom (id_tensorHom_comp dR.dual (M ⊗ₘ 𝟙 (unitObj B)) (𝟙 S ⊗ₘ dS.coev)).symm ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (blockInterchange M dS.coev).inv) ≫
        eqToHom (id_tensorHom_comp dR.dual (𝟙 R ⊗ₘ dS.coev) (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) := by
  rw [k3Mirror_eq_sigma, tlComp₂₂_hom_eq_cast]; rfl

/-- (k5°) `R•_{C'_R}` is a cast. -/
theorem isCast_k5Mirror : IsCastIso (k5Mirror dR) := isCast_runitEquiv_inv_naturality dR.coev
theorem k5Mirror_hom_eqToHom : (k5Mirror dR).hom = eqToHom (isCast_k5Mirror dR).choose := (isCast_k5Mirror dR).eq_eqToHom
theorem k5Mirror_inv_eqToHom : (k5Mirror dR).inv = eqToHom (isCast_k5Mirror dR).choose.symm :=
  (isCast_k5Mirror dR).inv.eq_of _

/-- (k6°) is a cast. -/
theorem isCast_k6Mirror : IsCastIso (k6Mirror dR dS) := by unfold k6Mirror; dict_closure
theorem k6Mirror_hom_eqToHom : (k6Mirror dR dS).hom = eqToHom (isCast_k6Mirror dR dS).choose :=
  (isCast_k6Mirror dR dS).eq_eqToHom
theorem k6Mirror_inv_eqToHom : (k6Mirror dR dS).inv = eqToHom (isCast_k6Mirror dR dS).choose.symm :=
  (isCast_k6Mirror dR dS).inv.eq_of _

/-- (k8°) is a cast. -/
theorem isCast_k8Mirror : IsCastIso (k8Mirror dR dS M) := by unfold k8Mirror; dict_closure
theorem k8Mirror_hom_eqToHom : (k8Mirror dR dS M).hom = eqToHom (isCast_k8Mirror dR dS M).choose :=
  (isCast_k8Mirror dR dS M).eq_eqToHom
theorem k8Mirror_inv_eqToHom : (k8Mirror dR dS M).inv = eqToHom (isCast_k8Mirror dR dS M).choose.symm :=
  (isCast_k8Mirror dR dS M).inv.eq_of _

/-- (k9°) is `tlComp₂₂ R' (L_N⁻¹)`, a cast. -/
theorem k9Mirror_eq : k9Mirror dR N = tlComp₂₂ dR.dual (lunitNat N).symm := rfl
theorem isCast_k9Mirror : IsCastIso (k9Mirror dR N) := by unfold k9Mirror; dict_closure
theorem k9Mirror_hom_eqToHom : (k9Mirror dR N).hom = eqToHom (isCast_k9Mirror dR N).choose :=
  (isCast_k9Mirror dR N).eq_eqToHom
theorem k9Mirror_inv_eqToHom : (k9Mirror dR N).inv = eqToHom (isCast_k9Mirror dR N).choose.symm :=
  (isCast_k9Mirror dR N).inv.eq_of _

/-- (k10°) **is a Σ**: `Σ_{E'_S, N}⁻¹` under `𝟙 R' ⊗ −` — the engine's `(sinkBottomPast E'_S N).symm`'s interchanger. -/
theorem k10Mirror_eq_sigma : k10Mirror dR dS N = tlComp₂₂ dR.dual (blockInterchange dS.ev N).symm := rfl
theorem k10Mirror_hom_eq_sigma :
    (k10Mirror dR dS N).hom =
      eqToHom (id_tensorHom_comp dR.dual (dS.ev ⊗ₘ 𝟙 S) (𝟙 (unitObj B) ⊗ₘ N)).symm ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (blockInterchange dS.ev N).inv) ≫
        eqToHom (id_tensorHom_comp dR.dual (𝟙 (S ⊗ dS.dual) ⊗ₘ N) (dS.ev ⊗ₘ 𝟙 R)) := by
  rw [k10Mirror_eq_sigma, tlComp₂₂_hom_eq_cast]; rfl

/-- (k11°) is a cast. -/
theorem isCast_k11Mirror : IsCastIso (k11Mirror dR dS N) := by unfold k11Mirror; dict_closure
theorem k11Mirror_hom_eqToHom : (k11Mirror dR dS N).hom = eqToHom (isCast_k11Mirror dR dS N).choose :=
  (isCast_k11Mirror dR dS N).eq_eqToHom
theorem k11Mirror_inv_eqToHom : (k11Mirror dR dS N).inv = eqToHom (isCast_k11Mirror dR dS N).choose.symm :=
  (isCast_k11Mirror dR dS N).inv.eq_of _

/-- (k12°) is a cast. -/
theorem isCast_k12Mirror : IsCastIso (k12Mirror dR dS N) := by unfold k12Mirror; dict_closure
theorem k12Mirror_hom_eqToHom : (k12Mirror dR dS N).hom = eqToHom (isCast_k12Mirror dR dS N).choose :=
  (isCast_k12Mirror dR dS N).eq_eqToHom
theorem k12Mirror_inv_eqToHom : (k12Mirror dR dS N).inv = eqToHom (isCast_k12Mirror dR dS N).choose.symm :=
  (isCast_k12Mirror dR dS N).inv.eq_of _

/-- (k14°) is a cast (QS.2: `b_{(U_{R'}, f)}` at an identity, with the tensorators). -/
theorem isCast_k14Mirror : IsCastIso (k14Mirror dR dS) := by
  unfold k14Mirror; dict_closure_only [isCast_tensorLeftComp₃, isCast_braidNat_id_fst, isCast_tensorRightComp₃]
theorem k14Mirror_hom_eqToHom : (k14Mirror dR dS).hom = eqToHom (isCast_k14Mirror dR dS).choose :=
  (isCast_k14Mirror dR dS).eq_eqToHom
theorem k14Mirror_inv_eqToHom : (k14Mirror dR dS).inv = eqToHom (isCast_k14Mirror dR dS).choose.symm :=
  (isCast_k14Mirror dR dS).inv.eq_of _

/-- (k16°) is a cast. -/
theorem isCast_k16Mirror : IsCastIso (k16Mirror dR dS) := by unfold k16Mirror; dict_closure
theorem k16Mirror_hom_eqToHom : (k16Mirror dR dS).hom = eqToHom (isCast_k16Mirror dR dS).choose :=
  (isCast_k16Mirror dR dS).eq_eqToHom
theorem k16Mirror_inv_eqToHom : (k16Mirror dR dS).inv = eqToHom (isCast_k16Mirror dR dS).choose.symm :=
  (isCast_k16Mirror dR dS).inv.eq_of _

/-- (k18°) `L_{E'_R}⁻¹` is a cast. -/
theorem isCast_k18Mirror : IsCastIso (k18Mirror dR) := (isCast_lunitNat dR.ev).symm
theorem k18Mirror_hom_eqToHom : (k18Mirror dR).hom = eqToHom (isCast_k18Mirror dR).choose :=
  (isCast_k18Mirror dR).eq_eqToHom
theorem k18Mirror_inv_eqToHom : (k18Mirror dR).inv = eqToHom (isCast_k18Mirror dR).choose.symm :=
  (isCast_k18Mirror dR).inv.eq_of _

end ShadowDatum

end Kappa

/-! ### §5 The cells of the inner opening and closing (`ShadowThreeBlockOpeningCellsUpper`) -/

section OpeningCells

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace ShadowDatum

section InnerOpen

variable {X Y Z : B} (dX : ShadowDatum .upper X) (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z)

/-- (w1°) is a cast. -/
theorem isCast_w1Mirror : IsCastIso (w1Mirror dX dY M N) := by unfold w1Mirror; dict_closure_only [isCast_tensorLeftComp]
theorem w1Mirror_hom_eqToHom : (w1Mirror dX dY M N).hom = eqToHom (isCast_w1Mirror dX dY M N).choose :=
  (isCast_w1Mirror dX dY M N).eq_eqToHom
theorem w1Mirror_inv_eqToHom : (w1Mirror dX dY M N).inv = eqToHom (isCast_w1Mirror dX dY M N).choose.symm :=
  (isCast_w1Mirror dX dY M N).inv.eq_of _

theorem w9Mirror_eq : w9Mirror dX N = tlComp₂₂ dX.dual (lunitNat N).symm := rfl
theorem isCast_w9Mirror : IsCastIso (w9Mirror dX N) := by unfold w9Mirror; dict_closure
theorem w9Mirror_hom_eqToHom : (w9Mirror dX N).hom = eqToHom (isCast_w9Mirror dX N).choose :=
  (isCast_w9Mirror dX N).eq_eqToHom
theorem w9Mirror_inv_eqToHom : (w9Mirror dX N).inv = eqToHom (isCast_w9Mirror dX N).choose.symm :=
  (isCast_w9Mirror dX N).inv.eq_of _

/-- (w10°) **is a Σ**: `Σ_{E'_Y, N}⁻¹` under `𝟙 X' ⊗ −`. -/
theorem w10Mirror_eq_sigma : w10Mirror dX dY N = tlComp₂₂ dX.dual (blockInterchange dY.ev N).symm := rfl
theorem w10Mirror_hom_eq_sigma :
    (w10Mirror dX dY N).hom =
      eqToHom (id_tensorHom_comp dX.dual (dY.ev ⊗ₘ 𝟙 Y) (𝟙 (unitObj B) ⊗ₘ N)).symm ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dX.dual) ×ₘ (blockInterchange dY.ev N).inv) ≫
        eqToHom (id_tensorHom_comp dX.dual (𝟙 (Y ⊗ dY.dual) ⊗ₘ N) (dY.ev ⊗ₘ 𝟙 Z)) := by
  rw [w10Mirror_eq_sigma, tlComp₂₂_hom_eq_cast]; rfl

theorem isCast_w11Mirror : IsCastIso (w11Mirror dX dY N) := by unfold w11Mirror; dict_closure
theorem w11Mirror_hom_eqToHom : (w11Mirror dX dY N).hom = eqToHom (isCast_w11Mirror dX dY N).choose :=
  (isCast_w11Mirror dX dY N).eq_eqToHom
theorem w11Mirror_inv_eqToHom : (w11Mirror dX dY N).inv = eqToHom (isCast_w11Mirror dX dY N).choose.symm :=
  (isCast_w11Mirror dX dY N).inv.eq_of _

theorem isCast_w12Mirror : IsCastIso (w12Mirror dX dY N) := by unfold w12Mirror; dict_closure
theorem w12Mirror_hom_eqToHom : (w12Mirror dX dY N).hom = eqToHom (isCast_w12Mirror dX dY N).choose :=
  (isCast_w12Mirror dX dY N).eq_eqToHom
theorem w12Mirror_inv_eqToHom : (w12Mirror dX dY N).inv = eqToHom (isCast_w12Mirror dX dY N).choose.symm :=
  (isCast_w12Mirror dX dY N).inv.eq_of _

end InnerOpen

section CloseOpen

variable {Y Z : B} (dZ : ShadowDatum .upper Z) (dY : ShadowDatum .upper Y)

/-- The closing `closeOpenMirror dZ dY` ((k14b°)–(k20°) at the evaluations) is a cast as a whole. -/
theorem isCast_closeOpenMirror : IsCastIso (closeOpenMirror dZ dY) := by
  unfold closeOpenMirror
  dict_closure_only [isCast_tensorRightComp₃, isCast_pentagonInvPairMirror, isCast_k16Mirror, isCast_leftTwoUnitorAssocInv,
    isCast_k18Mirror, isCast_blockUnitMerge, isCast_unitorsAgreeIso]
theorem closeOpenMirror_hom_eqToHom : (closeOpenMirror dZ dY).hom = eqToHom (isCast_closeOpenMirror dZ dY).choose :=
  (isCast_closeOpenMirror dZ dY).eq_eqToHom
theorem closeOpenMirror_inv_eqToHom : (closeOpenMirror dZ dY).inv = eqToHom (isCast_closeOpenMirror dZ dY).choose.symm :=
  (isCast_closeOpenMirror dZ dY).inv.eq_of _

end CloseOpen

section StrandShift

/-- The pseudonaturality of `P^{mir}` in its second strand (the engine's `sink_across 'bottomN'`) is a cast: QS.2 and the
associator-partner `Σ_{f, a}`. -/
theorem isCast_strandShiftSecondMirror (X X' Y Y' Z : B) (f : Z ⟶ Y) :
    IsCastIso (strandShiftSecondMirror X X' Y Y' Z f) := by
  unfold strandShiftSecondMirror
  have hσ := isCast_blockInterchange_assoc_snd f Y' X X'
  dict_closure_only [hσ, isCast_assocNat, isCast_braidNat_id_fst, isCast_tensorIdRight, isCast_assocInvNat]
theorem strandShiftSecondMirror_hom_eqToHom (X X' Y Y' Z : B) (f : Z ⟶ Y) :
    (strandShiftSecondMirror X X' Y Y' Z f).hom = eqToHom (isCast_strandShiftSecondMirror X X' Y Y' Z f).choose :=
  (isCast_strandShiftSecondMirror X X' Y Y' Z f).eq_eqToHom
theorem strandShiftSecondMirror_inv_eqToHom (X X' Y Y' Z : B) (f : Z ⟶ Y) :
    (strandShiftSecondMirror X X' Y Y' Z f).inv = eqToHom (isCast_strandShiftSecondMirror X X' Y Y' Z f).choose.symm :=
  (isCast_strandShiftSecondMirror X X' Y Y' Z f).inv.eq_of _

/-- The pseudonaturality of `P^{mir}` in its first strand (the engine's `sink_across 'mid'`) is a cast. -/
theorem isCast_strandShiftFirstMirror (X X' Y Y' Z : B) (f : Z ⟶ X) :
    IsCastIso (strandShiftFirstMirror X X' Y Y' Z f) := by
  unfold strandShiftFirstMirror
  dict_closure_only [isCast_tensorIdLeft, isCast_assocNat, isCast_braidNat_id_fst, isCast_tensorLeftComp, isCast_assocInvNat]
theorem strandShiftFirstMirror_hom_eqToHom (X X' Y Y' Z : B) (f : Z ⟶ X) :
    (strandShiftFirstMirror X X' Y Y' Z f).hom = eqToHom (isCast_strandShiftFirstMirror X X' Y Y' Z f).choose :=
  (isCast_strandShiftFirstMirror X X' Y Y' Z f).eq_eqToHom
theorem strandShiftFirstMirror_inv_eqToHom (X X' Y Y' Z : B) (f : Z ⟶ X) :
    (strandShiftFirstMirror X X' Y Y' Z f).inv = eqToHom (isCast_strandShiftFirstMirror X X' Y Y' Z f).choose.symm :=
  (isCast_strandShiftFirstMirror X X' Y Y' Z f).inv.eq_of _

end StrandShift

end ShadowDatum

end OpeningCells

/-! ### §6 The rebracketing cells (`ShadowThreeBlockRebracketUpper`): all casts -/

section Rebracket

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open BraidedMonoidalBicategory

namespace MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem isCast_pentVar₁Mirror (X Y Z W : B) : IsCastIso (pentVar₁Mirror X Y Z W) := by
  unfold pentVar₁Mirror
  dict_closure_only [isCast_varSrcLast, isCast_varTgtFirst, isCast_assocCounit, isCast_whiskerLeftEquivUnit, isCast_assocUnit, isCast_pentRev]
theorem isCast_pentVar₂Mirror (X Y Z W : B) : IsCastIso (pentVar₂Mirror X Y Z W) := by
  unfold pentVar₂Mirror
  dict_closure_only [isCast_varTgtLast, isCast_varSrcFirst, isCast_whiskerRightEquivCounit, isCast_assocCounit, isCast_assocUnit, isCast_pentRev]
theorem isCast_pentShiftLeft (X Y Z W : B) : IsCastIso (pentShiftLeft X Y Z W) := by
  unfold pentShiftLeft; dict_closure_only [isCast_assocCounit, isCast_pentVar₂Mirror]
theorem isCast_runitInvNatRunitInv : IsCastIso (runitInvNatRunitInv (B := B)) :=
  isCast_runitEquiv_inv_naturality _
theorem isCast_runitInvUnitSplit : IsCastIso (runitInvUnitSplit (B := B)) := by
  unfold runitInvUnitSplit; dict_closure_only [BraidedMonoidalBicategory.isCast_runitInvTensor, isCast_runitInvNatRunitInv]
theorem isCast_runitUnitMerge : IsCastIso (runitUnitMerge (B := B)) := by
  unfold runitUnitMerge; dict_closure_only [isCast_unitorsAgreeIso, Cattrace.xqs_isCast_middleTwoUnitorMirror]
theorem isCast_rebracketPreMirror (x p t s v : B) : IsCastIso (rebracketPreMirror x p t s v) := by
  unfold rebracketPreMirror; dict_closure_only [isCast_tensorIdLeft, isCast_assocNat, isCast_pentagonator, isCast_tensorLeftComp]
theorem isCast_chiSimpMirror (v r q p t : B) : IsCastIso (chiSimpMirror v r q p t) := by
  unfold chiSimpMirror
  dict_closure_only [isCast_tensorLeftComp₃, isCast_pentShiftLeft, isCast_assocInvNat, isCast_tensorIdLeft, isCast_pentVar₁Mirror, isCast_assocUnit]
theorem isCast_cancelInnerMirror (v x p t s : B) : IsCastIso (cancelInnerMirror v x p t s) := by
  unfold cancelInnerMirror; dict_closure_only [isCast_tensorLeftComp, isCast_tensorRightComp, isCast_assocUnit, isCast_mapId]
theorem isCast_rebracketPostAMirror (v r q p t s : B) : IsCastIso (rebracketPostAMirror v r q p t s) := by
  unfold rebracketPostAMirror
  dict_closure_only [isCast_tensorRightComp, isCast_tensorIdLeft, isCast_assocInvNat, isCast_pentRev, isCast_tensorLeftComp₃, isCast_chiSimpMirror,
    isCast_tensorLeftComp]
theorem isCast_rebracketPostBMirror (v r q p t s : B) : IsCastIso (rebracketPostBMirror v r q p t s) := by
  unfold rebracketPostBMirror
  dict_closure_only [isCast_assocNat, isCast_cancelInnerMirror, isCast_pentagonator, isCast_tensorIdLeft, isCast_assocInvNat, isCast_pentVar₂Mirror,
    isCast_tensorRightComp₃]

theorem pentVar₁Mirror_hom_eqToHom (X Y Z W : B) :
    (pentVar₁Mirror X Y Z W).hom = eqToHom (isCast_pentVar₁Mirror X Y Z W).choose :=
  (isCast_pentVar₁Mirror X Y Z W).eq_eqToHom
theorem pentVar₂Mirror_hom_eqToHom (X Y Z W : B) :
    (pentVar₂Mirror X Y Z W).hom = eqToHom (isCast_pentVar₂Mirror X Y Z W).choose :=
  (isCast_pentVar₂Mirror X Y Z W).eq_eqToHom
theorem pentShiftLeft_hom_eqToHom (X Y Z W : B) :
    (pentShiftLeft X Y Z W).hom = eqToHom (isCast_pentShiftLeft X Y Z W).choose :=
  (isCast_pentShiftLeft X Y Z W).eq_eqToHom
theorem middleTwoUnitorMirror_hom_eqToHom (X Y : B) :
    (middleTwoUnitorMirror X Y).hom = eqToHom (Cattrace.xqs_isCast_middleTwoUnitorMirror X Y).choose :=
  (Cattrace.xqs_isCast_middleTwoUnitorMirror X Y).eq_eqToHom
theorem runitInvNatRunitInv_hom_eqToHom :
    (runitInvNatRunitInv (B := B)).hom = eqToHom isCast_runitInvNatRunitInv.choose :=
  isCast_runitInvNatRunitInv.eq_eqToHom
theorem runitInvUnitSplit_hom_eqToHom : (runitInvUnitSplit (B := B)).hom = eqToHom isCast_runitInvUnitSplit.choose :=
  isCast_runitInvUnitSplit.eq_eqToHom
theorem runitUnitMerge_hom_eqToHom : (runitUnitMerge (B := B)).hom = eqToHom isCast_runitUnitMerge.choose :=
  isCast_runitUnitMerge.eq_eqToHom
theorem rebracketPreMirror_hom_eqToHom (x p t s v : B) :
    (rebracketPreMirror x p t s v).hom = eqToHom (isCast_rebracketPreMirror x p t s v).choose :=
  (isCast_rebracketPreMirror x p t s v).eq_eqToHom
theorem chiSimpMirror_hom_eqToHom (v r q p t : B) :
    (chiSimpMirror v r q p t).hom = eqToHom (isCast_chiSimpMirror v r q p t).choose :=
  (isCast_chiSimpMirror v r q p t).eq_eqToHom
theorem cancelInnerMirror_hom_eqToHom (v x p t s : B) :
    (cancelInnerMirror v x p t s).hom = eqToHom (isCast_cancelInnerMirror v x p t s).choose :=
  (isCast_cancelInnerMirror v x p t s).eq_eqToHom
theorem rebracketPostAMirror_hom_eqToHom (v r q p t s : B) :
    (rebracketPostAMirror v r q p t s).hom = eqToHom (isCast_rebracketPostAMirror v r q p t s).choose :=
  (isCast_rebracketPostAMirror v r q p t s).eq_eqToHom
theorem rebracketPostBMirror_hom_eqToHom (v r q p t s : B) :
    (rebracketPostBMirror v r q p t s).hom = eqToHom (isCast_rebracketPostBMirror v r q p t s).choose :=
  (isCast_rebracketPostBMirror v r q p t s).eq_eqToHom

end MonoidalBicategory

end Rebracket

end Cattrace
