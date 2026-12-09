import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3

/-! # `XiUnitLeafCasts`: the cast lemmas the four unit leaves need beyond G1's kit (T25 and the leaf-specific derived casts)

G2 unit-leaves hand, 2026-10-30 (`lean/.sandbox/G2/quasistrict/unitleaves/`; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts`,
landed right after G1's quasistrict set and `Cattrace.Bicategory.Monoidal.Quasistrict`). Under the quasistrict ruling (`SETUP.md`, `coord/changes/quasistrict.md`)
every trivialized structure cell is a cast (`IsCastIso`, G1's kit); this module adds, with the names G1 struck from its wave 2 (lead G2 / lead G1, 19:10Z):
* T25: `isCast_hexRVar₁`, `isCast_hexSVar₁`, `isCast_hexSVarLast` — the hexagon variants `R̂`, `Ŝ`, `S''₁` (Braided.lean) are casts: mates of the cast
  hexagons along the cast units/counits of `a`, glued by `≪⊗≫` (its coherence iso a cast in the strict `B`: `xiu_cast_coh`);
* the whiskers of NecklaceMoves not in G3's module (`tlWhisk`, `trWhisk`, `tlComp₁₂`, `trComp₁₂`) and the two 2-unitor variants solved along `a`
  (`leftTwoUnitorAssocInv`, `rightTwoUnitorAssocInv`) are casts.
Not here (G1's kit): `isCast_var*`, `isCast_fullMate`, `isCast_compUnit₂`, `isCast_whisker*EquivUnit/Counit`, `IsCastIso.tensor_map₂_prod`; not here
(G3's `Cattrace.Bicategory.Monoidal.QuasistrictCastsG3`, imported, `xqs_` names): `tlComp₂₁`, `trComp₂₁`, `middleTwoUnitorMirror/Rev/Rev'`,
`Swallowtail.lunitAssocInv`, `lunitInvTensor`, `lunitInvTensor'`, `runitInvOfTensor`, `leftCancelIso`, `lunitInvNaturality`, `runitInvNaturality`; not here
(the erasenat hand's `XiUnitCastTools`): `isCast_braidUnitUIso`, `isCast_braidUnitZetaIso`, `isCast_braidUnitInvU`, `isCast_braidUnitInvZeta`.
Strictness is activated per module by `attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid` (G1 §6.3 item 1). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Part 1: closure over the library's whiskers and mates -/

theorem isCast_tlWhisk (X : B) {Y Z : B} {a b : Y ⟶ Z} {h : a ≅ b} (hh : IsCastIso h) : IsCastIso (tlWhisk X h) := by
  unfold tlWhisk
  exact IsCastIso.tensor_map₂_prod (IsCastIso.refl _) hh

theorem isCast_trWhisk {Y Z : B} {a b : Y ⟶ Z} {h : a ≅ b} (hh : IsCastIso h) (W : B) : IsCastIso (trWhisk h W) := by
  unfold trWhisk
  exact IsCastIso.tensor_map₂_prod hh (IsCastIso.refl _)

theorem isCast_tlComp₁₂ (X : B) {Y Z' W : B} {a : Y ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} {h : a ≅ a' ≫ b'} (hh : IsCastIso h) :
    IsCastIso (tlComp₁₂ X h) := by
  unfold tlComp₁₂
  exact (isCast_tlWhisk X hh).trans (isCast_tensorLeftComp X _ _).symm

theorem isCast_trComp₁₂ {Y Z' V : B} {a : Y ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} {h : a ≅ a' ≫ b'} (hh : IsCastIso h) (W : B) :
    IsCastIso (trComp₁₂ h W) := by
  unfold trComp₁₂
  exact (isCast_trWhisk hh W).trans (isCast_tensorRightComp _ _ W).symm

theorem isCast_leftTwoUnitorAssocInv (X Y : B) : IsCastIso (leftTwoUnitorAssocInv X Y) := by
  unfold leftTwoUnitorAssocInv
  exact (IsCastIso.whiskerLeftIso _ (isCast_leftTwoUnitor X Y)).trans ((IsCastIso.associator _ _ _).symm.trans
    ((IsCastIso.whiskerRightIso (isCast_assocCounit _ X Y) _).trans (IsCastIso.leftUnitor _)))

theorem isCast_rightTwoUnitorAssocInv (X Y : B) : IsCastIso (rightTwoUnitorAssocInv X Y) := by
  unfold rightTwoUnitorAssocInv
  exact isCast_varTgtFirst (isCast_assocCounit X Y _) (isCast_rightTwoUnitor X Y)


/-- Coherence isomorphisms `⊗𝟙` of a `≪⊗≫` chain are casts in the strict `B`: expand Mathlib's instance isos and close by the closure lemmas. -/
macro "xiu_cast_coh" : tactic => `(tactic| (
  try simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso]
  apply_rules (maxDepth := 40) [IsCastIso.trans, IsCastIso.symm, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso, IsCastIso.associator,
    IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.refl]))

/-! ### Part 1b: T25 — the hexagon variants `R̂ = hexRVar₁`, `Ŝ = hexSVar₁` are casts -/

theorem isCast_hexRVar₁ (X Y Z : B) : IsCastIso (hexRVar₁ X Y Z) := by
  unfold hexRVar₁
  exact IsCastIso.bicategoricalIsoComp
    (isCast_varSrcLast (isCast_assocUnit Y Z X) (isCast_varSrcFirst (isCast_assocCounit X Y Z) (isCast_hexR X Y Z)))
    (by xiu_cast_coh) (IsCastIso.refl _)

theorem isCast_hexSVarLast (X Y Z : B) : IsCastIso (hexSVarLast X Y Z) := by
  unfold hexSVarLast
  exact IsCastIso.bicategoricalIsoComp
    (isCast_varSrcLast (isCast_assocCounit Z X Y).symm ((IsCastIso.associator _ _ _).trans (isCast_hexS X Y Z)))
    (by xiu_cast_coh) (IsCastIso.refl _)

theorem isCast_hexSVar₁ (X Y Z : B) : IsCastIso (hexSVar₁ X Y Z) := by
  unfold hexSVar₁
  exact IsCastIso.bicategoricalIsoComp (isCast_varSrcLast (isCast_assocCounit Z X Y).symm (isCast_hexSVarFirst X Y Z))
    (by xiu_cast_coh) (IsCastIso.refl _)

end BraidedMonoidalBicategory

end Cattrace
