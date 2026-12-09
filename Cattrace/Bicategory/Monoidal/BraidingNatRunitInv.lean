import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools

/-!
# The pseudonaturality of the braiding at the inverse right unitor: `b_{(U_Y, R•_X)}` through `ζ•_Y`

DAG node `lem_braiding_naturality_runit_inv`, the right-unitor sibling of `lem_braiding_naturality_lunit_inv` (and the
inverse-unitor, second-slot sibling of `lem_braiding_naturality_runit`). Let `B` be a braided monoidal bicategory
(`BraidedMonoidalBicategoryHexStruct`: the structure with the hexagon modifications; no axiom is used). The
pseudonaturality 2-cell of the braiding `b_{Y,−}` at the adjoint inverse of the right unitor `R•_X : X → X ⊗ I`,
`braidNat (𝟙 Y) (runitInv X) : (U_Y ⊗ R•_X) ⊙ b_{Y,X⊗I} ≅ b_{Y,X} ⊙ (R•_X ⊗ U_Y)`, equals `braidNatRunitInvSplit Y X`: Stay's `ρ`
for `R•` (`runitInvTensor Y X : U_Y ⊗ R•_X ≅ R•_{Y⊗X} ⊙ a_{Y,X,I}`), the unit of `a_{X,I,Y}` inserted after the crossing, the
hexagon `R(Y,X,I)` (`hexR Y X I`, splitting the crossing of `Y` under `X ⊗ I` into the crossings under `X` and under `I`), the
naturality of `R•` at `b_{Y,X}` (`runitInvNaturality (braid Y X)`, backwards), `runitInvTensor X Y⁻¹`, `U_X ⊗ ζ•_Y`
(`tlComp₂₁ X (braidUnitInvZeta Y)`: `R•_Y ⊙ b_{Y,I} ≅ L•_Y`, the unit crossing trivialised) and Stay's `μ` for `R•` backwards
(`middleTwoUnitorRev X Y : R•_X ⊗ U_Y ≅ (U_X ⊗ L•_Y) ⊙ a•_{X,I,Y}`). Consumer: `braidCreationPass_eq`
(`Cattrace.Bicategory.Monoidal.BraidCreationPass`, node `lem_right_composite_opening_braid_cancellation`): the generator's
route there crosses the creation `R•_X ⊙ (U_X ⊗ E)` by one `braidNat` and the route of `κ°`/`conn'` by the hexagon `R` at
`(Y, X, Y ⊗ X)`; after the composition axiom of `b` and the modification axiom of `R` at `(U_Y, U_X, E)`, this statement is
what is left of the comparison.

**Proof (the cast computation under the quasistrict fields, ruling of 2026-10-30).** Both sides are invertible 2-cells
`(U_Y ⊗ R•_X) ⊙ b_{Y,X⊗I} ⇒ b_{Y,X} ⊙ (R•_X ⊗ U_Y)` of `B(Y ⊗ X, (X ⊗ I) ⊗ Y)`, and both are casts (`IsCastIso`, the tool module
`Quasistrict`). Left: `R•_X` is the cast `eqToHom` of `X = X ⊗ I` (`runitInv_eqToHom`, GM2), so `b_{(U_Y, R•_X)}` is a cast by (QS.2)
at a cast 1-cell (`isCast_braidNat_eqToHom_snd`). Right: every factor of `braidNatRunitInvSplit Y X` is a cast — `ρ` for `R•`
(`isCast_runitInvTensor`, below, through the swallowtail cell `isCast_runitAssoc`), the unit of `a` (`isCast_assocUnit`, GM2), the
hexagon `R(Y,X,I)` (`isCast_hexR`, QS.1), the naturality of `R•` (G3's `xqs_isCast_runitInvNaturality`), `U_X ⊗ ζ•_Y`
(G3's `xqs_isCast_tlComp₂₁` of G2's `isCast_braidUnitInvZeta`, CSS.2(a)), `μ` for `R•` (G3's `xqs_isCast_middleTwoUnitorRev`), and the
coherence isomorphisms of the `≪⊗≫`s are associators and unitors of the strict `B` (GM1); casts are closed under whiskering,
composition and inverse. Two parallel cast isomorphisms are equal (`IsCastIso.ext`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
open scoped Cattrace.Quasistrict

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

noncomputable section

/-- `b_{(U_Y, R•_X)}` written through the unit: `ρ` for `R•` turns `U_Y ⊗ R•_X` into `R•_{Y⊗X} ⊙ a_{Y,X,I}`; the unit of
`a_{X,I,Y}` inserts `a_{X,I,Y} ⊙ a•_{X,I,Y}` after the crossing; the hexagon `R(Y,X,I)` splits the crossing of `Y` under `X ⊗ I`
into `(b_{Y,X} ⊗ U_I) ⊙ a_{X,Y,I} ⊙ (U_X ⊗ b_{Y,I})`; `R•` passes `b_{Y,X}` by its naturality; `ρ⁻¹` for `R•` merges
`R•_{X⊗Y} ⊙ a_{X,Y,I}` into `U_X ⊗ R•_Y`; `U_X ⊗ ζ•_Y` turns `(U_X ⊗ R•_Y) ⊙ (U_X ⊗ b_{Y,I})` into `U_X ⊗ L•_Y`; `μ⁻¹` for `R•`
merges `(U_X ⊗ L•_Y) ⊙ a•_{X,I,Y}` into `R•_X ⊗ U_Y`. Bookkeeping only. -/
def braidNatRunitInvSplit (Y X : B) :
    (𝟙 Y ⊗ₘ runitInv X) ≫ braid Y (X ⊗ unitObj B) ≅ braid Y X ≫ (runitInv X ⊗ₘ 𝟙 Y) :=
  whiskerRightIso (runitInvTensor Y X) (braid Y (X ⊗ unitObj B)) ≪⊗≫
    whiskerLeftIso (runitInv (Y ⊗ X) ≫ assoc Y X (unitObj B) ≫ braid Y (X ⊗ unitObj B))
      (assocUnit X (unitObj B) Y) ≪⊗≫
    whiskerLeftIso (runitInv (Y ⊗ X))
      (whiskerRightIso (hexR Y X (unitObj B)) (assocInv X (unitObj B) Y)) ≪⊗≫
    whiskerRightIso (runitInvNaturality (braid Y X)).symm
      (assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ assocInv X (unitObj B) Y) ≪⊗≫
    whiskerLeftIso (braid Y X)
      (whiskerRightIso (runitInvTensor X Y).symm ((𝟙 X ⊗ₘ braid Y (unitObj B)) ≫ assocInv X (unitObj B) Y)) ≪⊗≫
    whiskerLeftIso (braid Y X)
      (whiskerRightIso (tlComp₂₁ X (braidUnitInvZeta Y)) (assocInv X (unitObj B) Y)) ≪⊗≫
    whiskerLeftIso (braid Y X) (middleTwoUnitorRev X Y).symm

section Casts
/-! The cast lemmas the split needs that neither the tool module `Quasistrict` nor G3's `QuasistrictCastsG3` nor G2's `XiUnitCastTools`
state (quasistrict ruling of 2026-10-30, `coord/changes/quasistrict.md` §3, §9.2 A.3): the swallowtail cell `runitAssoc` and Stay's `ρ`
for `R•` (`runitInvTensor`). The other cells of the split are theirs: `xqs_isCast_runitInvNaturality`, `xqs_isCast_tlComp₂₁`,
`xqs_isCast_middleTwoUnitorRev` (G3), `isCast_braidUnitInvZeta` (G2). -/

/-- The swallowtail cell `runitAssoc X Y` is a cast: `ρ_{X,Y}`, the tensorator `tensorLeftComp`, `⊗` of the unit of `R`, the unit
constraint and the right unitor of `B` are casts (GM1-GM3). -/
theorem isCast_runitAssoc (X Y : B) : IsCastIso (Swallowtail.runitAssoc X Y) := by
  unfold Swallowtail.runitAssoc
  refine IsCastIso.trans (IsCastIso.whiskerRightIso (isCast_rightTwoUnitor X Y) _) ?_
  refine IsCastIso.trans (IsCastIso.associator _ _ _) ?_
  refine IsCastIso.trans (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftComp X _ _)) ?_
  refine IsCastIso.trans (IsCastIso.whiskerLeftIso _
    (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (isCast_runitEquiv_unit Y).symm)) ?_
  exact IsCastIso.trans (IsCastIso.whiskerLeftIso _ (isCast_mapId _)) (IsCastIso.rightUnitor _)

/-- Stay's `ρ` for `R•`, `runitInvTensor X Y : U_X ⊗ R•_Y ≅ R•_{X⊗Y} ⊙ a_{X,Y,I}`, is a cast: the counit of `R` and `runitAssoc` are. -/
theorem isCast_runitInvTensor (X Y : B) : IsCastIso (runitInvTensor X Y) := by
  unfold runitInvTensor
  refine IsCastIso.trans (IsCastIso.leftUnitor _).symm ?_
  refine IsCastIso.trans (IsCastIso.whiskerRightIso (isCast_runitEquiv_counit _).symm _) ?_
  exact IsCastIso.trans (IsCastIso.associator _ _ _) (IsCastIso.whiskerLeftIso _ (isCast_runitAssoc X Y))

/-- The coherence isomorphism of a `≪⊗≫` is a cast: Mathlib's instance isos are associators, unitors and whiskerings. -/
macro "braidNatRunitInv_coh" : tactic => `(tactic| (
  try simp only [BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso]
  apply_rules (maxDepth := 40) [IsCastIso.trans, IsCastIso.symm, IsCastIso.whiskerLeftIso, IsCastIso.whiskerRightIso,
    IsCastIso.associator, IsCastIso.leftUnitor, IsCastIso.rightUnitor, IsCastIso.refl]))

end Casts

/-- **The pseudonaturality of the braiding at the inverse right unitor** (DAG node `lem_braiding_naturality_runit_inv`;
the right-unitor sibling of `lem_braiding_naturality_lunit_inv`): `b_{(U_Y, R•_X)}` is the unit cell `ζ•_Y` through the
hexagon `R(Y,X,I)` at the unit, as written out in `braidNatRunitInvSplit Y X`. Consumer: `braidCreationPass_eq` (the unit
part of `lem_right_composite_opening_braid_cancellation`). Proof: the cast computation of the module docstring — `R•_X` is an `eqToHom` (GM2), so the left side is a cast by (QS.2) at a cast
1-cell, and every factor of `braidNatRunitInvSplit Y X` is a cast by the GM/QS/CSS.2(a) rows and the cast tools of
`Quasistrict`, `QuasistrictCastsG3` and `XiUnitCastTools`; parallel cast isomorphisms agree (`IsCastIso.ext`). -/
theorem braidNat_runitInv (Y X : B) : braidNat (𝟙 Y) (runitInv X) = braidNatRunitInvSplit Y X := by
  have h₁ : IsCastIso (braidNat (𝟙 Y) (runitInv X)) := by
    rw [runitInv_eqToHom]; exact isCast_braidNat_eqToHom_snd _
  have h₂ : IsCastIso (braidNatRunitInvSplit Y X) := by
    unfold braidNatRunitInvSplit
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (isCast_runitInvTensor Y X) _)
      (by braidNatRunitInv_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_assocUnit _ _ _))
      (by braidNatRunitInv_coh) ?_
    refine IsCastIso.bicategoricalIsoComp
      (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_hexR _ _ _) _)) (by braidNatRunitInv_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_runitInvNaturality _).symm _)
      (by braidNatRunitInv_coh) ?_
    refine IsCastIso.bicategoricalIsoComp
      (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_runitInvTensor X Y).symm _))
      (by braidNatRunitInv_coh) ?_
    refine IsCastIso.bicategoricalIsoComp
      (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (xqs_isCast_tlComp₂₁ X (isCast_braidUnitInvZeta Y)) _))
      (by braidNatRunitInv_coh) ?_
    exact IsCastIso.whiskerLeftIso _ (xqs_isCast_middleTwoUnitorRev X Y).symm
  exact IsCastIso.ext h₁ h₂

end

end Cattrace.BraidedMonoidalBicategory
