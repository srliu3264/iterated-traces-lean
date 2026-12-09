import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts

/-!
# The pseudonaturality of the braiding at the left unitor in the first slot: `b_{(L_Z, U_W)}` through `u_W`

DAG node `lem_braiding_naturality_lunit_first`, the fourth unitor slot of the family `lem_braiding_naturality_runit`
(`braidNat (runit X) (𝟙 Z)`), `lem_braiding_naturality_lunit` (`braidNat (𝟙 Z) (lunit T)`), `lem_braiding_naturality_lunit_inv`,
`lem_braiding_naturality_runit_inv`, and a sibling of `lem_braiding_unit_2cells_agree`. Let `B` be a braided monoidal bicategory
(`BraidedMonoidalBicategoryHexStruct`; no axiom is used). The pseudonaturality 2-cell of the braiding `b_{−,W}` at the left unitor
`L_Z : I ⊗ Z → Z` in the FIRST slot, `braidNat (lunit Z) (𝟙 W) : (L_Z ⊗ U_W) ⊙ b_{Z,W} ≅ b_{I⊗Z,W} ⊙ (U_W ⊗ L_Z)`, equals
`braidNatLunitFirstSplit Z W`: Stay's `λ_{Z,W}` (`leftTwoUnitor Z W : L_Z ⊗ U_W ≅ a_{I,Z,W} ⊙ L_{Z⊗W}`), the pseudonaturality of `L` at
`b_{Z,W}` (`(lunitNat (braid Z W)).symm`), `λ'_{W,Z}⁻¹` (`(leftTwoUnitorAssocInv W Z).symm : L_{W⊗Z} ≅ a•_{I,W,Z} ⊙ (L_W ⊗ U_Z)`),
`u_W⁻¹ ⊗ U_Z` (`trComp₁₂ (braidUnitUIso W).symm Z`, splitting `L_W` into `b_{I,W} ⊙ R_W`), `μ_{W,Z}` (`middleTwoUnitor W Z : R_W ⊗ U_Z ≅
a_{W,I,Z} ⊙ (U_W ⊗ L_Z)`) and the hexagon `Ŝ(I,Z,W)⁻¹` (`(hexSVar₁ (unitObj B) Z W).symm`), merging
`a_{I,Z,W} ⊙ (U_I ⊗ b_{Z,W}) ⊙ a•_{I,W,Z} ⊙ (b_{I,W} ⊗ U_Z) ⊙ a_{W,I,Z}` into `b_{I⊗Z,W}` — letter for letter the mirror of
`braidNatRunitSplit X Z` (`μ`, `U_X ⊗ u⁻¹`, `ρ'⁻¹`, `R_{b}⁻¹`, `ρ`, `Ŝ(X,I,Z)⁻¹`) with the two tensor slots exchanged. Consumer: the s1 identity
of the left Ξ (`xcLS1_id`, XiCoreL_S1Id): the fired side of the Z-brick lemma `xcLS1_id_sinkAcrossZ_split` (XiCoreL_S1Id_BricksZ) is the
degenerate split `hexSVar₁ (unitObj B) Z W` of `b_{I⊗Z,W}` behind `b`'s naturality at `L•_Z`, and in the transport ladder of stage B it must
cancel against the `u_W` inside the re-emission slide `sinkSlideUp F W` of the absorbed crossing `⟦u ▷ W⟧`; only this statement relates
the `L_Z`-letter to the engine's `u_W`, `λ_{Z,W}`, `λ'_{W,Z}`, `μ_{W,Z}`, `L_{b_{Z,W}}` and `Ŝ(I,Z,W)`.

**Source (Gurski's Corollary 26).** No document states the lemma. Ground of truth: Gurski 2011, Theorem 25 and Corollary 26
(`literature/gurski-loop-spaces-coherence/src/advbmb2rev.tex` lines 1521-1540, labels `cohbmb2`, `uniqueiso2`): in the free braided
monoidal bicategory `F_br(S)` on a set `S` there is at most one isomorphism between any pair of parallel 1-cells (node
`gurski_cor_unique_iso_free_braided`). Stay's definition has no unit axiom for the braiding; the unit cells `u`, `ζ` are derived
(`lem_braiding_unit`, `lem_braiding_unit_modifications`).

**Reduction (the `sorry`), as for `braidNat_runit`.** Both sides are invertible 2-cells `(L_Z ⊗ U_W) ⊙ b_{Z,W} ⇒ b_{I⊗Z,W} ⊙ (U_W ⊗ L_Z)`
of `B((I ⊗ Z) ⊗ W, W ⊗ Z)` built from constraint cells (the pseudonaturality 2-cells of `b` and `L`, the hexagon `S`, the unit cell `u` with
the units and counits of `a, L, R, b` it is made of, the 2-unitors, the compositor and unit constraint of `⊗`, the associators and unitors
of the bicategory), between the same parallel 1-cells, with the same underlying braid (one crossing of `Z` under `W`; the unit strand
crosses nothing). Formed in the free braided monoidal bicategory `F_br({Z, W})` on two generators
(`gurski_defn_free_braided_monoidal_bicategory`) they agree by Gurski's Corollary 26 (`gurski_cor_unique_iso_free_braided` (ii) for the
set `{Z, W}`), and the strict braided monoidal functor `E : F_br({Z, W}) → B` sending the generators to `Z, W`
(`def_strict_braided_monoidal_functor`) carries them to the two sides in `B`. No axiom of Stay's definition constrains the
pseudonaturality of `b` at a unitor (the hexagon naturalities move `R`, `S` along 1-cells between their slots, the shuffle axioms constrain
`b` at the associator only). No proof by mates from a landed sibling is available: the four landed statements are the other three slots and
`L•` in the second slot; the first-slot `L_Z` is related to the first-slot `R_Z` only through `u_Z` (`L_Z ≅ b_{I,Z} ⊙ R_Z`), i.e. through
`braidNat (braid I Z) (𝟙 W)` — hexagon content, not a mate — and to the second-slot `braidNat (𝟙 W) (lunit Z)` only through the symmetry
`b_{Z,W} ↔ b_{W,Z}` by `ν`, not a mate (a652 and af404, 2026-10-27). The claim waits on `coord/HUMAN.md` question 1 (the coherence inputs),
with its three blocked siblings.

**Edge instances (checked before the freeze, 2026-10-27).** `Z = I`: the left side is `braidNat (lunit I) (𝟙 W)`, which through
`unitorsAgreeIso : lunit I ≅ runit I` is the `braidNat (runit I) (𝟙 W)` inside the construction of `u_W` itself (BraidingUnit, `braidUnitUPhiIso`
with `hexS I I W`), and the right side's `Ŝ(I,I,W)` is that same hexagon: the instance is the unit-cell construction read back, as
`braidNat_runit`'s instance `X = I`; consistent by construction. `W = I`: the split uses `u_I : b_{I,I} ⊙ R_I ≅ L_I` and `Ŝ(I,Z,I)`, whose
1-categorical shadow is `β_{Z,I} ; ρ = λ` with `β_{I,I} = 𝟙` (Mathlib `braiding_tensorUnit_right`), consistent. Both sides carry the braid of
one crossing of `Z` under `W` in every instance; the two instances elaborate (the `example`s below). Nothing weakened: the statement is the
exact mirror of the landed `braidNat_runit`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

noncomputable section

/-- `b_{(L_Z, U_W)}` written through `u_W` and the hexagon `Ŝ(I,Z,W)`: `λ_{Z,W}`, `L_{b_{Z,W}}⁻¹`, `λ'_{W,Z}⁻¹`, `u_W⁻¹ ⊗ U_Z`, `μ_{W,Z}`,
`Ŝ(I,Z,W)⁻¹` (the mirror of `braidNatRunitSplit`; bookkeeping only). -/
def braidNatLunitFirstSplit (Z W : B) :
    (lunit Z ⊗ₘ 𝟙 W) ≫ braid Z W ≅ braid (unitObj B ⊗ Z) W ≫ (𝟙 W ⊗ₘ lunit Z) :=
  whiskerRightIso (leftTwoUnitor Z W) (braid Z W) ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Z W) (lunitNat (braid Z W)).symm ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Z W ≫ (𝟙 (unitObj B) ⊗ₘ braid Z W)) (leftTwoUnitorAssocInv W Z).symm ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Z W ≫ (𝟙 (unitObj B) ⊗ₘ braid Z W) ≫ assocInv (unitObj B) W Z)
      (trComp₁₂ (braidUnitUIso W).symm Z) ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Z W ≫ (𝟙 (unitObj B) ⊗ₘ braid Z W) ≫ assocInv (unitObj B) W Z ≫
        (braid (unitObj B) W ⊗ₘ 𝟙 Z))
      (middleTwoUnitor W Z) ≪⊗≫
    whiskerRightIso (hexSVar₁ (unitObj B) Z W).symm (𝟙 W ⊗ₘ lunit Z)

/-- **The pseudonaturality of the braiding at the left unitor, first slot** (DAG node `lem_braiding_naturality_lunit_first`; the fourth
unitor slot of the family of `lem_braiding_naturality_runit`): `b_{(L_Z, U_W)}` is the unit cell `u_W` through the hexagon `Ŝ(I,Z,W)` at the
unit, as written out in `braidNatLunitFirstSplit Z W`. Consumer: the s1 identity of the left Ξ (the fired side of the Z-brick lemma against
the re-emission slide). The `sorry` is the reduction of the module docstring: parallel invertible composites of constraint cells with the
same braid, formed in `F_br({Z, W})`, where they agree by `gurski_cor_unique_iso_free_braided` (ii) (Gurski's Corollary 26), and carried to
`B` by the strict braided monoidal functor sending the generators to `Z, W`; it waits on `coord/HUMAN.md` question 1 with its three blocked
siblings. No axiom of Stay's definition constrains the pseudonaturality of `b` at a unitor. -/
theorem braidNat_lunitFirst (Z W : B) : braidNat (lunit Z) (𝟙 W) = braidNatLunitFirstSplit Z W := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  apply IsCastIso.ext
  · exact isCast_braidNat_id_snd (lunit Z)
  · unfold braidNatLunitFirstSplit
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (isCast_leftTwoUnitor Z W) _) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_lunitNat _).symm) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_leftTwoUnitorAssocInv W Z).symm) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_trComp₁₂ (isCast_braidUnitUIso W).symm Z)) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_middleTwoUnitor W Z)) (by xiu_cast_coh) ?_
    exact IsCastIso.whiskerRightIso (isCast_hexSVar₁ _ Z W).symm _

/-- The edge instance `Z = I` elaborates (the unit-cell construction read back). -/
example (W : B) : braidNat (lunit (unitObj B)) (𝟙 W) = braidNatLunitFirstSplit (unitObj B) W := braidNat_lunitFirst _ _

/-- The edge instance `W = I` elaborates (`u_I` and `Ŝ(I,Z,I)`). -/
example (Z : B) : braidNat (lunit Z) (𝟙 (unitObj B)) = braidNatLunitFirstSplit Z (unitObj B) := braidNat_lunitFirst _ _

end

end Cattrace.BraidedMonoidalBicategory
