import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts

/-!
# The pseudonaturality of the braiding at the right unitor: `b_{(R_X, U_Z)}` through `u_Z`

DAG node `lem_braiding_naturality_runit`, the right-unitor sibling of `lem_braiding_naturality_lunit_inv` and a sibling
of `lem_braiding_unit_2cells_agree`. Let `B` be a braided monoidal bicategory (`BraidedMonoidalBicategoryHexStruct`;
no axiom is used). The pseudonaturality 2-cell of the braiding `b_{−,Z}` at the right unitor `R_X : X ⊗ I → X`,
`braidNat (runit X) (𝟙 Z) : (R_X ⊗ U_Z) ⊙ b_{X,Z} ≅ b_{X⊗I,Z} ⊙ (U_Z ⊗ R_X)`, equals `braidNatRunitSplit X Z`: Stay's
`μ_{X,Z}` (`middleTwoUnitor X Z : R_X ⊗ U_Z ≅ a_{X,I,Z} ⊙ (U_X ⊗ L_Z)`), `U_X ⊗ u_Z⁻¹` (`tlComp₁₂ X (braidUnitUIso Z).symm`,
splitting `L_Z` into `b_{I,Z} ⊙ R_Z`), `ρ_{X,Z}⁻¹` solved along `a` (`(rightTwoUnitorAssocInv X Z).symm : U_X ⊗ R_Z ≅
a•_{X,Z,I} ⊙ R_{X⊗Z}`), the pseudonaturality of `R` at `b_{X,Z}` (`(runitNat (braid X Z)).symm`), `ρ_{Z,X}`
(`rightTwoUnitor Z X : R_{Z⊗X} ≅ a_{Z,X,I} ⊙ (U_Z ⊗ R_X)`) and the hexagon `Ŝ(X,I,Z)⁻¹` (`(hexSVar₁ X I Z).symm`),
merging `a_{X,I,Z} ⊙ (U_X ⊗ b_{I,Z}) ⊙ a•_{X,Z,I} ⊙ (b_{X,Z} ⊗ U_I) ⊙ a_{Z,X,I}` into `b_{X⊗I,Z}`. Consumer: G4's
hand-stage lemma `hsGen_sinkAcrossCross` ((B)(2), rung `hsL_A7` of `lem_left_composite_straightening_core`): the hand's
`braidNat (a ≫ (U_X ⊗ E) ≫ R_X) (𝟙 Z)` splits (`braidNat_split`) into the letters `a` (bookkeeping), `U_X ⊗ E`
(`braidNat_tensor_fst_left`) and `R_X`, and only this statement relates the `R_X`-letter to the engine's `u_Z`,
`μ_{X,Z}`, `runitNat (braid X Z)` and `Ŝ(X,I,Z)`.

**Reduction (the `sorry`).** Both sides are invertible 2-cells `(R_X ⊗ U_Z) ⊙ b_{X,Z} ⇒ b_{X⊗I,Z} ⊙ (U_Z ⊗ R_X)` of
`B((X ⊗ I) ⊗ Z, Z ⊗ X)` built from constraint cells (the pseudonaturality 2-cells of `b` and `R`, the hexagon `S`, the
unit cell `u` with the units and counits of `a, L, R, b` it is made of, the 2-unitors, the compositor and unit
constraint of `⊗`, the associators and unitors of the bicategory), between the same parallel 1-cells, with the same
underlying braid (one crossing of `X` under `Z`). Formed in the free braided monoidal bicategory `F_br({X, Z})` on two
generators (`gurski_defn_free_braided_monoidal_bicategory`) they agree by Gurski's Corollary 26
(`gurski_cor_unique_iso_free_braided` (ii) for the set `{X, Z}`), and the strict braided monoidal functor
`E : F_br({X, Z}) → B` sending the generators to `X, Z` (`def_strict_braided_monoidal_functor`) carries them to the two
sides in `B`. No axiom of Stay's definition constrains the pseudonaturality of `b` at a unitor (the hexagon
naturalities move `R`, `S` along 1-cells between their slots, the shuffle axioms constrain `b` at the associator only);
the only place where `b_{(R_I, U_Z)}` meets `u_Z` is the construction of `u_Z` itself (`braidUnitUPsiIso`, with
`hexR I I Z`), i.e. the instance `X = I`; for a free strand `X` the statement is coherence, of the same kind as
`braidUnitZeta_agree` and `braidNat_lunitInv`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

noncomputable section

/-- `b_{(R_X, U_Z)}` written through the unit: `μ_{X,Z}` turns `R_X ⊗ U_Z` into `a ⊙ (U_X ⊗ L_Z)`; `U_X ⊗ u_Z⁻¹` splits
`L_Z` into `b_{I,Z} ⊙ R_Z`; `ρ_{X,Z}⁻¹` (solved along `a`) turns `U_X ⊗ R_Z` into `a• ⊙ R_{X⊗Z}`; `R_{b_{X,Z}}⁻¹` moves
`R` past the crossing; `ρ_{Z,X}` splits `R_{Z⊗X}` into `a ⊙ (U_Z ⊗ R_X)`; `Ŝ(X,I,Z)⁻¹` merges the five letters into
`b_{X⊗I,Z}`. Bookkeeping only. -/
def braidNatRunitSplit (X Z : B) :
    (runit X ⊗ₘ 𝟙 Z) ≫ braid X Z ≅ braid (X ⊗ unitObj B) Z ≫ (𝟙 Z ⊗ₘ runit X) :=
  whiskerRightIso (middleTwoUnitor X Z) (braid X Z) ≪⊗≫
    whiskerLeftIso (assoc X (unitObj B) Z)
      (whiskerRightIso (tlComp₁₂ X (braidUnitUIso Z).symm) (braid X Z)) ≪⊗≫
    whiskerLeftIso (assoc X (unitObj B) Z ≫ (𝟙 X ⊗ₘ braid (unitObj B) Z))
      (whiskerRightIso (rightTwoUnitorAssocInv X Z).symm (braid X Z)) ≪⊗≫
    whiskerLeftIso (assoc X (unitObj B) Z ≫ (𝟙 X ⊗ₘ braid (unitObj B) Z) ≫ assocInv X Z (unitObj B))
      (runitNat (braid X Z)).symm ≪⊗≫
    whiskerLeftIso (assoc X (unitObj B) Z ≫ (𝟙 X ⊗ₘ braid (unitObj B) Z) ≫ assocInv X Z (unitObj B) ≫
        (braid X Z ⊗ₘ 𝟙 (unitObj B)))
      (rightTwoUnitor Z X) ≪⊗≫
    whiskerRightIso (hexSVar₁ X (unitObj B) Z).symm (𝟙 Z ⊗ₘ runit X)

/-- **The pseudonaturality of the braiding at the right unitor** (DAG node `lem_braiding_naturality_runit`; the
right-unitor sibling of `lem_braiding_naturality_lunit_inv`): `b_{(R_X, U_Z)}` is the unit cell `u_Z` through the
hexagon at the unit, as written out in `braidNatRunitSplit X Z`. Consumer: `hsGen_sinkAcrossCross` ((B)(2), rung
`hsL_A7`; the `R_X`-letter of the hand's crossing). The `sorry` is the reduction of the module docstring: parallel
invertible composites of constraint cells with the same braid, formed in `F_br({X, Z})`, where they agree by
`gurski_cor_unique_iso_free_braided` (ii) (Gurski's Corollary 26), and carried to `B` by the strict braided monoidal
functor sending the generators to `X, Z`. No axiom of Stay's definition constrains the pseudonaturality of `b` at a
unitor (the shuffle axioms constrain it at the associator only). -/
theorem braidNat_runit (X Z : B) : braidNat (runit X) (𝟙 Z) = braidNatRunitSplit X Z := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  apply IsCastIso.ext
  · exact isCast_braidNat_id_snd (runit X)
  · unfold braidNatRunitSplit
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (isCast_middleTwoUnitor X Z) _) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp
      (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_tlComp₁₂ X (isCast_braidUnitUIso Z).symm) _)) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp
      (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_rightTwoUnitorAssocInv X Z).symm _)) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_runitNat _).symm) (by xiu_cast_coh) ?_
    refine IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_rightTwoUnitor Z X)) (by xiu_cast_coh) ?_
    exact IsCastIso.whiskerRightIso (isCast_hexSVar₁ X _ Z).symm _

end

end Cattrace.BraidedMonoidalBicategory
