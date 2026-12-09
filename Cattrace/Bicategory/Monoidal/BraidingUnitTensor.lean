import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts

/-!
# The unit cell `ζ` of the braiding at a bundle: `ζ•_{u⊗t}` from `ζ•_u`, `ζ•_t` and the hexagon `Ŝ(u,t,I)`

DAG node `lem_braiding_unit_inv_zeta_tensor`, a sibling of `lem_braiding_unit_2cells_agree`. Let `B` be a braided
monoidal bicategory (`BraidedMonoidalBicategoryHexStruct`: the structure with the hexagon modifications; no axiom is used).
The jumps of the necklace calculus (`jumpUnderCell`, `Cattrace.Bicategory.Monoidal.NecklaceMoves`) use the unit cell of the
braiding in its inverse-unitor form `ζ•_W := braidUnitInvZeta W : R•_W ⊙ b_{W,I} ≅ L•_W`. The lemma says what `ζ•` is at a
bundle `W = u ⊗ t`: `braidUnitInvZetaSplit u t`, the composite of `ρ•_{u,t}` (`runitInvOfTensor`), the hexagon
`Ŝ(u,t,I)` (`hexSVar₁ u t I`), the counit of `a_{u,t,I}`, `U_u ⊗ ζ•_t`, `μ•_{u,t}` (`middleTwoUnitorRev'`), the unit of
`a_{u,I,t}`, `ζ•_u ⊗ U_t` and `λ•_{u,t}` (`lunitInvTensor'`). It is the one braided input of the bundle jump
(`jumpUnderCell (u ⊗ t) S` against the jumps under `u` and `t`, L1 of the Ξ-stretch squares of
`lem_slot_braid_compat`); its sylleptic companion is `syllepsis_tensor_left`, its naturality companion
`hexSVar₁_isModif`.

**Reduction (the `sorry`).** Both sides are invertible 2-cells `R•_{u⊗t} ⊙ b_{u⊗t,I} ⇒ L•_{u⊗t}` of
`B((u ⊗ t) ⊗ I, u ⊗ t)` built from constraint cells of the braided monoidal structure: the units and counits of the
adjoint equivalences `a, L, R, b`, the hexagon modification `S`, the 2-unitors `λ, μ, ρ`, the compositor and unit constraint
of `⊗`, and the associators and unitors of the bicategory. Form the same two 2-cells in the free braided monoidal
bicategory `F_br({u, t})` on two generators (`gurski_defn_free_braided_monoidal_bicategory`); they are parallel
invertible 2-cells there, so they agree by Gurski's Corollary 26 (`gurski_cor_unique_iso_free_braided` (ii), for the
set `{u, t}`); the strict braided monoidal functor `E : F_br({u, t}) → B` sending the generators to `u, t`
(`def_strict_braided_monoidal_functor`) carries every ingredient to its namesake in `B` (`ζ•` to `braidUnitInvZeta`,
`Ŝ` to `hexSVar₁`, the inverse 2-unitors to `runitInvOfTensor`, `middleTwoUnitorRev'`, `lunitInvTensor'`), hence the
equation in `B`. No axiom of Stay's definition states it: `ζ` is a derived cell (`lem_braiding_unit_modifications`), and
its compatibility with `⊗` is an instance of none of the hexagon naturalities or the four shuffle axioms; it is a
coherence statement of the same kind as `braidUnitZeta_agree`. The hom form (`ζ_{u⊗t}` against `ζ_u`, `ζ_t` through
`leftTwoUnitor`, `middleTwoUnitor`, `rightTwoUnitor`) is stated below as `braidUnitZeta_tensor` (consumer `xcK5b_s3b`,
the sink slides of `XiCoreK5bS3`; added 2026-10-27, the node's second named `sorry`); it follows from this one by
the mates along `R_{u⊗t}`, `L_{u⊗t}` (`varSrcFirst`, `varTgtLast`) and the mate identities of the three 2-unitors,
so one reduction proves both.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

noncomputable section


/-! ### The quasistrict proof: every cell of both splits is a cast (`coord/changes/quasistrict.md` §9.2, row A.5)

Strictness enters only here, by the local instance of the field `MonoidalBicategory.strict` (the tool module's mechanism,
§5.3); the casts of the derived cells come from G3's helper `QuasistrictCastsG3` (`xqs_isCast_*`, with its tactic `xqs_coh` for the
coherence isomorphisms of `≪⊗≫`) and from G2's `XiUnitCastTools`/`XiUnitLeafCasts` (`isCast_hexSVar₁`, `isCast_braidUnitZetaIso`,
`isCast_braidUnitInvZeta`), all built from the tool module's per-cell casts. -/

attribute [local instance] MonoidalBicategory.strict


/-- `ζ•_{u⊗t}` in the inverse-unitor form the jumps use (`braidUnitInvZeta`): `R•_{u⊗t} ⊙ b_{u⊗t,I} ≅ L•_{u⊗t}` as
`ρ•_{u,t}` (`runitInvOfTensor`), the hexagon `Ŝ(u,t,I)`, the counit of `a`, `U_u ⊗ ζ•_t`, `μ•_{u,t}`
(`middleTwoUnitorRev'`), the unit of `a`, `ζ•_u ⊗ U_t`, and `λ•_{u,t}` (`lunitInvTensor'`). Bookkeeping only. -/
def braidUnitInvZetaSplit (u t : B) : runitInv (u ⊗ t) ≫ braid (u ⊗ t) (unitObj B) ≅ lunitInv (u ⊗ t) :=
  whiskerRightIso (runitInvOfTensor u t) (braid (u ⊗ t) (unitObj B)) ≪⊗≫
    whiskerLeftIso ((𝟙 u ⊗ₘ runitInv t) ≫ assocInv u t (unitObj B)) (hexSVar₁ u t (unitObj B)) ≪⊗≫
    whiskerLeftIso (𝟙 u ⊗ₘ runitInv t)
      (whiskerRightIso (assocCounit u t (unitObj B))
        ((𝟙 u ⊗ₘ braid t (unitObj B)) ≫ assocInv u (unitObj B) t ≫ (braid u (unitObj B) ⊗ₘ 𝟙 t) ≫
          assoc (unitObj B) u t)) ≪⊗≫
    whiskerRightIso (tlComp₂₁ u (braidUnitInvZeta t))
      (assocInv u (unitObj B) t ≫ (braid u (unitObj B) ⊗ₘ 𝟙 t) ≫ assoc (unitObj B) u t) ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev' u t)
      (assocInv u (unitObj B) t ≫ (braid u (unitObj B) ⊗ₘ 𝟙 t) ≫ assoc (unitObj B) u t) ≪⊗≫
    whiskerLeftIso (runitInv u ⊗ₘ 𝟙 t)
      (whiskerRightIso (assocUnit u (unitObj B) t).symm ((braid u (unitObj B) ⊗ₘ 𝟙 t) ≫ assoc (unitObj B) u t)) ≪⊗≫
    whiskerRightIso (trComp₂₁ (braidUnitInvZeta u) t) (assoc (unitObj B) u t) ≪⊗≫
    (lunitInvTensor' u t).symm

/-- **The unit cell of the braiding at a bundle** (DAG node `lem_braiding_unit_inv_zeta_tensor`): `ζ•_{u⊗t}` is the
composite of `ζ•_u`, `ζ•_t` and the hexagon `Ŝ(u,t,I)` written out in `braidUnitInvZetaSplit u t`. Consumer:
`jumpUnderCell (u ⊗ t) S` (the bundle jump L1 of the Ξ-stretch squares). The `sorry` is the reduction of the module
docstring: both sides are parallel invertible composites of constraint cells, formed in `F_br({u, t})`, where they
agree by `gurski_cor_unique_iso_free_braided` (ii) (Gurski's Corollary 26), and carried to `B` by the strict braided
monoidal functor sending the generators to `u, t`. -/
theorem braidUnitInvZeta_tensor (u t : B) : braidUnitInvZeta (u ⊗ t) = braidUnitInvZetaSplit u t :=
  IsCastIso.ext (isCast_braidUnitInvZeta _) (by
    unfold braidUnitInvZetaSplit
    exact IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_runitInvOfTensor _ _) _) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_hexSVar₁ _ _ _)) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocCounit _ _ _) _)) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_tlComp₂₁ _ (isCast_braidUnitInvZeta _)) _) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_middleTwoUnitorRev' _ _) _) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocUnit _ _ _).symm _)) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (xqs_isCast_trComp₂₁ (isCast_braidUnitInvZeta _) _) _) (by xqs_coh)
      (xqs_isCast_lunitInvTensor' _ _).symm)))))))

/-- `ζ_{u⊗t}` in the hom form the sink slides use (`braidUnitZetaIso`, `sinkSlideDown`): `b_{u⊗t,I} ⊙ L_{u⊗t} ≅ R_{u⊗t}` as
the hexagon `Ŝ(u,t,I)` (`hexSVar₁ u t I`) splitting `b_{u⊗t,I}`, `λ_{u,t}⁻¹` (`leftTwoUnitor`) moving `L_{u⊗t}` through
`a_{I,u,t}` to `L_u ⊗ U_t`, `ζ_u ⊗ U_t` (`tensorRightIso₁₂`), `μ_{u,t}` (`middleTwoUnitor`) and the counit of `a_{u,I,t}`
turning `a• ⊙ (R_u ⊗ U_t)` into `U_u ⊗ L_t`, `U_u ⊗ ζ_t` (`tensorLeftIso₁₂`), and `ρ_{u,t}⁻¹` (`rightTwoUnitor`) closing
`a_{u,t,I} ⊙ (U_u ⊗ R_t)` to `R_{u⊗t}`: the hom-form twin of `braidUnitInvZetaSplit`. Bookkeeping only. -/
def braidUnitZetaSplit (u t : B) : braid (u ⊗ t) (unitObj B) ≫ lunit (u ⊗ t) ≅ runit (u ⊗ t) :=
  whiskerRightIso (hexSVar₁ u t (unitObj B)) (lunit (u ⊗ t)) ≪⊗≫
    whiskerLeftIso
      (assoc u t (unitObj B) ≫ (𝟙 u ⊗ₘ braid t (unitObj B)) ≫ assocInv u (unitObj B) t ≫
        (braid u (unitObj B) ⊗ₘ 𝟙 t))
      (leftTwoUnitor u t).symm ≪⊗≫
    whiskerLeftIso (assoc u t (unitObj B) ≫ (𝟙 u ⊗ₘ braid t (unitObj B)) ≫ assocInv u (unitObj B) t)
      (tensorRightIso₁₂ (braidUnitZetaIso u).symm t).symm ≪⊗≫
    whiskerLeftIso (assoc u t (unitObj B) ≫ (𝟙 u ⊗ₘ braid t (unitObj B)))
      (whiskerLeftIso (assocInv u (unitObj B) t) (middleTwoUnitor u t)) ≪⊗≫
    whiskerLeftIso (assoc u t (unitObj B) ≫ (𝟙 u ⊗ₘ braid t (unitObj B)))
      (whiskerRightIso (assocCounit u (unitObj B) t) (𝟙 u ⊗ₘ lunit t)) ≪⊗≫
    whiskerLeftIso (assoc u t (unitObj B)) (tensorLeftIso₁₂ u (braidUnitZetaIso t).symm).symm ≪⊗≫
    (rightTwoUnitor u t).symm

/-- **The unit cell of the braiding at a bundle, hom form** (the second statement of DAG node
`lem_braiding_unit_inv_zeta_tensor`, the sibling of `braidUnitInvZeta_tensor`, as `braidUnitU_tensor` is of
`braidUnitInvU_tensor`): `ζ_{u⊗t}` is the composite of `ζ_u`, `ζ_t` and the hexagon `Ŝ(u,t,I)` written out in
`braidUnitZetaSplit u t`. Consumer: `xcK5b_s3b` (the fired side of the block brick `sinkSlideDownT G (a ⊗ y) T` of
`xcK5b_s3`, `XiCoreK5bS3`, whose three `sinkSlideDown`s carry `ζ_{a⊗y}`, `ζ_a`, `ζ_y` in this hom form).

**Proof.** Either reduction of the module docstring: both sides are parallel invertible 2-cells `b_{u⊗t,I} ⊙ L_{u⊗t} ⇒ R_{u⊗t}`
built from the constraint cells of the braided monoidal structure (the units and counits of `a`, `L`, `R`, `b`, the hexagon
modification `S`, the 2-unitors `λ, μ, ρ`, the compositor and unit constraint of `⊗`, the associators and unitors of `B`);
formed in the free braided monoidal bicategory `F_br({u, t})` they agree by `gurski_cor_unique_iso_free_braided` (ii)
(Gurski's Corollary 26), and the strict braided monoidal functor sending the generators to `u, t` carries the equation to
`B`. Or from `braidUnitInvZeta_tensor` by mates: `ζ_W` is the mate of `ζ•_W` along the unit equivalences `L_W`, `R_W`
(`braidUnitInvZeta_demate`), `ρ•_{u,t}`, `μ•_{u,t}`, `λ•_{u,t}` are the mates of `ρ_{u,t}`, `μ_{u,t}`, `λ_{u,t}`
(`runitInvOfTensor_unit_demate`, `middleTwoUnitorRev'_demate`, `lunitInvTensor'_demate`), the hexagon `Ŝ(u,t,I)` and the
unit/counit of `a` are common to both splits, and `ζ•_u ⊗ U_t`, `U_u ⊗ ζ•_t` are the mates of `ζ_u ⊗ U_t`, `U_u ⊗ ζ_t`
through `− ⊗ U_t`, `U_u ⊗ −`; so the two statements are inter-derivable and one reduction proves both. Waits on
`coord/HUMAN.md` question 1 (the status of the node). -/
theorem braidUnitZeta_tensor (u t : B) : braidUnitZetaIso (u ⊗ t) = braidUnitZetaSplit u t :=
  IsCastIso.ext (isCast_braidUnitZetaIso _) (by
    unfold braidUnitZetaSplit
    exact IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerRightIso (isCast_hexSVar₁ _ _ _) _) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (isCast_leftTwoUnitor _ _).symm) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (xqs_isCast_tensorRightIso₁₂ (isCast_braidUnitZetaIso _).symm _).symm) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (isCast_middleTwoUnitor _ _))) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso (isCast_assocCounit _ _ _) _)) (by xqs_coh)
      (IsCastIso.bicategoricalIsoComp (IsCastIso.whiskerLeftIso _ (xqs_isCast_tensorLeftIso₁₂ _ (isCast_braidUnitZetaIso _).symm).symm) (by xqs_coh)
      (isCast_rightTwoUnitor _ _).symm))))))

end

end Cattrace.BraidedMonoidalBicategory
