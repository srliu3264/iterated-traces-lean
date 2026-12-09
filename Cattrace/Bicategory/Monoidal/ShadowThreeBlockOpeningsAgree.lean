import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCasts
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2
import Cattrace.Paper.ThreeBlockCyclicShiftCompatOpenings

/-!
# (O): the two full openings of a closed form agree

DAG node `lem_shadow_three_block_openings_agree_lower` (lower side; residue (O) of
`lem_shadow_rearrangement_cocycle`; the agent's statement for Figure 6.14, `iterated_traces.tex` line 1111,
PDF p. 21; no document states it). With the data and cells of `def_shadow_three_block_necklace_lower`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace`: `closedForm = Cl_1`, `closedForm' = Cl'_1`,
`closedAssoc = Sh_R(a°_1)`, `kappaTop = κ^{(a)}_1`, `kappaBot = κ^{(b)}_1`, `necklaceThree = Φ_3^{[1]}`) and the
partial openings `omegaTop = ω^{top}_1 : Ψ^{top}_1 ≅ Φ_3^{[1]}`, `omegaBot = ω^{bot}_1 : Ψ^{bot}_1 ≅ Φ_3^{[1]}`
(cells (w1)-(w5), `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening`), the claim for `j = 1` is
`κ3^{(a)}_1 = κ3^{(b)}_1`, i.e. `κ^{(a)}_1 ; ω^{top}_1 = Sh_R(a°_1) ; κ^{(b)}_1 ; ω^{bot}_1` as 2-cells `Cl_1 ⇒ Φ_3^{[1]}`
of `B(I, I)`: opening the pair `P` first and then `S` inside the top block, or `S` first and then `P` inside the
bottom block, gives the same 2-cell. The cases `j = 2, 3` are the same theorem at `(dS, dP, dR, N, Q, M)` and
`(dP, dR, dS, Q, M, N)` (node step S8). Conventions as in `ShadowRearrangement`: `(A₁, A₂, A₃) = (R, S, P)`,
`(f₁, f₂, f₃) = (M, N, Q)`, composition diagrammatic, `B` symmetric monoidal (`SymmetricMonoidalBicategory`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
/-- (O) for `j = 1`: `κ^{(a)}_1 ; ω^{top}_1 = Sh_R(a°_1) ; κ^{(b)}_1 ; ω^{bot}_1` as 2-cells `Cl_1 ⇒ Φ_3^{[1]}`
(DAG node `lem_shadow_three_block_openings_agree_lower`, CLAIM; `κ3^{(a)}_1 = κ3^{(b)}_1`).

**Proof** (node steps S1-S8). *S1*: both sides are lists of constraint cells: left `(k1)-(k5)` of
`κ_{R,P}` at `(M ⊙ (T_S ⊙ N), Q)` then `(w1)-(w5)` of `ω^{top}_1`; right `Sh_R(a°_1)`, `(k1)-(k5)` of `κ_{R,S}` at
`(M, N ⊙ (T_P ⊙ Q))`, `(w1)-(w5)` of `ω^{bot}_1`; each a tensorator `χ`/unit constraint `ι`, a pseudonaturality
2-cell of `L`, `R`, `a` or `b`, one of Stay's `λ`, `μ`, `ρ`, `υ_I`, or an associator/unitor of `⊙`. *S2*
(`lem_strong_trans_naturality_composite`, `mathlib_pseudofunctor_associator`): the cells at the composite
boxes `F = M ⊙ (T_S ⊙ N)` (in (k1), (k2)) and `G = N ⊙ (T_P ⊙ Q)` (in (k1), (k3), (k4)) are decomposed into
cells at the factors `M`, `L•_S`, `C'_S ⊗ U`, `a`, `U ⊗ E'_S`, `R_S`, `N` and `N`, the factors of `T_P`, `Q`. *S3*
(`whisker_exchange`): both lists are reordered into the canonical order: splittings, coevaluation moves,
box moves, evaluation moves, associator-level assembly. *S4* (`braidNat_natural`,
`StrongTrans.naturality_naturality`, `lem_tensorator_natural`, associator/unitor naturality): the moving
cells commute with 2-cells applied to the factors they transport. *S5*: the coevaluation moves (`C'_P` then
`C'_S` to the front on the left, `C'_S` then `C'_P` on the right) agree cell by cell up to associator-level
cells. *S6*: the evaluation moves through the outer braiding `b_{R,R'}` and the braiding of the two-block
cyclic shift agree cell by cell up to associator-level cells and pseudonaturality 2-cells of `b` at
coherence 1-cells. *S7*: the residue is an equation between two composites of structure 2-cells between the
same coherence 1-cells, `gurski_osorno_cor_coherenceset` (vacuous under HUMAN.md option (B)). *S8*: nothing
depends on `j`. ∎ -/
theorem openingsAgree :
    (kappaTop dR dS dP M N Q).hom ≫ (omegaTop dR dS dP M N Q).hom =
      (closedAssoc dR dS dP M N Q).hom ≫ (kappaBot dR dS dP M N Q).hom ≫
        (omegaBot dR dS dP M N Q).hom := by
  simp only [kappaTop, kappaBot, kappaLower, omegaTop, omegaTopOpen, omegaTopOpenRest, omegaTopClose, omegaTopTail,
    innerOpen, closeOpen, omegaBot, omegaBotOpen, omegaBotOpenRest, omegaBotClose, omegaBotTail,
    bicategoricalIsoComp, bicategoricalIso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
    Iso.trans_assoc, Iso.trans_refl, Iso.refl_trans, Iso.refl_symm, eqToIso_trans, eqToIso_refl,
    (isCast_k1 _ _ _ _).eq_eqToIso_choose, (isCast_k2 _ _).eq_eqToIso_choose, (isCast_k5 _).eq_eqToIso_choose,
    (isCast_k6 _ _).eq_eqToIso_choose, (isCast_k8 _ _ _).eq_eqToIso_choose, (isCast_k9 _ _).eq_eqToIso_choose,
    (isCast_k11 _ _ _).eq_eqToIso_choose, (isCast_k12 _ _ _).eq_eqToIso_choose, (isCast_k14 _ _).eq_eqToIso_choose,
    (isCast_k16 _ _).eq_eqToIso_choose, (isCast_k18 _).eq_eqToIso_choose, (isCast_w1 _ _ _ _).eq_eqToIso_choose,
    (isCast_w9 _ _).eq_eqToIso_choose, (isCast_w11 _ _ _).eq_eqToIso_choose, (isCast_w12 _ _ _).eq_eqToIso_choose,
    (xqs_isCast_lunitInvTensor _ _).eq_eqToIso_choose, (isCast_pentagonInvPair _ _ _ _).eq_eqToIso_choose,
    (isCast_rightTwoUnitor _ _).eq_eqToIso_choose, isCast_unitorsAgreeIso.eq_eqToIso_choose,
    (isCast_blockUnitMerge _ _).eq_eqToIso_choose, (isCast_compTensorLeftId _ _ _).eq_eqToIso_choose,
    (isCast_tensorIdCompRight _ _ _).eq_eqToIso_choose, (isCast_tensorIdCompLeft_lunitInv _ _).eq_eqToIso_choose,
    (isCast_compTensorRightId_lunit _ _).eq_eqToIso_choose, (isCast_tensorIdCompLeft_assocInv _ _).eq_eqToIso_choose,
    (isCast_tensorIdCompLeft_assoc _ _).eq_eqToIso_choose, (isCast_tensorIdCompLeft_assocInv_tensorId _ _).eq_eqToIso_choose,
    (isCast_compTensorRightId_assocInv _ _).eq_eqToIso_choose, (isCast_compTensorRightId_assoc _ _).eq_eqToIso_choose,
    (isCast_compTensorRightId_assocInv_tensorId _ _).eq_eqToIso_choose, (isCast_blockInterchange_assocInv_fst _ _ _ _).eq_eqToIso_choose,
    (isCast_blockInterchange_assocInv_snd _ _ _ _).eq_eqToIso_choose, (isCast_tensorLeftComp _ _ _).eq_eqToIso_choose,
    (isCast_tensorRightComp _ _ _).eq_eqToIso_choose, (isCast_tensorLeftComp₃ _ _ _ _).eq_eqToIso_choose,
    (isCast_tensorRightComp₃ _ _ _ _).eq_eqToIso_choose, (isCast_tensorIdLeft _ _ _).eq_eqToIso_choose,
    (isCast_tensorIdRight _ _ _).eq_eqToIso_choose, (isCast_assocNat _ _ _).eq_eqToIso_choose, (isCast_assocInvNat _ _ _).eq_eqToIso_choose,
    (isCast_lunitNat _).eq_eqToIso_choose, (isCast_runitNat _).eq_eqToIso_choose,
    (isCast_strandShiftSecond _ _ _ _ _ _).eq_eqToIso_choose, (isCast_strandShiftFirst _ _ _ _ _ _).eq_eqToIso_choose,
    (isCast_evalTail _ _ _).eq_eqToIso_choose, (isCast_omegaBotRebracketFront _ _ _ _ _ _).eq_eqToIso_choose,
    (isCast_omegaBotRebracketBack _ _ _ _ _ _).eq_eqToIso_choose, (isCast_closedAssoc _ _ _ _ _ _).eq_eqToIso_choose,
    xtb_whiskerLeftIso_eqToIso, xtb_whiskerRightIso_eqToIso, xtb_eqToIso_symm, xtb_whiskerLeftIso_refl, xtb_whiskerRightIso_refl,
    xtb_whiskerLeftIso_trans, xtb_whiskerRightIso_trans,
    xtb_map₂Iso_prod_trans_refl, xtb_map₂Iso_prod_refl_trans, xtb_map₂Iso_prod_symm_refl, xtb_map₂Iso_prod_refl_symm,
    xtb_map₂Iso_prod_refl_refl, xtb_map₂Iso_prod_eqToIso_eqToIso, xtb_map₂Iso_prod_eqToIso_refl, xtb_map₂Iso_prod_refl_eqToIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, eqToIso.hom, eqToIso.inv, Functor.mapIso_hom, Functor.mapIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.mapFunctor_map, Iso.prod_hom, Iso.prod_inv, Category.id_comp, Category.comp_id,
    Category.assoc, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_id,
    Bicategory.id_whiskerRight, mapId_hom_eqToHom, mapId_inv_eqToHom,
    eqToHom_trans, eqToHom_refl, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc]
  exact shadowThreeBlockOpeningsAgree_S7 dR dS dP M N Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Cattrace.ShadowDatum
