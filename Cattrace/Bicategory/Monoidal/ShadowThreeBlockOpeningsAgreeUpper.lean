import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCasts
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2
import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary.ThreeBlock
import Cattrace.Paper.ThreeBlockCyclicShiftCompatOpeningsMirrorS7

/-!
# (O°): the two full openings of a mirrored closed form agree (upper side)

DAG node `lem_shadow_three_block_openings_agree_upper` (upper side; the residue (O°) of
`lem_shadow_rearrangement_cocycle_upper`, in the `Sh°`-form its step 4 uses; the agent's statement for Figure 6.14
read for the second shadow of Theorem 6.18, `iterated_traces.tex` lines 1111 and 1244, PDF p. 21; no document
states it). The exact mirror of the lower module `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningsAgree`
(`ShadowDatum.openingsAgree`), with the data and cells of `def_shadow_three_block_necklace_upper`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper`: `closedFormMirror = Cl°_1`, `closedFormMirror' = Cl°'_1`,
`closedAssocMirror = Sh°_R(a°_1)`, `kappaTopMirror = κ°^{(a)}_1`, `kappaBotMirror = κ°^{(b)}_1`,
`necklaceThreeMirror = Φ°_3^{[1]}`) and the mirrored partial openings `omegaTopMirror = ω°^{top}_1 : Ψ°^{top}_1 ≅ Φ°_3^{[1]}`,
`omegaBotMirror = ω°^{bot}_1 : Ψ°^{bot}_1 ≅ Φ°_3^{[1]}` (cells (w1°)-(w5°),
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper` and its companion module for `ω°^{bot}`). The claim for
`j = 1` is `κ3°^{(a)}_1 = κ3°^{(b)}_1`, i.e. `κ°^{(a)}_1 ; ω°^{top}_1 = Sh°_R(a°_1) ; κ°^{(b)}_1 ; ω°^{bot}_1` as 2-cells
`Cl°_1 ⇒ Φ°_3^{[1]}` of `B(I, I)`: opening the two inner pairs of the mirrored closed circuit in either order gives the
same 2-cell to the mirrored three-block necklace. The cases `j = 2, 3` are the same theorem at `(dS, dP, dR, N, Q, M)`
and `(dP, dR, dS, Q, M, N)` (node step S8°).

LABELS (the node's paragraph): `top`/`bot` are the lower side's names read upside down — the mirror reverses the
tensor order, so the lower side's top block (the pair `R`, the outer pair of `Cl_1`, the last tensor factor of
`Φ_3^{[1]}`) is the FIRST tensor factor of `Φ°_3^{[1]}` and the lower side's bottom block the last.

The `Sh`-form (the upper functor itself): with the upper full openings `κ3^{up(a)}_1 := β_{W_1}⁻¹ ; κ3°^{(a)}_1` and
`κ3^{up(b)}_1 := β_{W_1}⁻¹ ; κ3°^{(b)}_1` out of `Cl_1 = Sh_R(W_1)` (`β_{W_1} = closedTransport dR dS dP M N Q`, the component
of the transport `β : Sh° ≅ Sh` of `def_shadow_functor_upper_transport`), `κ3^{up(a)}_1 = κ3^{up(b)}_1`; the two forms
differ by the invertible `β_{W_1}⁻¹` on the left (node step S8°), so the `Sh°`-form stated here is the one to prove.

Conventions as in `ShadowRearrangementUpper`: `(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`, composition
diagrammatic, `B` symmetric monoidal (`SymmetricMonoidalBicategory`); `C'_A ∈ B(I, A' ⊗ A)`, `E'_A ∈ B(A ⊗ A', I)`,
`T_A = R•_A ⊙ (U_A ⊗ C'_A) ⊙ a•_{A,A',A} ⊙ (E'_A ⊗ U_A) ⊙ L_A`, `Sh°_A(M) = C'_A ⊙ (U_{A'} ⊗ M) ⊙ b_{A',A} ⊙ E'_A`.

The residue step S7° rests on the blocked node `gurski_osorno_cor_coherenceset` (coherence for symmetric monoidal
bicategories, blocked on `coord/HUMAN.md` question 1; vacuous under its option (B)), exactly as the lower side's S7
does; see the theorem's docstring.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
/-- (O°) for `j = 1`: `κ°^{(a)}_1 ; ω°^{top}_1 = Sh°_R(a°_1) ; κ°^{(b)}_1 ; ω°^{bot}_1` as 2-cells `Cl°_1 ⇒ Φ°_3^{[1]}` of
`B(I, I)` (DAG node `lem_shadow_three_block_openings_agree_upper`, CLAIM in the `Sh°`-form; `κ3°^{(a)}_1 = κ3°^{(b)}_1`).
The exact mirror of `ShadowDatum.openingsAgree`.

**Proof** (node steps S1°-S8°; the lower S1-S8 read through the mirror dictionary: every tensor product reversed,
`a ↔ a⁻¹` at reversed arguments, `L ↔ R`, `λ ↔ ρ`, `μ` reindexed, `b_{X,Y} ↔ b_{Y,X}`, each pseudonaturality 2-cell replaced
by that of its mirror).

*S1°* (the two sides as lists of cells): left `(k1°)-(k5°)` of `κ°_{R,P}` at `(F, Q)` with the composite box
`F := M ⊙ (T_S ⊙ N)` in the first slot, then `(w1°)-(w5°)` of `ω°^{top}_1`; right `Sh°_R(a°_1)`, then `(k1°)-(k5°)` of
`κ°_{R,S}` at `(M, G)`, `G := N ⊙ (T_P ⊙ Q)`, then `(w1°)-(w5°)` of `ω°^{bot}_1`. Every cell is a tensorator or unit
constraint of `⊗`, a pseudonaturality 2-cell of `R`, `L`, `a` or `b`, one of Stay's `ρ`, `μ`, `λ`, the 2-cell `υ_I` of
`lem_unit_equivalences_agree`, or an associator or unitor of `⊙`; none involves `△`, the hexagon modifications or
the syllepsis.

*S2°* (decomposition at the composite boxes; `lem_strong_trans_naturality_composite` (1),
`mathlib_pseudofunctor_associator`, `lem_tensor_unit_interchange_assoc`): the cells of `κ°^{(a)}_1` at the composite
box `1_R ⊗ F` (the mirror merge `ψ⁻¹` in (k1°), `R_{(F)}` and the tensorator moving `C'_P` past `1_R ⊗ (F ⊗ U_I)` in
(k2°)) and those of `κ°^{(b)}_1` at `1_S ⊗ G` ((k1°), the tensorator of (k3°), `L_{(G)}` of (k4°)) are replaced by the
cells at the factors of `F` and `G` (iterated `StrongTrans.naturality_comp`, the associativity axiom of `⊗`, with the
associators of `⊙`).

*S3°* (interchange, `whisker_exchange`): both lists are reordered into the canonical order: (i) splittings, (ii)
moves of `C'_S`, `C'_P` to the front, (iii) moves of `N`, `Q` before the evaluations, (iv) moves of `E'_S`, `E'_P` to
the end, (v) the associator-level assembly ((k5°), (w5°)).

*S4°* (naturality of the moving cells in 2-cells): `lem_braiding_naturality_2cell_natural` for the pseudonaturality
2-cells of `b`, `StrongTrans.naturality_naturality` (`lem_strong_trans_naturality_composite` (2) for composite
factors) for those of `R`, `L`, `a`, `lem_tensorator_natural` for the tensorator and unit constraint,
`mathlib_associator_unitor_naturality` for the associators and unitors of `⊙`.

*S5°* (the coevaluations): they travel to the front by the pseudonaturality 2-cells of `R` and the tensorators and
are placed in the order `((C'_R ⊗ C'_S) ⊗ C'_P)` through Stay's `ρ`, `R_{(R•_I)}` and `ρ_{I,I}` (the mirror of `λ`,
`L_{(L•_I)}`, `λ_{I,I}`); both sides agree up to the order in which the two coevaluations pass a common factor (S3°, S4°),
the grouping in which `C'_P` passes the pair `S`, and the point at which `C'_P` and `C'_S` pass each other.

*S6°* (the evaluations and the braidings): `E'_P` travels to the end first through the outer braiding `b_{R',R}` of
`Sh°` (the (k4°) cell `b_{(U,φ)}` at `φ = (E'_P ⊗ U_P) ⊙ L_P`), then `E'_S` through the braiding `b_{R',W^{mir}}` of the
mirrored two-block cyclic shift `P^{mir}_{R,P}` (the (w4°) cell); on the right side `E'_S` first, then `E'_P` through
the braiding of `P^{mir}_{R,S}`; the pseudonaturality 2-cells of `b` at the factors carrying the evaluations, at the
1-cells changing the block and at the associators rebracketing it are related by
`lem_strong_trans_naturality_composite` (1), (2) and `lem_braiding_naturality_2cell_natural`; the moves `L_{(f)}`,
`L_{(E')}`, Stay's `λ` varied along `a`, `υ_I` and `R_{(R_I)}` placing the evaluations in the order
`((E'_S ⊗ E'_P) ⊗ E'_R)` agree as in S5°.

*S7°* (the residue — THE STEP THAT RESTS ON THE BLOCKED NODE `gurski_osorno_cor_coherenceset`): what remains is an
equation between two composites of constraint 2-cells between the same two coherence 1-cells on the strands
`A_i`, `A_i'`, `I` in which no generating box occurs — the two assemblies of the mirrored three-block cyclic shift
`P^{(3)mir}_{[1]}` from `a`, `a⁻¹`, `η_a`, `ε_a`, `π`, `ρ`, `μ`, `λ`, `R`, `L` and their pseudonaturality 2-cells, the unit
constraints and tensorators at identity 1-cells, `υ_I`, the pseudonaturality 2-cells of `b` at coherence 1-cells,
`Sh°_R(a°_1)` and the associators and unitors of `⊙`. They agree by the consequence of Gurski–Osorno's coherence
theorem recorded in `gurski_osorno_cor_coherenceset` (blocked on `coord/HUMAN.md` question 1; vacuous under its
option (B)), exactly as on the lower side. A proof from the landed cells alone would be the mirror of whatever
closes the lower residue: an explicit computation with the pentagonator `π`, the modification axioms of `R`, `S`,
the pseudonaturality of `a`, `L`, `R` and the unit cells, in the way `lem_cyclic_shift_braiding_compat_mirror` assembles
the two-block shift; it is not attempted here.

*S8°* (all `j`; the `Sh`-form): S1°-S7° use nothing about `j` but the index conventions of
`def_shadow_three_block_necklace_upper`, so the claim holds for `j = 1, 2, 3` (the instances at
`(dS, dP, dR, N, Q, M)`, `(dP, dR, dS, Q, M, N)`); the `Sh`-form follows by composing both sides on the left with the
invertible `β_{W_1}⁻¹ = (closedTransport dR dS dP M N Q).inv : Cl_1 ⇒ Cl°_1` (`mathlib_nat_iso`). The mirror enters only
through the cells (fixed by `def_shadow_three_block_necklace_upper`) and, in S8°, through `β`. ∎ -/
theorem openingsAgreeMirror :
    (kappaTopMirror dR dS dP M N Q).hom ≫ (omegaTopMirror dR dS dP M N Q).hom =
      (closedAssocMirror dR dS dP M N Q).hom ≫ (kappaBotMirror dR dS dP M N Q).hom ≫
        (omegaBotMirror dR dS dP M N Q).hom := by
  simp only [
    kappaTopMirror, kappaBotMirror, kappaMirror, omegaTopMirror, omegaTopOpenMirror, omegaTopOpenRestMirror,
    omegaTopCloseMirror, innerOpenMirror, omegaBotMirror, omegaBotOpenMirror, omegaBotOpenRestMirror,
    omegaBotCloseMirror, omegaBotTailMirror, bicategoricalIsoComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Bicategory.Strict.associator_eqToIso, Iso.trans_assoc, Iso.trans_refl,
    Iso.refl_trans, eqToIso_trans, eqToIso_refl, (isCast_k1Mirror _ _ _ _).eq_eqToIso_choose,
    (isCast_k2Mirror _ _).eq_eqToIso_choose, (isCast_k5Mirror _).eq_eqToIso_choose,
    (isCast_k6Mirror _ _).eq_eqToIso_choose, (isCast_k8Mirror _ _ _).eq_eqToIso_choose,
    (isCast_k9Mirror _ _).eq_eqToIso_choose, (isCast_k11Mirror _ _ _).eq_eqToIso_choose,
    (isCast_k12Mirror _ _ _).eq_eqToIso_choose, (isCast_k14Mirror _ _).eq_eqToIso_choose,
    (isCast_k16Mirror _ _).eq_eqToIso_choose, (isCast_k18Mirror _).eq_eqToIso_choose,
    (BraidedMonoidalBicategory.isCast_runitInvTensor _ _).eq_eqToIso_choose,
    (isCast_pentagonInvPairMirror _ _ _ _).eq_eqToIso_choose, (isCast_leftTwoUnitorAssocInv _ _).eq_eqToIso_choose,
    isCast_unitorsAgreeIso.eq_eqToIso_choose, (isCast_blockUnitMerge _ _).eq_eqToIso_choose,
    (isCast_w1Mirror _ _ _ _).eq_eqToIso_choose, (isCast_w9Mirror _ _).eq_eqToIso_choose,
    (isCast_w11Mirror _ _ _).eq_eqToIso_choose, (isCast_w12Mirror _ _ _).eq_eqToIso_choose,
    (isCast_closeOpenMirror _ _).eq_eqToIso_choose, (isCast_strandShiftFirstMirror _ _ _ _ _ _).eq_eqToIso_choose,
    (isCast_compTensorLeftId _ _ _).eq_eqToIso_choose, (isCast_tensorIdCompRight _ _ _).eq_eqToIso_choose,
    (isCast_tensorIdCompLeft_assocInv _ _).eq_eqToIso_choose, (isCast_tensorIdCompLeft_assoc _ _).eq_eqToIso_choose,
    (isCast_omegaBotOpen_tensorIdCompLeft dR dS dP N Q).eq_eqToIso_choose,
    (isCast_omegaBotTail_tensorIdCompLeft₂ dR dS dP).eq_eqToIso_choose,
    (isCast_blockInterchange_assoc_fst _ _ _ _).eq_eqToIso_choose,
    (isCast_blockInterchange_assoc_snd _ _ _ _).eq_eqToIso_choose, (isCast_tensorLeftComp _ _ _).eq_eqToIso_choose,
    (isCast_tensorRightComp _ _ _).eq_eqToIso_choose, (isCast_tensorLeftComp₃ _ _ _ _).eq_eqToIso_choose,
    (isCast_omegaTopTailMirror _ _ _).eq_eqToIso_choose, (isCast_evalTailMirror _ _ _).eq_eqToIso_choose,
    (isCast_omegaBotRebracketFrontMirror _ _ _ _ _ _).eq_eqToIso_choose,
    (isCast_omegaBotRebracketBackMirror _ _ _ _ _ _).eq_eqToIso_choose,
    (isCast_closedAssocMirror _ _ _ _ _ _).eq_eqToIso_choose, xtb_whiskerLeftIso_eqToIso, xtb_whiskerRightIso_eqToIso,
    xtb_eqToIso_symm, xtb_whiskerRightIso_refl, xtb_whiskerLeftIso_trans, xtb_whiskerRightIso_trans,
    xtb_map₂Iso_prod_trans_refl, xtb_map₂Iso_prod_refl_trans, xtb_map₂Iso_prod_eqToIso_refl,
    xtb_map₂Iso_prod_refl_eqToIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    eqToIso.hom, Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map, Iso.prod_hom, Category.assoc, eqToHom_trans_assoc]
  exact shadowThreeBlockOpeningsAgreeMirror_S7 dR dS dP M N Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Cattrace.ShadowDatum
