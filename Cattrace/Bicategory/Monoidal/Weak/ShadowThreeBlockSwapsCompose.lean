import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Lower
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.TransportBot
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.TransportTop
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.LevelIdentity
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.IntrinsicCompose

/-!
# (Σ) over a fully weak symmetric monoidal bicategory: the three transported swaps compose

DAG node `lem_shadow_three_block_swaps_compose_lower_weak`, the WEAK TWIN (`dag/README.md`, the `_weak` rule; the maintainer's ruling of
2026-11-12: a twin because the quasistrict proof is a cast erasure) of `lem_shadow_three_block_swaps_compose_lower`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose`, `Cattrace.ShadowDatum.swapsCompose`). The agent's statement for
Figure 6.14 (`fig:shadow_isomorphism_assoc`, the region `C1 → B1 → B2 / C1 → B2`; `literature/iterated_traces-src/iterated_traces.tex`
line 1111: the paper asserts "all regions in these diagrams commute by the naturality of the monoidal symmetry map and the unit maps"
and draws no cells), over `Cattrace.SymmetricMonoidalBicategoryWeak` (`def_symmetric_monoidal_bicategory_weak`; Stay's Definitions 6.3
and 6.10 as the paper recalls them, `literature/stay-compact-closed-bicategories/src/ccb.tex`: braiding 1119-1121, hexagon modifications
`R`, `S` 1122-1180, pentagonator 703-720, syllepsis `ν` 1942-1954 with its axioms, symmetry axiom 2088-2126), every constraint a GENUINE
cell, none a cast. The 1-categorical template is the braided-category identity `c_{X⊗Y,Z} ; c_{Z⊗X,Y} = c_{X,Y⊗Z} ; ((c_{Y,Z} ; c_{Z,Y}) ⊗ X)`,
whose right factor is the identity exactly in a symmetric monoidal category: this is where the SYMMETRY of `B` enters the hexagon axiom
of Proposition 6.11.

The STATEMENT is the quasistrict `swapsCompose`'s text word for word with the class weakened (rule 5 keys by the binders): with the cells
of `def_shadow_three_block_necklace_lower` (`ShadowThreeBlockNecklace`: `necklaceThree = Φ_3^{[j]}`, `sigmaTop = σ^{top}_j`,
`sigmaBot = σ^{bot}_j`) and the partial openings `omegaTop = ω^{top}_j`, `omegaBot = ω^{bot}_j` (`ShadowThreeBlockOpening`), the
transported swaps `Σ^{top}_j := (ω^{top}_j)⁻¹ ; σ^{top}_j ; ω^{bot}_{j+2} : Φ_3^{[j]} ⇒ Φ_3^{[j+2]}` and `Σ^{bot}_j := (ω^{bot}_j)⁻¹ ; σ^{bot}_j ;
ω^{top}_{j+1} : Φ_3^{[j]} ⇒ Φ_3^{[j+1]}` (`sigmaThreeTop`, `sigmaThreeBot`: defs of the Defs module `Weak.ThreeBlockCanonical.Lower`,
`def_three_block_canonical_forms`, moved there from the quasistrict statement module with the same names, namespace and unfoldings
`(omegaTop …).symm ≪≫ sigmaTop … ≪≫ omegaBot …`) satisfy `Σ^{top}_1 = Σ^{bot}_1 ; Σ^{bot}_2` as 2-cells `Φ_3^{[1]} ⇒ Φ_3^{[3]}` of `B(I, I)`:
carrying the bottom block `P` past `S` and `R` at once equals carrying `(P, S)` past `R` and then `(R, P)` past `S`. Index conventions
(`(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`): `Φ_3^{[2]} = necklaceThree dS dP dR N Q M`, `Φ_3^{[3]} = necklaceThree dP dR dS Q M N`,
`Ψ^{bot}_3 = passengerBot dP dR dS Q M N` (the target of `sigmaTop`), `Ψ^{top}_2 = passengerTop dS dP dR N Q M` (the target of `sigmaBot`),
`ω^{bot}_3 = omegaBot dP dR dS Q M N`, `ω^{top}_2 = omegaTop dS dP dR N Q M`, `ω^{bot}_2 = omegaBot dS dP dR N Q M`, `σ^{bot}_2 = sigmaBot dS dP dR N Q M`,
`ω^{top}_3 = omegaTop dP dR dS Q M N`. The lower side is the paper's (`Sh_A(M) = C'_A ⊙ (M ⊗ U_{A'}) ⊙ b_{A,A'} ⊙ E'_A`); the mirror
dictionary is not used (the upper twin is G1's `Weak.ShadowThreeBlockSwapsComposeUpper`, `swapsComposeMirror_weak`).

## What the weak proof replaces

The quasistrict proof (its G1 part modules `G1Intrinsic`, `G1Compose`, `G1Transport*`, `G1Core*`, `G1Upper*`, `G1Lower*`, `G1SigmaDict`:
3249 lines) erases every structure cell but the pseudonaturality cells of `b` to casts under the local `MonoidalBicategory.strict` /
`isGrayMonoid` instances and uses G2's strand cells `swapTopBlock`, `swapBotBlock`, `unitSwap*` only through their cast facts (`isCast_*`)
— the erasures do not carry over (`SETUP.md` direction 3); the cells themselves are cast-free and MOVED under their names into
`Weak.ThreeBlockCanonical.CompatCells` (CANONICAL_FORMS v3 §2.2-§2.3, §14, §15; `def_three_block_compat_cells`). Over weak `B` every cell is
genuine: the tensorators and unit constraints of `⊗`, the pseudonaturality cells of `L`, `R`, `a`, `b`, Stay's `λ`, `μ`, `ρ`, `υ_I`, the
braid-unit cells (`BraidingUnit`, `lem_braiding_unit`), `Θ` (`cyclicShiftBraid`, `lem_cyclic_shift_braiding_compat`: `R`, `S`, `π`, `η_a`, `ε_a`,
the pseudonaturality of `a` and `b`, two components of `ν`) and the three-block braiding cell `Ξ` (`threeBlockXi`,
`lem_three_block_braiding_modification`, with one component of `ν`).

## Proof (the node's S1-S8), carried by the four lemma nodes

The proof is the composition of the four parts, exactly the `rw` chain of the landed quasistrict `swapsCompose` with the `_weak` names:
`lem_three_block_swaps_transport_bot` ((A), `stbs_transportA_weak`, two instances), `lem_three_block_swaps_transport_top` ((B),
`stbs_transportB_weak`), `lem_three_block_swaps_level_identity` (`stbs_level_weak`) and `lem_three_block_swaps_intrinsic_compose` ((C),
`stbs_intrinsic_compose_weak`) — the modules `Weak/ShadowThreeBlockSwapsCompose/{TransportBot, TransportTop, LevelIdentity, IntrinsicCompose}`,
this node's `lean.parts`. Design: G2's CANONICAL_FORMS.md v3.4 (`lean/.sandbox/G2/residue_design/`) §3 second table, §4.1, §14-§15; G4's
REVIEW.md §b, §d, §e; the node's steps:

* *S1* (both sides as lists of cells): `Σ^{top}_1` = the inverses of the (w1)-(w4) cells of `ω^{top}_1` (closing the pair `S` into the box
  `F := M ⊙ (T_S ⊙ N)` of the `R`-block), then the cells of `σ_{R,P}(F, Q)` — (s1) the unit cell `L•_I ⊙ b_{I,I} ≅ L•_I` of `lem_braiding_unit`
  and `b_{(C'_R, C'_P)}⁻¹`, (s2) `b_{((Q ⊗ 1_P), (F ⊗ 1_R))}⁻¹`, (s3) `Θ_{R,P}`, (s4) `b_{(E'_P, E'_R)}` and `b_{I,I} ⊙ L_I ≅ L_I` — then the
  (w1)-(w5) cells of `ω^{bot}_3`; `Σ^{bot}_1 ; Σ^{bot}_2` the analogous list twice with `G := N ⊙ (T_P ⊙ Q)`, `G' := Q ⊙ (T_R ⊙ M)`, `Θ_{R,S}` and
  `Θ_{S,P}`. Every cell is a tensorator or unit constraint, a pseudonaturality 2-cell of `L`, `R`, `a` or `b`, one of Stay's `λ`, `μ`, `ρ`, `υ_I`
  (`lem_unit_equivalences_agree`), a unit cell of `lem_braiding_unit`, a compatibility cell `Θ`, or an associator or unitor of `⊙`.
* *S2* (decomposition at the composite boxes, `lem_strong_trans_naturality_composite`, `braidNat_comp`): the (s2) cells at the composite
  boxes `F ⊗ 1_R`, `G ⊗ 1_S`, `G' ⊗ 1_P` are the pastings of the cells of `b` at the seven factors; the (s1)/(s4) cells paste with the cells at
  the passengers' coevaluation/evaluation factors to the cells at the compound coevaluations/evaluations.
* *S3* (interchange, `whisker_exchange`): both sides are sorted into the canonical order of levels (prefix; C-level; box level; strand
  level; E-level; suffix).
* *S4* (naturality of the moving cells in 2-cells: `braidNat_natural`, `StrongTrans.naturality_naturality`, `lem_tensorator_natural`,
  the associators of `⊙`; and the MODIFICATION AXIOM of `Θ` in the slot an opening changes by a 1-cell, `lem_cyclic_shift_braid_naturality`'s
  corollaries `cyclicShiftBraid_naturality_slotFirst` ((A), slot `R`) and `cyclicShiftBraid_naturality_slotSecond` ((B), slot `P`)): the
  (w)-cells of `ω` pass through the cells of `σ`, so that `Σ^{bot}_j = T^{bot}_j` and `Σ^{top}_1 = T^{top}_1` — the TRANSPORTS (A), (B):
  `σ^{bot}_1 ; ω^{top}_2 = ω^{bot}_1 ; T^{bot}_1` (`stbs_transportA_weak`, and at `(dS, dP, dR; N, Q, M)` for `j = 2`) and `σ^{top}_1 ; ω^{bot}_3 =
  ω^{top}_1 ; T^{top}_1` (`stbs_transportB_weak`), with the intrinsic swaps `T^{top}_1 = stbs_swapTopIntrinsic`, `T^{bot}_j = stbs_swapBotIntrinsic`
  of `CompatCells` (the `Ρ`-type word `threeBlockTgtA = (a• ⊙ b_{Y⊗Z,X} ⊙ a•) ⊙ a` at the three levels of the top swap, the word
  `stbs_botWord = b_{Z,X⊗Y} ⊙ a` at those of each bottom swap, `swapTopBlock` / `swapBotBlock` at the strand level, `unitSwap*` at the ends).
* *S5-S6* (the C-, box- and E-levels: the LEVEL IDENTITY, `Ξ = threeBlockXi` UNPRIMED at every level of the lower side — G3's correction
  of 2026-10-30, kept; `Ξ'` is the upper side's cell): at each level the two bottom swaps' naturality cells paste (`compNat`, up to the
  `⊙`-associators between `stbs_botWord Z X Y ⊙ stbs_botWord X Y Z` and `threeBlockSrcA X Y Z = Λ ⊙ a`) to the `Λ`-naturality cell `stbs_srcNat`,
  which the modification axiom of `Ξ` (`threeBlockXi_naturality`, Mathlib's `Modification.naturality`; `stbs_xiA_naturality`, `stbs_tgtNat_inv`
  of `CompatCells`) turns into the `Ρ`-naturality cell `stbs_tgtNat` of the top swap, conjugated by `Ξ ▷ a` at the level's source and target
  strand triples (`stbs_level_weak`): C-level `Ξ_{P⊗P',S⊗S',R⊗R'}` against `Ξ_{I,I,I}`, box level `Ξ_{R⊗P',P⊗S',S⊗R'}` against the C-level `Ξ`,
  E-level `Ξ_{R'⊗R,P'⊗P,S'⊗S}` against `Ξ_{I,I,I}` (the exact arguments the quasistrict Lean instantiates). THIS IS WHERE THE SYLLEPSIS
  ENTERS beyond `Θ`: `Ξ` contains `ν_{Y,Z}` (its cell (x5)), the only cell of the whole proof that is not available in a braided
  monoidal bicategory.
* *S7* (the strand-level residue): after the `Ξ ▷ a` of consecutive levels cancel, what remains is an equation between composites of
  structure 2-cells between the same coherence 1-cells — `Ξ_A` at the blocks after the boxes and at the E-blocks around `swapTopBlock`
  against the two `swapBotBlock`s, and `Ξ_{I,I,I}` with the unit cells at the prefix and the suffix — INSTANCE (Σ) of
  `lem_three_block_cyclic_shift_compat_weak`: `threeBlockSwapsResidue_weak : (swapsResidueTop R R' P P' S S').hom = (swapsResidueBot R R' P P' S S').hom`
  with its companions `threeBlockSwapsResiduePrefix_weak`, `threeBlockSwapsResidueSuffix_weak` (`Weak.ThreeBlockCanonical.SwapsResidue`, named
  sorries with the routes recorded there: (A) `gurski_osorno_cor_coherenceset`, (B) the sylleptic calculus from Stay's axioms; BLOCKED on the
  human's decision (A)/(B) in `coord/HUMAN.md`). The quasistrict proof discharged S7 by casts; weakly it is cited.
* *S8* (assembly): (C) `lem_three_block_swaps_intrinsic_compose` from the level identities and (Σ) with its Prefix/Suffix companions:
  `T^{top}_1 = T^{bot}_1 ; T^{bot}_2`; then `Σ^{top}_1 = T^{top}_1 = T^{bot}_1 ; T^{bot}_2 = Σ^{bot}_1 ; Σ^{bot}_2` after cancelling `(ω)⁻¹ ; ω`
  (`Iso.inv_hom_id_assoc`) — the quasistrict `swapsCompose`'s `rw` chain with the `_weak` names, below. Nothing but the index conventions
  depends on `j`. ∎

The theorem below is PROVED from the four parts (its `#print axioms` shows `sorryAx` through them until they are proved); the weak work
is in the parts, each a named `sorry` with its node's proof in its docstring.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- (Σ) for `j = 1` over the fully weak class: `Σ^{top}_1 = Σ^{bot}_1 ; Σ^{bot}_2` as 2-cells `Φ_3^{[1]} ⇒ Φ_3^{[3]}` (DAG node
`lem_shadow_three_block_swaps_compose_lower_weak`, CLAIM; `Σ^{bot}_2 = sigmaThreeBot dS dP dR N Q M`). The quasistrict `swapsCompose`'s
statement word for word with the class weakened; the mirror of G1's `swapsComposeMirror_weak`; the form that
`lem_shadow_rearrangement_cocycle_lower_weak` uses.

**Proof** (the module docstring, S1-S8): unfold `Σ^{top}_1 = (ω^{top}_1)⁻¹ ; σ^{top}_1 ; ω^{bot}_3` and `Σ^{bot}_j = (ω^{bot}_j)⁻¹ ; σ^{bot}_j ;
ω^{top}_{j+1}`; by the transport (B) `σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ; T^{top}_1`, so `Σ^{top}_1 = T^{top}_1`; by (C) `T^{top}_1 = T^{bot}_1 ;
T^{bot}_2`; by the transport (A) at `j = 1` and `j = 2`, `T^{bot}_j = (ω^{bot}_j)⁻¹ ; σ^{bot}_j ; ω^{top}_{j+1} = Σ^{bot}_j`. ∎ -/
theorem swapsCompose_weak :
    (sigmaThreeTop dR dS dP M N Q).hom =
      (sigmaThreeBot dR dS dP M N Q).hom ≫ (sigmaThreeBot dS dP dR N Q M).hom := by
  simp only [sigmaThreeTop, sigmaThreeBot, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [stbs_transportB_weak, Iso.inv_hom_id_assoc, stbs_intrinsic_compose_weak,
    reassoc_of% (stbs_transportA_weak dR dS dP M N Q), Iso.inv_hom_id_assoc, stbs_transportA_weak,
    Iso.inv_hom_id_assoc]

end Cattrace.ShadowDatum
