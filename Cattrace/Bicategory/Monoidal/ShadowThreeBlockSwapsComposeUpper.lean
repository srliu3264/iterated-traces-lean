import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.StrongTransNaturalityComposite
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1ComposeMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1TransportTopMirror
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1TransportBotMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Upper

/-!
# (Σ°): the three transported mirrored swaps compose (upper side, on the mirror functor)

DAG node `lem_shadow_three_block_swaps_compose_upper` (upper side; residue (Σ°) of
`lem_shadow_rearrangement_cocycle_upper`, step 5, the place where the symmetry of `B` enters the hexagon axiom of
Proposition 6.11 on the upper side; the agent's statement for Figure 6.14, `iterated_traces.tex` line 1111, PDF
p. 21, read through the mirror dictionary of `def_shadow_functor_either_side`). This module is G3's lower module
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose` read through the mirror, declaration by declaration,
with the suffix `Mirror`: with the cells of `def_shadow_three_block_necklace_upper` (`ShadowThreeBlockNecklaceUpper`:
`necklaceThreeMirror = Φ°_3^{[j]}`, `sigmaTopMirror = σ°^{top}_j`, `sigmaBotMirror = σ°^{bot}_j`) and the partial
openings `omegaTopMirror = ω°^{top}_j`, `omegaBotMirror = ω°^{bot}_j` (`ShadowThreeBlockOpeningUpper`), the
transported swaps are `Σ°^{top}_j := (ω°^{top}_j)⁻¹ ; σ°^{top}_j ; ω°^{bot}_{j+2} : Φ°_3^{[j]} ⇒ Φ°_3^{[j+2]}` and
`Σ°^{bot}_j := (ω°^{bot}_j)⁻¹ ; σ°^{bot}_j ; ω°^{top}_{j+1} : Φ°_3^{[j]} ⇒ Φ°_3^{[j+1]}` (`sigmaThreeTopMirror`,
`sigmaThreeBotMirror` below), and the claim is `Σ°^{top}_1 = Σ°^{bot}_1 ; Σ°^{bot}_2` as 2-cells
`Φ°_3^{[1]} ⇒ Φ°_3^{[3]}`. No transport `β : Sh° ≅ Sh` enters: the equation is between 2-cells of the mirrored
necklaces alone, so the `Sh°`-form is the claim itself (the node's CLAIM, as `lem_shadow_rearrangement_cocycle_upper`
step 5 uses it).

Labels (the node's LABELS paragraph): top/bot are the lower side's names read upside down. The mirror reverses the
tensor order, so the lower side's top block (the pair `A_j`, the last tensor factor of `Φ_3^{[j]}`) is the FIRST
tensor factor of `Φ°_3^{[j]}` and the lower side's bottom block the last; the lower side's "carrying the bottom
block `P` to the top past `S` and `R` at once" reads here "carrying the last block to the first place".

Index conventions (`(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`, as in the lower module): `Φ°_3^{[2]} =
necklaceThreeMirror dS dP dR N Q M`, `Φ°_3^{[3]} = necklaceThreeMirror dP dR dS Q M N`, `Ψ°^{bot}_3 =
passengerBotMirror dP dR dS Q M N` (the target of `sigmaTopMirror`), `Ψ°^{top}_2 = passengerTopMirror dS dP dR N Q M`
(the target of `sigmaBotMirror`), `ω°^{bot}_3 = omegaBotMirror dP dR dS Q M N`, `ω°^{top}_2 = omegaTopMirror dS dP dR
N Q M`, `ω°^{bot}_2 = omegaBotMirror dS dP dR N Q M`, `σ°^{bot}_2 = sigmaBotMirror dS dP dR N Q M`, `ω°^{top}_3 =
omegaTopMirror dP dR dS Q M N`.

The one `sorry` is `swapsComposeMirror`; its docstring carries the node's steps S1°-S8°. Step S7° (the strand-level
residue) rests on `gurski_osorno_cor_coherenceset`, held as blocked by the maintainer's ruling pending HUMAN.md
question 1; every other step is naturality, interchange and the modification axioms of `Ξ`, `Ξ'`
(`Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`: `threeBlockXi_naturality`, `threeBlockXi'_naturality`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- (Σ°) for `j = 1`: `Σ°^{top}_1 = Σ°^{bot}_1 ; Σ°^{bot}_2` as 2-cells `Φ°_3^{[1]} ⇒ Φ°_3^{[3]}` (DAG node
`lem_shadow_three_block_swaps_compose_upper`, CLAIM), `Σ°^{bot}_2 = sigmaThreeBotMirror dS dP dR N Q M`. The mirror
of `swapsCompose` (`ShadowThreeBlockSwapsCompose`), in the `Sh°`-form `lem_shadow_rearrangement_cocycle_upper`
step 5 uses; no transport `β` enters.

**Proof** (the node's steps S1°-S8°: the lower proof S1-S8 read through the mirror dictionary — tensor products
reversed, `a ↔ a⁻¹`, `L ↔ R`, `λ ↔ ρ`, `b_{X,Y} ↔ b_{Y,X}`, `R ↔ S`, `Θ ↔ Θ^{mir}`, each pseudonaturality 2-cell
replaced by its mirror). Strand pairs `X := A₃' ⊗ A₃`, `Y := A₂' ⊗ A₂`, `Z := A₁' ⊗ A₁` (first to last in
`Φ°_3^{[1]}`: `Z, Y, X`), `c_i := C'_i`, `β_i := 1_i ⊗ f_i`, `e_i := E'_i`.

*S1°* (the two sides as lists of cells): `Σ°^{top}_1` is the inverse of the cells (w1°)-(w5°) of `ω°^{top}_1`
(`omegaTopMirror`), then the cells (s1°)-(s4°) of `σ°_{R,P}(M ⊙ (T_S ⊙ N), Q)` (`sigmaMirror`: (s1°) the unit cell
`R•_I ⊙ b_{I,I} ≅ R•_I` (`braidUnitRunitInvIso`; `lem_braiding_unit` (2b) through `υ_I`) and the pseudonaturality
2-cell of `b` at `(C'_P, C'_R)`, (s2°) that at `(1_P ⊗ Q, 1_R ⊗ F)` with `F := M ⊙ (T_S ⊙ N)`, (s3°)
`Θ^{mir}_{R,P}` (`cyclicShiftMirrorBraid`, `lem_cyclic_shift_braiding_compat_mirror`), (s4°) that at `(E'_R, E'_P)`
and `b_{I,I} ⊙ R_I ≅ R_I` (`braidUnitRunitIso`)), then (w1°)-(w5°) of `ω°^{bot}_3` (`omegaBotMirror dP dR dS Q M N`).
`Σ°^{bot}_1 ; Σ°^{bot}_2` is the analogous list twice, with (s1°) at `(C'_S, C'_R)`, (s3°) `Θ^{mir}_{R,S}`, (s4°) at
`(E'_R, E'_S)`, then (s1°) at `(C'_P, C'_S)`, (s3°) `Θ^{mir}_{S,P}`, (s4°) at `(E'_S, E'_P)`. Every cell is of the
kinds listed in the lower S1 (tensorators `χ`, unit constraints `ι`, pseudonaturality 2-cells of `L`, `R`, `a`,
`b`, Stay's `λ`, `μ`, `ρ`, `υ_I`, the unit cells, `Θ^{mir}` — built from `S`, `R`, `π`, `η_a`, `ε_a`, the
pseudonaturality of `a` and `b` and two components of `ν` —, associators and unitors of `⊙`, whiskered by
identities), `Θ^{mir}` in place of `Θ`.

*S2°* (decomposition at the composite boxes; `lem_strong_trans_naturality_composite` (1), `iterNat_comp`): the
three (s2°) cells, pseudonaturality 2-cells of `b` at the composite boxes `1 ⊗ F`, `1 ⊗ G`, `1 ⊗ G'` (`G := N ⊙
(T_P ⊙ Q)`, `G' := Q ⊙ (T_R ⊙ M)`; seven-fold composites `f ⊙ R• ⊙ (U ⊗ C') ⊙ a• ⊙ (E' ⊗ U) ⊙ L ⊙ f'` tensored on
the left with a unit 1-cell), decompose into the cells at the seven factors, with the tensorators
(`mathlib_pseudofunctor_associator`) in the mirror unit-strand form (`lem_tensor_unit_interchange_assoc`); the (s1°)
cell at `(C'_P, C'_R)` and the cell at the factor `1_R ⊗ (U ⊗ C'_S)` paste, by the same lemma read backwards once
(w2°) has placed `c₂` next to `c₁` (S4°), to the cell at the compound coevaluation `c₁ ⊗ c₂`; likewise at the
evaluations. After S2° every cell acts at a single generating 1-cell or at a constraint 1-cell.

*S3°* (interchange, `whisker_exchange`; the lower S3 verbatim): both sides reordered into the levels (i) splittings,
(ii) C-level with the unit cells at the prefix `R•_I ⊙ (R•_I ⊗ U_I)`, (iii) box level, (iv) P-level (the
`Θ^{mir}`'s and (w5°)), (v) E-level with the unit cells at the suffix `(R_I ⊗ U_I) ⊙ R_I`; the second swap's cells
moved back to the level of the first swap's.

*S4°* (naturality and transport of `σ°` through `ω°`; `braidNat_natural` of `lem_braiding_naturality_2cell_natural`,
`StrongTrans.naturality_naturality` / `iterNat_naturality` for composite factors, `lem_tensorator_natural`,
`mathlib_associator_unitor_naturality`): the (w°)-cells pass through the swaps' cells. After S2°-S4° each side is
the list of the pseudonaturality 2-cells of `b` at the three coevaluations, boxes and evaluations for the
braidings of its swaps, the unit cells, and strand-level cells. Because the tensor order is reversed, the braiding
patterns exchange roles with the lower side: after the C-level the left side's braiding is of the type `Ρ'` (one
block past two, compounds on the left) and the right side's of the type `Λ' = b_{Z⊗X,Y} ⊙ a• ⊙ b_{Y⊗Z,X}`, the
1-cells of the mirror cell `Ξ'` (`threeBlockSrc'`, `threeBlockTgt'`); after the mirrored cyclic shifts the
patterns are those of `Ξ` (`Ρ`, `Λ`, compounds on the right).

*S5°* (the C-level and the box level): the lower S5 with `Ξ'` in place of `Ξ`. The C-level cell of the left side is
the naturality cell of `Ρ'` at the 1-cell `(c₁, c₃, c₂) : (I, I, I) → (Z, X, Y)` of `B³`, the right side's cells
paste to that of `Λ'` (vertical composite of transformations, `lem_strong_trans_naturality_composite`); the
modification axiom of `Ξ'` (`threeBlockXi'_naturality`, `lem_three_block_braiding_modification`, Mathlib
`Modification.naturality`) at `(c₁, c₃, c₂)` makes the two C-levels agree up to the strand-level cell `Ξ'_{Z,X,Y}`
(after the C-level) and the unit-level cell `Ξ'_{I,I,I}` (at the prefix, with the unit cells). The box level is the
same at `(β₁, β₃, β₂)`, exchanging `Ξ'` at the box sources for `Ξ'` at the box targets. This is where the syllepsis
enters: `Ξ'` contains `ν` (its cell (x5)').

*S6°* (the E-level): the lower S6 with `Ξ` in place of `Ξ'`. After the mirrored cyclic shifts the braidings are of
the types `Ρ` (left) and `Λ` (right) at the strand pairs `A_i ⊗ A_i'`, and the E-level cells are the
pseudonaturality 2-cells of `b` at the 1-cell `(e₂, e₃, e₁) : → (I, I, I)` of `B³` for them; the modification axiom
of `Ξ` (`threeBlockXi_naturality`) at `(e₂, e₃, e₁)` makes the two E-levels agree up to `Ξ` at the strands before
the evaluations and `Ξ_{I,I,I}` at the suffix (with the unit cells `b_{I,I} ⊙ R_I ≅ R_I`).

*S7°* (the strand-level residue) — **the step resting on `gurski_osorno_cor_coherenceset` (blocked)**: what
remains is an equation between two composites of constraint 2-cells between the same coherence 1-cells on the
strands `A_i`, `A_i'`, `I`, with no generating 1-cell: the `Θ^{mir}` cells transported by the (w4°), (w5°) cells
into cells between the mirrored three-block cyclic shifts `P^{(3)mir}` (`cyclicShiftThreeMirror`), the unit
cells, `Ξ'`, `Ξ` at the strands and at `I`. They agree by the consequence of Gurski–Osorno's coherence theorem
recorded in `gurski_osorno_cor_coherenceset`, exactly as on the lower side; under HUMAN.md question 1 option (B)
it is an equation between composites of pseudonaturality 2-cells of `b` at braidings and `ν`-cells, to be checked
directly (no landed cell states it: the three-block cyclic-shift compatibility is not a node).

*S8°* (assembly, all `j`): composing S2°-S7°, `Σ°^{top}_1` and `Σ°^{bot}_1 ; Σ°^{bot}_2` are the same list of cells
in the canonical order of S3°, level by level, hence equal as 2-cells `Φ°_3^{[1]} ⇒ Φ°_3^{[3]}`; nothing but the
index conventions of `def_shadow_three_block_necklace_upper` depends on `j = 1`. No transport `β` is needed. ∎ -/
theorem swapsComposeMirror :
    (sigmaThreeTopMirror dR dS dP M N Q).hom =
      (sigmaThreeBotMirror dR dS dP M N Q).hom ≫ (sigmaThreeBotMirror dS dP dR N Q M).hom := by
  simp only [sigmaThreeTopMirror, sigmaThreeBotMirror, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [stbsm_transportTop, Iso.inv_hom_id_assoc, stbsm_intrinsic_compose, reassoc_of% (stbsm_transportBot dR dS dP M N Q),
    Iso.inv_hom_id_assoc, stbsm_transportBot, Iso.inv_hom_id_assoc]

end Cattrace.ShadowDatum
