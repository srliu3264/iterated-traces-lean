import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.StrongTransNaturalityComposite
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1Compose
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1TransportA
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1TransportB
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Lower

/-!
# (Σ): the three transported swaps compose

DAG node `lem_shadow_three_block_swaps_compose_lower` (lower side; residue (Σ) of
`lem_shadow_rearrangement_cocycle`, the place where the symmetry of `B` enters the hexagon axiom of
Proposition 6.11; the agent's statement for Figure 6.14, `iterated_traces.tex` line 1111, PDF p. 21). With the
cells of `def_shadow_three_block_necklace_lower` (`ShadowThreeBlockNecklace`: `necklaceThree = Φ_3^{[j]}`,
`sigmaTop = σ^{top}_j`, `sigmaBot = σ^{bot}_j`) and the partial openings `omegaTop = ω^{top}_j`, `omegaBot = ω^{bot}_j`
(`ShadowThreeBlockOpening`), the transported swaps are `Σ^{top}_j := (ω^{top}_j)⁻¹ ; σ^{top}_j ; ω^{bot}_{j+2} :
Φ_3^{[j]} ⇒ Φ_3^{[j+2]}` and `Σ^{bot}_j := (ω^{bot}_j)⁻¹ ; σ^{bot}_j ; ω^{top}_{j+1} : Φ_3^{[j]} ⇒ Φ_3^{[j+1]}`
(`sigmaThreeTop`, `sigmaThreeBot` below), and the claim is `Σ^{top}_1 = Σ^{bot}_1 ; Σ^{bot}_2` as 2-cells
`Φ_3^{[1]} ⇒ Φ_3^{[3]}`: carrying the bottom block `P` past `S` and `R` at once equals carrying `(P, S)` past `R`
and then `(R, P)` past `S`. Index conventions (`(A₁, A₂, A₃) = (R, S, P)`, `(f₁, f₂, f₃) = (M, N, Q)`): `Φ_3^{[2]} =
necklaceThree dS dP dR N Q M`, `Φ_3^{[3]} = necklaceThree dP dR dS Q M N`, `Ψ^{bot}_3 = passengerBot dP dR dS Q M N`
(the target of `sigmaTop`), `Ψ^{top}_2 = passengerTop dS dP dR N Q M` (the target of `sigmaBot`), `ω^{bot}_3 =
omegaBot dP dR dS Q M N`, `ω^{top}_2 = omegaTop dS dP dR N Q M`, `ω^{bot}_2 = omegaBot dS dP dR N Q M`,
`σ^{bot}_2 = sigmaBot dS dP dR N Q M`, `ω^{top}_3 = omegaTop dP dR dS Q M N`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- (Σ) for `j = 1`: `Σ^{top}_1 = Σ^{bot}_1 ; Σ^{bot}_2` as 2-cells `Φ_3^{[1]} ⇒ Φ_3^{[3]}` (DAG node
`lem_shadow_three_block_swaps_compose_lower`, CLAIM), `Σ^{bot}_2 = sigmaThreeBot dS dP dR N Q M`.

**Proof** (node steps S1-S8). *S1*: both sides are lists of constraint cells (the (w)-cells and their inverses,
the (s1)-(s4) cells of the swaps: the unit cells of `lem_braiding_unit`, the pseudonaturality 2-cells of `b` at
the coevaluations, boxes and evaluations, `Θ` of `lem_cyclic_shift_braiding_compat`). *S2*
(`lem_strong_trans_naturality_composite`): the (s2) cells at the composite boxes are decomposed into cells
at the factors. *S3* (`whisker_exchange`): reorder into levels: splittings, C-level, box level, P-level,
E-level. *S4* (`braidNat_natural`, naturality of `L`, `R`, `a`, `χ`, associators): the (w)-cells pass through
the swaps' cells; the braidings become `Ρ_{X,Y,Z}` (left) and `Λ_{X,Y,Z}` (right) after the C-level and
`Ρ'`, `Λ'` after the cyclic shift. *S5*: the C-level and box-level cells of the two sides are the naturality
cells of `Ρ` and `Λ` at `(c₂, c₁, c₃)` and `(β₂, β₁, β₃)`; the modification axiom of `Ξ`
(`lem_three_block_braiding_modification`, `threeBlockXi_naturality`) exchanges them up to `Ξ` at the strands
and `Ξ_{I,I,I}` at the prefix — the only place where the syllepsis enters. *S6*: the E-level, with the mirror
modification `Ξ'` (`threeBlockXi'_naturality`) at `(e₁, e₃, e₂)`. *S7*: the strand-level residue (`Θ`'s
transported, unit cells, `Ξ`, `Ξ'` at strands and at `I`) is an equation between composites of structure
2-cells between the same coherence 1-cells, `gurski_osorno_cor_coherenceset`. *S8*: assembly; nothing
depends on `j`. ∎ -/
theorem swapsCompose :
    (sigmaThreeTop dR dS dP M N Q).hom =
      (sigmaThreeBot dR dS dP M N Q).hom ≫ (sigmaThreeBot dS dP dR N Q M).hom := by
  simp only [sigmaThreeTop, sigmaThreeBot, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [stbs_transportB, Iso.inv_hom_id_assoc, stbs_intrinsic_compose, reassoc_of% (stbs_transportA dR dS dP M N Q),
    Iso.inv_hom_id_assoc, stbs_transportA, Iso.inv_hom_id_assoc]

end Cattrace.ShadowDatum
