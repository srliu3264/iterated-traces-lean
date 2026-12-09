import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.ThreeFoldTwistingGamma1
import Cattrace.Paper.ThreeFoldTwistingGamma2
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetryViaBraiding
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.EquivalenceCancel
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.Final
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.Leaves

/-!
# The P_C-free residue of the left pentagon of Figure 7.2 (`lem_compare_3_shadows_rearrangement_compat`)

Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*, Figure `fig:compare_3_shadows`
(`literature/iterated_traces-src/II-comparing_sided_trace_to_symmetric.tex`; PDF Figure 7.2, p. 27), the pentagon
region with vertices `A3, B3, B4, A5, A4`, cited in the proof of Theorem 6.18 (lines 1278-1280: "The small regions
commute by naturality. All but one are immediate."). The paper gives no argument. DAG node
`lem_compare_3_shadows_pentagon` (G4) reduces the pentagon, by the naturality of every constraint cell in the 1-cell
occupying the position of the pair `Z₀ = C*_2 ⊙ C_5` that `P_C` cancels (its steps 1-6, the abstract core
`Cattrace.compareThreeShadows_pentagon_core`), to the equation between the two rearrangements with the pair carried along,
which is this node (G3): the one coherence equation of the region, stated nowhere in the literature.

## The words and the cells (G4's `Cattrace.Paper.CompareThreeShadowsPentagonWords`, namespace `Cattrace.TwoDualizableData`)

`B` is a symmetric monoidal bicategory, `A` a 2-dualizable 0-cell with data `d : TwoDualizableData A` (`A* = d.dual`,
`C = d.coev`, `E = d.ev`, `C* = d.coevDual`, `E* = d.evDual`, `T_A = d.T`, `T*_A = d.TStar`, the evaluation `P_C = d.coevCounit`),
`M N P : A ⟶ A`. Words are 1-cells `I → I`, composed diagrammatically (`≫`); `T = B(I, I)` is the monoidal category
`Cattrace.EndMonoidal` with `⊗ = ≫`, whose symmetry `β_` is `unitEndSymmetry` (`def_unit_endomorphism_symmetry`).
* `S = pentLS d M N P = ⟨M ⊙ D ⊙ N ⊙ T⟩` (`D = T_A ⊙ T*_A`, the triangles as 1-cells on the strand; boxes `C_1, M, (C_5, E_6,
  E*_b, C*_a), N, (C_c, E_d), b, E_x`), `Q = pentLQplus d M N P = ⟨⟨P⟩⟩ = E*_8 ⊙ b' ⊙ X_P ⊙ C*_2` (`d.dsh.obj P`);
  `A3 = pentLA3 = S ≫ Q`, `A4 = pentLA4 = Q ≫ S`; `B3 = pentLB3` the figure's node `B3` (`B3_left ⊙ C*_2 ⊙ C_5 ⊙ B3_right`).
* The pair `Z₀ = C*_2 ⊙ C_5 = d.coevDual ≫ d.coev : A ⊗ A* ⟶ A ⊗ A*`, a 1-cell that can occupy a *slot*.
* The frames, functors `(A ⊗ A* ⟶ A ⊗ A*) ⥤ (I ⟶ I)` acting on the slot: `𝔚_A = pentLFrameA` (`Z ⊗ C_1` under `C_1`'s
  strands: `𝔚_A(Z) = E*_8 ⊙ b' ⊙ X_P ⊙ R•_{A⊗A*} ⊙ (Z ⊗ C_1) ⊙ W'`) and `𝔚_B = pentLFrameB` (`F(Z) = a• ⊙ (Z ⊗ U_R) ⊙ a` with
  `F = − ⊗ (A ⊗ A*)`, `def_tensor_with_0_cell`: `𝔚_B(Z) = B3_left ⊙ F(Z) ⊙ B3_right`).
* `γ_T = (β_ S Q).hom : A3 ⟶ A4`, the symmetry of `T` (the pentagon module's `pentLGammaT`; `big_square` writes `γ` so).
* `pre = pentLPre d M N P : A4 ⟶ 𝔚_A(Z₀)`, the cells `(k1) ; (k2) ; u` of the node's statement: `S` opened
  (`pentLSOpen`: the splittings of `X_D`, `X_T` and the `(k2)`-cells of `L`), `C_5` carried before `M` and `C_1`, then the
  assembly `u` (`pairAssembly`: the transport `L_I⁻¹ ⇒ R_I⁻¹` of `lem_unit_equivalences_agree`, the pseudonaturality of
  `R` at `C*_2` solved along the equivalences (`lem_whisker_cancel_equivalence`), the tensorator and `1_{Z₀} ⊗ l_{C_1}`).
* `Ψ_Z = pentLPsi d M N P Z : 𝔚_A(Z) ≅ 𝔚_B(Z)` (`CompareThreeShadowsPentagonCells`), the slot-generic straightening (the
  node's (5)): the cells `(k3)-(k5)`,
  `(s1)-(s4)`, `κ_{A,A}(N,M)⁻¹` of the shadow rearrangement (`def_shadow_rearrangement_either_side`), `[G2]-[G6]` of
  `λ_esh` (`def_penumbra_maps_B`), the inverses of the cells of the family `σ` of `γ₂` (`def_3_fold_twisting_gamma2`:
  pseudonaturality cells of `b`, the syllepsis, the symmetry of `B(I, I)` as `lem_unit_endomorphism_symmetry_via_braiding`)
  taken at `T_A`, and the unit cells of `e_B⁻¹`, every cell taken with `Z` in the slot; natural in `Z` (`pentLPsi_natural`).
* `F-comp = pentLFComp d M N P : 𝔚_B(Z₀) ≅ B3`, the composition constraint of `F` at `(C*_2, C_5)` on the slot.
* `ρ' = pentLRho d M N P : A3 ≅ B3` (`Cattrace.Paper.CompareThreeShadowsPentagonCells`), the rearrangement of
  `lem_left_composite_eq_3_fold_twisting` step 10: the family `ρ_Z` of `γ₁` (`def_3_fold_twisting_gamma1`, `gamma1Slot`) taken
  at `Z = b ⊙ E_x ⊙ E*_8 ⊙ b' = pentLZ0 d` on the pair of strands `(C_c's A, C_1's A*)` between the second triangle and `P`
  (`pentLA3Open`), followed by the syllepsis `ν_{A*,A}` on the two pairs `b' ⊙ b` it produces and the unitors (`pentLRhoB`).

**Claim** (`compareThreeShadows_rearrangement_compat`): `ρ' = γ_T ; pre ; Ψ_{Z₀} ; F-comp` as 2-cells `A3 ⇒ B3` of `B(I, I)`.
In words: pulling the configuration `A3` apart by the rearrangement of `γ₁` (with the pair `C*_2 ⊙ C_5` in place) gives the
same 2-cell as exchanging the two closed blocks by the symmetry of `T`, assembling the pair into the slot, straightening
by the rearrangement of the shadow isomorphism, of `λ_esh` and of `γ₂⁻¹` with the pair carried along, and splitting the
pair by the constraint of `F`. Every factor is a constraint 2-cell of `B` or the symmetry of `B(I, I)`; no `P_C`, `I_C`,
`C_E`, `L_E` occurs. The pentagon (G4's `compareThreeShadows_pentagon`) is this equation composed with `P_C^{B3}`, through
`compareThreeShadows_pentagon_core` (`hres`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- **The P_C-free residue of the left pentagon of Figure 7.2** (DAG node `lem_compare_3_shadows_rearrangement_compat`;
Campbell–Ponto, Figure `fig:compare_3_shadows`, PDF Figure 7.2, the region `A3, B3, B4, A5, A4` with its single `P_C`
moved out by naturality, `lem_compare_3_shadows_pentagon` steps 1-6): `ρ' = γ_T ; pre ; Ψ_{Z₀} ; F-comp` as 2-cells
`A3 ⇒ B3` of `B(I, I)`, for the words and cells of the module docstring (`pentLRho`, `β_` of `Cattrace.EndMonoidal`,
`pentLPre`, `pentLPsi` at the pair `Z₀ = C*_2 ⊙ C_5 = d.coevDual ≫ d.coev`, `pentLFComp`).

**Proof** (the node's six steps). (1) *The families are explicit.* `ρ_Z` is the composite of `def_3_fold_twisting_gamma1`
with `Z` on the segment of `ccA` before `P` (stages (1)-(2): tensorators, `(k2)`-cells; (5a): the jumps `J` built from `ν⁻¹`,
`b_{(U,S)}` and the unit cell of `lem_braiding_unit`; (5b): `Ξ` of `lem_3_fold_braid_compat`; (4)⁻¹: tensorators,
`(k2)`-cells, `b_{(f,g)}`-moves), so `ρ' = ρ_{b ⊙ E_x ⊙ E*_8 ⊙ b'} ; ν_{A*,A} (twice) ; unitors`; `σ_Z` is the composite of
`def_3_fold_twisting_gamma2` with `Z` on the segment between `(C_c, E_d)` and `M`; `pre`, `Ψ_Z` are the composites fixed in
the statement (`κ_{A,A}`, `σ_{A,A}`, `κ⁻¹` of `def_shadow_rearrangement_either_side`, `[G2]-[G6]` of `λ_esh`, the unit cells
`u`, `e_B`). (2) *Kinds.* Every factor of either side is (α) an opening/closing cell (tensorator `χ^{±1}`, unit constraint
`ι^{±1}`, `(k2)`-cells of `L` and `R`, unitors and associators of `⊙`, the stacking cells `ω^{±1}` of
`lem_unit_endomorphism_symmetry_via_braiding`), (β) a pseudonaturality 2-cell `b_{(f,g)}^{±1}`, `L_f^{±1}`, `R_f^{±1}`,
`a_{(f,g,h)}^{±1}` at the boxes `C_1, C_5, C_c, E*_b, E*_8, M, N, P, E_6, E_d, C*_a, C*_7, C*_2` and the slot content `Z₀`
(carried along by `Ψ_{Z₀}`), or (γ) a coherence 2-cell between coherence 1-cells (hexagon modifications `R, S, π, λ, μ, ρ, ν`,
units and counits of `a, L, R, b`, the slide `τ_{X,Y} = b_{(X,Y)}` of `γ_T` read as (β)); no `P_C`, `C_E`, `I_C`, `L_E` occurs.
(3) *Normal form.* Let `Nk` be the necklace word of `A3` (sources `C_1, C_5, C_c, E*_b, E*_8` stacked at the front in `A3`'s
nesting, the boxes `M, N, P`, a coherence 1-cell `Π_{A3}`, the sinks at the end, as `W2` of `def_3_fold_twisting_gamma1` with
`Q` adjoined). By the interchange law (`whisker_exchange`) and the naturality of every (β)-cell in the boxes
(`braidNat_natural`, `lem_tensorator_natural`, `associator_naturality`/`unitor_naturality`, `StrongTrans.naturality_naturality`),
each side equals `κ_{A3} ; Λ ; κ_{B3}⁻¹` with `κ_{A3} : A3 ⇒ Nk`, `κ_{B3} : B3 ⇒ Nk'` the openings of
`def_3_fold_twisting_gamma1` (2) and (4) (with `Q` and `Z₀` carried along; `lem_slot_generic_cells_decompose`) and
`Λ : Nk ⇒ Nk'` a 2-cell between the coherence 1-cells `Π_{A3}`, `Π_{B3}` built from (γ)-cells only. (4) *The openings
agree.* On the left, `ρ'` is `κ ; Θ ; κ⁻¹` with `Z₀`'s block in place (`def_3_fold_twisting_gamma1` (6)), the extra `ν_{A*,A}` and
unitors being (γ)-cells; on the right, `γ_T = ω ; τ ; ω⁻¹` (`unitEndSymmetry_eq_stack_tau_unstack`), `pre = (k1) ; (k2) ; u`,
and `Ψ_{Z₀}` are of kinds (α)-(γ); their (α)- and (β)-cells, moved to the ends by (3), compose to the same `κ_{A3}`, `κ_{B3}`,
an opening being determined by the word it opens (each box reaches its place by the unique sequence of interchanges and
`(k2)`-cells, `bicategory` coherence for the unitors and associators; two orders of interchanges agree by the interchange
law). (5) *The residual identity* `Λ_L = Λ_R : Π_{A3} ⇒ Π_{B3}`: two 2-cells between the same coherence 1-cells on the strands
`A, A*` (`Π_{A3}` the braid word of the jumps of `γ₁` (5a) and of `(k4)-(s3)` of `γ_{M,N}`; `Π_{B3}` the braid word of `C2`'s
crossings `G2, G1` enlarged by the (B5) moves), built from the structure 2-cells of `B` only: equal by the coherence theorem
for symmetric monoidal bicategories (`gurski_osorno_cor_coherenceset`, on the set `{A, A*}`; the reduction to a set of
objects "via naturality" is (3)), or by the explicit hexagon/syllepsis computation of `lem_3_fold_braid_compat` (whose `Ξ` is
the (5b) part of `Λ_L`) and `lem_cyclic_shift_braiding_compat` (whose `Θ_{R,S}` is the `(s3)` part of `Λ_R`), compared cell by
cell. (6) Hence `ρ' = κ_{A3} ; Λ_L ; κ_{B3}⁻¹ = κ_{A3} ; Λ_R ; κ_{B3}⁻¹ = γ_T ; pre ; Ψ_{Z₀} ; F-comp`. ∎ -/
theorem compareThreeShadows_rearrangement_compat (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentLRho d M N P).hom =
      (β_ (pentLS d M N P) (pentLQplus d M N P)).hom ≫ pentLPre d M N P ≫
        (pentLPsi d M N P (d.coevDual ≫ d.coev)).hom ≫ (pentLFComp d M N P).hom :=
  compareThreeShadows_rearrangement_compat_of_bridges d M N P
    (rcL_openASlot d M N P ≪≫ rcL_RA d M N P ≪≫ (rcL_openAPent d M N P).symm)
    (rcL_openBSlot d M N P ≪≫ rcL_RB d M N P ≪≫ (rcL_openBPent d M N P).symm)
    (rcL_sideA_of_routes d M N P (rcL_RA d M N P) (rcL_g1sAOp d M N P) (rcL_hgA d M N P) (rcL_pentLnAOp d M N P) (rcL_hpA d M N P)
      (rcL_sideA_leaf d M N P))
    (rcL_xi_of_routes d M N P (rcL_RA d M N P) (rcL_RB d M N P) (rcL_xi_leaf d M N P))
    (rcL_sideB_of_routes d M N P (rcL_RB d M N P) (rcL_g1sBOp d M N P) (rcL_hgB d M N P) ((rcL_B3open d M N P).symm ≪≫ rcL_pentLnBOp d M N P)
      (rcL_hpB d M N P) (rcL_sideB_leaf d M N P))

end TwoDualizableData

end Cattrace
