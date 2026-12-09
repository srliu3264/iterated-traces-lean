import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsPentagonRightCells
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.ThreeFoldTwistingGamma1
import Cattrace.Paper.ThreeFoldTwistingGamma2
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetryViaBraiding
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat
import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.Final

/-!
# The P_C-free residue of the right pentagon, the mirror of Figure 7.2 (`lem_compare_3_shadows_rearrangement_compat_right`)

Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*, proof of Theorem 6.18, line 1286 ("The
comparison of the 3-fold twisting map and the other composite in eq:big_square is similar"), read with lines 1278-1280
("The small regions commute by naturality. All but one are immediate.") and Figure `fig:compare_3_shadows`
(`literature/iterated_traces-src/II-comparing_sided_trace_to_symmetric.tex`; PDF Figure 7.2, p. 27), whose pentagon
`A3, B3, B4, A5, A4` this region mirrors. The paper draws no figure for this side and gives no argument; the mirrored
figure, its vertices `A3', B3', B4', A5', A4'` and arrows are those of `lem_right_composite_eq_3_fold_twisting` (steps 1-3,
10-13). DAG node `lem_compare_3_shadows_pentagon_right` (G4) reduces the mirror pentagon, by the naturality of every
constraint cell in the 1-cell occupying the position of the pair `Z₀' = C*_7 ⊙ C_1` that `P_C` cancels (its steps 1-6, the
abstract core `Cattrace.compareThreeShadows_pentagon_core`), to the equation between the two rearrangements with the pair
carried along, which is this node (G3): the one coherence equation of the region, stated nowhere in the literature; the
mirror image of `lem_compare_3_shadows_rearrangement_compat` (`Cattrace.Paper.CompareThreeShadowsRearrangementCompat`).

## The words and the cells (G4's `Cattrace.Paper.CompareThreeShadowsPentagonRightWords` and
## `Cattrace.Paper.CompareThreeShadowsPentagonRightCells`, namespace `Cattrace.TwoDualizableData`)

`B` is a symmetric monoidal bicategory, `A` a 2-dualizable 0-cell with data `d : TwoDualizableData A` (`A* = d.dual`,
`C = d.coev`, `E = d.ev`, `C* = d.coevDual`, `E* = d.evDual`, `T_A = d.T`, `T*_A = d.TStar`, the evaluation `P_C = d.coevCounit`),
`M N P : A ⟶ A`. Words are 1-cells `I → I`, composed diagrammatically (`≫`); `T = B(I, I)` is the monoidal category
`Cattrace.EndMonoidal` with `⊗ = ≫`, whose symmetry `β_` is `unitEndSymmetry` (`def_unit_endomorphism_symmetry`). Strands:
`C_1`'s `A` (`mA` after `M`) and `A*`, `C_c`'s `A` and `A*`, `E*_8`'s `A*` and `A` (`pA` after `P`), `E*_b`'s `A*` and `A` (`nA`
after `N`), the `A*, A` re-emitted by `E*_y`; `R := A ⊗ A*`.
* `S = pentRS d M N P = ⟨M⟩ = C_1 ⊙ X_M ⊙ b ⊙ E_6` (`d.sh.obj M` word for word; boxes `C_1, M, b, E_6`),
  `Q_+ = pentRQplus d M N P = E*_y ⊙ b' ⊙ X_{T*} ⊙ X_N ⊙ X_D ⊙ X_P ⊙ C*_2` (the second shadow `⟨⟨N ⊙ P⟩⟩` with `T*_A` before `N`
  and `D = T_A ⊙ T*_A` between `N` and `P`, the triangles as 1-cells on the strand: the boxes `E*_y, b', (E*_b, C*_a), N,
  (C_c, E_d, E*_8, C*_7), P, C*_2`); `A3' = pentRA3 = S ≫ Q_+`, `A4' = pentRA4 = Q_+ ≫ S`; `B3' = pentRB3` the mirror figure's node
  `B3'` (`B3'_left ⊙ C*_7 ⊙ C_1 ⊙ B3'_right`: `B3'_left` the events `C_c, E*_8`, `B3'_right` the events `M, E*_b, N`, the crossings,
  `E_6` on `(c1A*, mA)`, `E*_y` re-emitting the pair, `E_d, P`, `C*_2` on `(pA, eyA*)`, `C*_a` on `(eyA, ebA*)`).
* The pair `Z₀' = C*_7 ⊙ C_1 = d.coevDual ≫ d.coev : A ⊗ A* ⟶ A ⊗ A*`, a 1-cell that can occupy a *slot* (`C*_7` the `C*` of
  the second `D`'s `T*_A`, `C_1` the `C` of `S`).
* The frames, functors `(A ⊗ A* ⟶ A ⊗ A*) ⥤ (I ⟶ I)` acting on the slot: `𝔚'_A = pentRFrameA` (a *bare* slot, `C*_7 : R → I`
  and `C_1 : I → R` meeting at `I` with no strand passing: `𝔚'_A(Z) = W'_+ ⊙ (1 ⊗ C*_2) ⊙ R_R ⊙ Z ⊙ X_M ⊙ b ⊙ E_6`, with
  `W'_+ = pentRWplus` the opened block `Q_+` without its sinks `C*_2`, `C*_7`, on the stack `[ccA, e8A*, pA, eyA*]`) and
  `𝔚'_B = pentRFrameB` (`F(Z) = a• ⊙ (Z ⊗ U_R) ⊙ a` under the two strands `R = (e8A, ccA*)`, `F = − ⊗ (A ⊗ A*)` of
  `def_tensor_with_0_cell`: `𝔚'_B(Z) = B3'_left ⊙ F(Z) ⊙ B3'_right`).
* `γ_T = (β_ S Q_+).hom : A3' ⟶ A4'`, the symmetry of `T` (the pentagon module's `pentRGammaT`; `big_square` writes `γ` so),
  carrying the second factor to the first place (the node's (1)).
* `pre' = pentRPre d M N P : A4' ⟶ 𝔚'_A(Z₀')` (the node's (2), step 3): `Q_+` opened into its events (`pentRQplusOpen`:
  `upperTriangleOpen`, `tensorRightComp`, `lowerTriangleOpen`), `C*_7` carried after `P` and after `C*_2` (`pentRPreStep1`,
  `pentRPreStep2`: `sinkBottomPast`, `sinkTopEmptyPast`) so that `C*_7 ⊙ C_1` stand side by side with no strand passing, then
  `C*_2`'s top pair un-nested onto the pair `R` (`topSinkUnnest`: Stay's `ρ`, the naturality of `a•`, the unit constraint — in
  the role of the node's `u'`).
* `Ψ'_Z = pentRPsi d M N P Z : 𝔚'_A(Z) ≅ 𝔚'_B(Z)`, the slot-generic straightening (the node's (5)): the cells that
  `lem_right_composite_eq_3_fold_twisting` steps 10, 12, 13 name for `str' ; σ'_{T*}⁻¹` — the inverses of the cells of `u'`,
  `(k5')`, `(s1')-(s4')`, `κ'(P, N)⁻¹` of the upper-side rearrangement `γ_{N,P}` (`def_shadow_rearrangement_either_side`),
  `[G2]-[G6]` of `λ_esh` (`def_penumbra_maps_B`) at `P ⊙ (T*_A ⊙ N)`, the inverses of the cells of the family `σ'` of `γ₂`
  (`def_3_fold_twisting_gamma2`: pseudonaturality cells of `b`, the syllepsis, the symmetry of `B(I, I)` as
  `lem_unit_endomorphism_symmetry_via_braiding`) taken at `T*_A` on the segment of `P`'s strand, and the unit cells of
  `e'_B⁻¹` — every cell taken with `Z` in the slot; natural in `Z` (`pentRPsi_natural`). In the Cells module: the
  normalization of the `A'`-frame, the comparison of the braid words (`lem_pentagon_braid_compat_right`) whiskered, and
  the inverse normalization of the `B'`-frame.
* `F-comp = pentRFComp d M N P : 𝔚'_B(Z₀') ≅ B3'`, the composition constraint of `F` at `(C*_7, C_1)` acting on the slot
  (the tensorator and `lunitUnitIso`, `pairCancel`'s first two components).
* `ρ'' = pentRRho d M N P : A3' ≅ B3'`, the rearrangement of `lem_right_composite_eq_3_fold_twisting` step 11 (the node's (4)):
  the family `ρ'_Z` of `γ₁` (`def_3_fold_twisting_gamma1`, whose value at `Z = T_A` is `γ₁ : C1 ⇒ C2`) taken at
  `Z = b ⊙ E_6 ⊙ E*_y ⊙ b'` on the pair of strands `(M's A, C_1's A*)` on the segment between `M` and the triangle `(E*_b, C*_a)`,
  followed by the syllepsis `ν_{A*,A}` on the two pairs `b' ⊙ b` it produces and the unitors.

**Claim** (`compareThreeShadows_rearrangement_compat_right`): `ρ'' = γ_T ; pre' ; Ψ'_{Z₀'} ; F-comp` as 2-cells `A3' ⇒ B3'` of
`B(I, I)`. In words: pulling the configuration `A3'` apart by the rearrangement of `γ₁` (with the pair `C*_7 ⊙ C_1` in place)
gives the same 2-cell as exchanging the two closed blocks by the symmetry of `T`, opening `Q_+` and bringing `C*_7` next to
`C_1` in the bare slot, straightening by the rearrangement of the second shadow isomorphism, of `λ_esh` and of `γ₂⁻¹` with
the pair carried along, and splitting the pair by the constraint of `F`. Every factor is a constraint 2-cell of `B` or the
symmetry of `B(I, I)`; no `P_C`, `I_C`, `C_E`, `L_E` and no triangle 2-cell occurs. The mirror pentagon (G4's
`compareThreeShadows_pentagonRight`) is this equation composed with `P_C^{B3'}`, through `compareThreeShadows_pentagon_core`
(`hres`).

**Presentation.** The node fixes `pre'` as `(transport along b_{(U,−)}) ; (k1')-(k4') of κ'(N, P) ; u'` with `W'_+` the block
opened by `ShadowDatum.kappaMirror` (`E*_y`, `E*_8` stacked at the front). The Words module builds `pre'` and `W'_+` by the
generator's own opening of `Q_+` (its events, two sink moves, `topSinkUnnest`), as it does for the left pentagon; the two
openings differ by constraint cells (the bridge, recorded for `lem_right_composite_eq_3_fold_twisting` (F11'), (F13')),
and `Ψ'` is built on the same `W'_+`, so the claim is the node's CLAIM read on the Words module's presentation of `𝔚'_A`
(the node's step 3: "any other presentation of the cancelled pair differs from this one by constraint cells ..., which
change `pre'` or `Ψ'` by the same cells and leave the argument unchanged").

**Route (formalization, G3, 2026-10-30).** The theorem is proved below by assembling the modules of
`Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.*` (imported through `Final`, which carries the four conjugations in the squares' form): the reduction `compareThreeShadows_rearrangement_compat_right_of_bridges` (`Reduction`, proved) takes two bridges `𝔚'_A(Z₀') ≅ N'(Π'_A)`,
`𝔚'_B(Z₀') ≅ N'(Π'_B)` and three squares; the bridges are the opened-word bridges `rcR_RA`, `rcR_RB` (`BridgeA/Bridge`, `BridgeB/Bridge`: the slot-side
`N_full` stage, the braid-block comparison — `BetaA`'s Coxeter-normal-form chain, resp. two syllepsis cancellations — and the pentagon-side stage
backwards, all on the words with the slot `Z₀'` opened into its events, `OpenF`) conjugated by the openings `rcR_openASlot`, `rcR_openAPent`, `rcR_openBSlot`,
`rcR_openBPent`; the squares `rcR_sideA_of_routes`, `rcR_xi_of_routes`, `rcR_sideB_of_routes` (`SideA`, `Xi`, `SideB`, proved) reduce the three sides of
the pentagon to the four conjugations of the landed routes into the opened encoding (`rcR_conjG1rA`, `rcR_conjPentRnA`, `rcR_conjG1rB`, `rcR_conjPentRnB`:
the opened routes `rcR_g1rAOp` etc. of the `Conj*Steps` modules) and to three leaves (`Leaves`: `rcR_xi_leaf`, `rcR_sideA_leaf`, `rcR_sideB_leaf`,
equalities of two composites of engine moves on opened words — Route E's erase+sort instances). The named `sorry`s left below this module are those seven,
`rcR_betaSwap` (`BetaSwap`), `rcR_FComp_opened`, `rcR_pre_frame_opened` (`FrameOpen`), `rcR_RhoB_opened` (`RhoBOpen`), `rcR_openSlot_Xi`, `rcR_openPent_Xi`
(`XiOpen`), and the bookkeeping node the generated cells cite through `rebr`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- **The P_C-free residue of the right pentagon, the mirror of Figure 7.2** (DAG node
`lem_compare_3_shadows_rearrangement_compat_right`; Campbell–Ponto, line 1286 "similar", the mirror image of the region
`A3, B3, B4, A5, A4` of Figure `fig:compare_3_shadows`, PDF Figure 7.2, with its single `P_C` moved out by naturality,
`lem_compare_3_shadows_pentagon_right` steps 1-6): `ρ'' = γ_T ; pre' ; Ψ'_{Z₀'} ; F-comp` as 2-cells `A3' ⇒ B3'` of `B(I, I)`,
for the words and cells of the module docstring (`pentRRho`, `β_` of `Cattrace.EndMonoidal`, `pentRPre`, `pentRPsi` at the
pair `Z₀' = C*_7 ⊙ C_1 = d.coevDual ≫ d.coev`, `pentRFComp`); the right side runs
`A3' →γ_T A4' →pre' 𝔚'_A(Z₀') →Ψ'_{Z₀'} 𝔚'_B(Z₀') →F-comp B3'`.

**Proof** (the node's six steps, the mirror of `compareThreeShadows_rearrangement_compat`'s). (1) *The families are
explicit.* `ρ'_Z` is the composite of `def_3_fold_twisting_gamma1` with `Z` on the segment of `M`'s `A` between `M` and the
triangle `(E*_b, C*_a)` (where `C1` and `C2` carry `T_A = (C_5, E_6)`; its stages (2) and (4)⁻¹ transport that segment intact,
the cells acting on it being the (B5) moves `b_{(f,g)}` and tensorators), so `ρ'' = ρ'_{b ⊙ E_6 ⊙ E*_y ⊙ b'} ; ν_{A*,A} (twice) ;
unitors`; `σ'_Z` is the composite of `def_3_fold_twisting_gamma2` with `Z` on the segment of `P`'s strand between `P` and
`C*_a`'s lower input (transported intact by its stages (1') and (2')⁻¹); `pre'`, `Ψ'_Z`, `u'`, `e'_B` are the composites
fixed in the statement (the upper-side opening of `def_shadow_rearrangement_either_side`, `[G2]-[G6]` of `λ_esh`, the bare
slot). (2) *Kinds.* Both sides are 2-cells `A3' ⇒ B3'` whose factors are (α) opening/closing cells (tensorator `χ^{±1}`,
unit constraint `ι^{±1}`, the cells of `L` and `R`, unitors and associators of `⊙`, the stacking cells `ω^{±1}` of
`lem_unit_endomorphism_symmetry_via_braiding`), (β) pseudonaturality 2-cells `b_{(f,g)}^{±1}`, `L_f^{±1}`, `R_f^{±1}`,
`a_{(f,g,h)}^{±1}` at the boxes and at the slot content `Z₀' = C*_7 ⊙ C_1` (carried along by `Ψ'_{Z₀'}`), or (γ) pure
coherence 2-cells between coherence 1-cells (hexagon modifications, syllepsis, units and counits of `a, L, R, b`, the slide
`τ_{X,Y} = b_{(X,Y)}` of `γ_T` read as (β)); no evaluation or coevaluation occurs. (3) *Normal form.* By the interchange law
(`whisker_exchange`) and the naturality of the (β)-cells in the boxes (`braidNat_natural`, `lem_tensorator_natural`, the
naturality of `α_, λ_, ρ_`, `StrongTrans.naturality_naturality`), each side equals `κ_{A3'} ; Λ' ; κ_{B3'}⁻¹` with the
openings `κ` fixed by `def_3_fold_twisting_gamma1` (2), (4) read on the mirror words (with `Z₀'` carried along;
`lem_slot_generic_cells_decompose` for the cells at the composite slot, Lemmas A-C of `lem_penumbra_maps_B_natural`), and
`Λ'` a 2-cell between the coherence 1-cells `Π_{A3'}` and `Π_{B3'}` built from (γ)-cells only. (4) *The openings agree*, as in
step 4 of the left residue: on the left, `ρ''` is `κ ; Θ ; κ⁻¹` with `Z₀'`'s block in place, the extra `ν_{A*,A}` and
unitors being (γ)-cells; on the right, `γ_T = ω ; τ ; ω⁻¹` (`unitEndSymmetry_eq_stack_tau_unstack`), `pre'` and `Ψ'_{Z₀'}` are
of kinds (α)-(γ), and their (α)- and (β)-cells, moved to the ends by (3), compose to the same `κ_{A3'}`, `κ_{B3'}` — an
opening is determined by the word it opens, up to the interchange law and the coherence of unitors and associators
(`bicategory` coherence). (5) *The residual identity* `Λ'_L = Λ'_R : Π_{A3'} ⇒ Π_{B3'}`: two 2-cells between the same
coherence 1-cells on the strands `A, A*`, built from the structure 2-cells of `B` only: equal by the coherence theorem for
symmetric monoidal bicategories (`gurski_osorno_cor_coherenceset`, on the set `{A, A*}`), or alternatively by the explicit
hexagon/syllepsis computation of `lem_3_fold_braid_compat` (ii) and `lem_cyclic_shift_braiding_compat` (the upper-side `Θ`)
compared cell by cell. (6) Hence `ρ'' = κ_{A3'} ; Λ'_L ; κ_{B3'}⁻¹ = κ_{A3'} ; Λ'_R ; κ_{B3'}⁻¹ = γ_T ; pre' ; Ψ'_{Z₀'} ; F-comp`,
the claim. ∎ -/
theorem compareThreeShadows_rearrangement_compat_right (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRRho d M N P).hom =
      (β_ (pentRS d M N P) (pentRQplus d M N P)).hom ≫ pentRPre d M N P ≫
        (pentRPsi d M N P (d.coevDual ≫ d.coev)).hom ≫ (pentRFComp d M N P).hom := by
  exact compareThreeShadows_rearrangement_compat_right_of_bridges d M N P
    (rcR_openASlot d M N P ≪≫ rcR_RA d M N P ≪≫ (rcR_openAPent d M N P).symm)
    (rcR_openBSlot d M N P ≪≫ rcR_RB d M N P ≪≫ (rcR_openBPent d M N P).symm)
    (rcR_sideA_of_routes d M N P (rcR_RA d M N P) (rcR_g1rAOp d M N P) (rcR_hgA d M N P) (rcR_pentRnAOp d M N P) (rcR_hpA d M N P)
      (rcR_sideA_leaf d M N P))
    (rcR_xi_of_routes d M N P (rcR_RA d M N P) (rcR_RB d M N P) (rcR_xi_leaf d M N P))
    (rcR_sideB_of_routes d M N P (rcR_RB d M N P) (rcR_g1rBOp d M N P) (rcR_hgB d M N P) (rcR_pentRnBOp d M N P) (rcR_hpB d M N P)
      (rcR_sideB_leaf d M N P))

end TwoDualizableData

end Cattrace
