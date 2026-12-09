import Cattrace.Paper.CompareThreeShadowsPentagonCore
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory

/-!
# The pentagon `A3-B3-B4-A5-A4` of Figure 7.2 (left comparison): the instance of the abstract core

DAG node `lem_compare_3_shadows_pentagon` (G4; G3's split in nine steps). Campbell–Ponto, *Iterated traces in
2-categories and Lefschetz theorems*, Figure `fig:compare_3_shadows` (`literature/iterated_traces-src/II-comparing_sided_trace_to_symmetric.tex`;
PDF Figure 7.2, p. 27), the region with vertices `A3, B3, B4, A5, A4` (arrows `A3 ↔γ B3`, `B3 →P_C B4`, `A5 ↔γ B4`,
`A4 →P_C A5`, `A3 ↔γ A4`), cited in the proof of Theorem 6.18, lines 1278-1280 ("The small regions commute by naturality.
All but one are immediate."); the one region of Figure 7.2 that is not an instance of naturality or of the interchange
law (`lem_left_composite_eq_3_fold_twisting` step 13, region (F10)).

CLAIM (the node): `ρ' ; P_C^{B3} = γ_T ; P_C^{A4} ; Ψ_1 ; e_B` as 2-cells `A3 ⇒ B4` of `B(I, I)`, every cell other than the two
`P_C` a constraint composite or the Eckmann–Hilton symmetry of `B(I, I)`; written out,
`ρ' ; (F-comp⁻¹_{C*_2,C_5} ; F(P_C))^ ; e_B = γ_T ; pre ; (P_C ⊗ 1_{C_1})^ ; Ψ_1 ; e_B`.

The words and cells are those of the generated parts `Cattrace.Paper.CompareThreeShadowsPentagonWords` (words, frames,
`pre`, `F-comp`, `e_B`) and `Cattrace.Paper.CompareThreeShadowsPentagonCells` (`ρ'`, `Ψ_Z` and its naturality, built on the
designer's braid-compatibility lemmas) (the interface `PENTAGON_L_INTERFACE.md`, fixed with the node's steps 1-4): `pentLS = S` (the first shadow `⟨M ⊙ N⟩` with `D = T ⊙ T*`
after `M` and `T` after `N`), `pentLQplus = ⟨⟨P⟩⟩`, `pentLA3 = S ≫ Q`, `pentLA4 = Q ≫ S`, `pentLB3`, `pentLB4` (the figure's
nodes), the frames `pentLFrameA` (`𝔚_A(Z) = E*_8 ⊙ b' ⊙ X_P ⊙ R⁻¹_{A⊗A*} ⊙ (Z ⊗ C_1) ⊙ W'`, the slot under `C_1`'s strands) and
`pentLFrameB` (`𝔚_B(Z) = B3_left ⊙ F(Z) ⊙ B3_right`, `F = − ⊗ (A ⊗ A*)`) as functors `(A ⊗ A* ⟶ A ⊗ A*) ⥤ (I ⟶ I)` whose
`map` is the action on the slot, `pentLA5 = 𝔚_A(1)`, `pentLRho = ρ'` (the family of `def_3_fold_twisting_map`'s `γ₁` at
`b ⊙ E_x ⊙ E*_8 ⊙ b'` with the syllepsis), `pentLPre = pre = (k1) ; (k2) ; u`, `pentLPsi Z = Ψ_Z` (the slot-generic
straightening, natural in `Z`: `pentLPsi_natural`), `pentLFComp = F-comp` on the slot, `pentLEB = e_B`. Here:
`pentLGammaT = γ_T = (β_ S Q).hom`, the symmetry of `T = B(I, I)` (`Cattrace.EndMonoidal`, `unitEndSymmetry`; exactly as
`big_square` writes `γ`); `pentLPCA4 = P_C^{A4} = pre ; (P_C ⊗ 1_{C_1})^`; `pentLPCB3 = P_C^{B3} = (F-comp⁻¹ ; F(P_C))^ ; e_B`
(the shape of `twistStage3b`: `pairCancel d.coevDual d.coev d.coevCounit` whiskered, `def_3_fold_twisting_map`);
and the claim `compareThreeShadows_pentagon`, PROVED as the instance of `Cattrace.compareThreeShadows_pentagon_core`
(`Cattrace.Paper.CompareThreeShadowsPentagonCore`, the node's steps 5-7) at the residue
`lem_compare_3_shadows_rearrangement_compat` (G3, `Cattrace.Paper.CompareThreeShadowsRearrangementCompat`):
`ρ' = γ_T ; pre ; Ψ_{Z₀} ; F-comp`, the P_C-free content of the region, where the node rests (the residue's own `sorry`;
this module has none of its own).

Composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `I = unitObj B`, `A* = d.dual`, `R = A ⊗ A*`, `Z₀ = C*_2 ⊙ C_5 =
d.coevDual ≫ d.coev : R ⟶ R`, `P_C = d.coevCounit : Z₀ ⟶ 𝟙 R`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `γ_T := γ_{S,Q} : A3 ⇒ A4`, the symmetry of `T = B(I, I)` (the node's (1); `def_unit_endomorphism_symmetry`,
`Cattrace.EndMonoidal.unitEndBraidedCategory`: `(β_ X Y).hom = unitEndSymmetry X Y`) at the two closed blocks
`S = pentLS`, `Q = pentLQplus`; the figure's `γ : A3 ↔ A4`. -/
def pentLGammaT : pentLA3 d M N P ⟶ pentLA4 d M N P :=
  (β_ (pentLS d M N P) (pentLQplus d M N P)).hom

/-- `P_C^{A4} := pre ; (P_C ⊗ 1_{C_1})^ : A4 ⇒ 𝔚_A(Z₀) ⇒ 𝔚_A(1) = A5` (the node's (2), step 3): the opening `(k1) ; (k2)` and
the assembly `u`, then the evaluation `P_C = d.coevCounit` of `C ⊣ C*` acting on the slot of the `A`-frame under `C_1`'s
strands (`(pentLFrameA …).map`); the figure's `P_C : A4 → A5`. -/
noncomputable def pentLPCA4 : pentLA4 d M N P ⟶ pentLA5 d M N P :=
  pentLPre d M N P ≫ (pentLFrameA d M N P).map d.coevCounit

/-- `P_C^{B3} := (F-comp⁻¹_{C*_2,C_5} ; F(P_C))^ ; e_B : B3 ⇒ 𝔚_B(Z₀) ⇒ 𝔚_B(1) ⇒ B4` (the node's (3), step 2): the pair
`C*_2 ⊙ C_5`, adjacent in `B3` with the two strands `(M's A, E*_b's A*)` running past it, is cancelled by `P_C` carried by
`F = − ⊗ (A ⊗ A*)` (`def_tensor_with_0_cell`; as `ε_C = F_A(P_C)` in `lem_dual_triangle_compare`), the unit `F(1)` removed by
`e_B`; the figure's `P_C : B3 → B4`. Equal, by unfolding `pairCancel`, to `twistStage3b`'s shape
`B3left ◁ ((α_ _ _ _).inv ≫ (pairCancel d.coevDual d.coev d.coevCounit ▷ B3right) ≫ (λ_ _).hom)`. -/
def pentLPCB3 : pentLB3 d M N P ⟶ pentLB4 d M N P :=
  (pentLFComp d M N P).inv ≫ (pentLFrameB d M N P).map d.coevCounit ≫ (pentLEB d M N P).hom

/-- **The pentagon** (DAG node `lem_compare_3_shadows_pentagon`, CLAIM): `ρ' ; P_C^{B3} = γ_T ; P_C^{A4} ; Ψ_1 ; e_B` as
2-cells `A3 ⇒ B4` of `B(I, I)`.

**Proof** (the node's nine steps). 1. *Notation*: `Z₀ = C*_2 ⊙ C_5`, `P_C : Z₀ ⇒ 1`, `F = − ⊗ (A ⊗ A*)`, slots, the frames.
2. *The pair as a slot in `B3`*: `B3 = B3_left ⊙ F(C*_2) ⊙ F(C_5) ⊙ B3_right` (the two strands `M`'s `A`, `E*_b`'s `A*` over the
pair), `𝔚_B(Z) = pentLFrameB.obj Z`, `P_C^{B3} = (F-comp⁻¹ ; F(P_C))^ ; e_B = pentLPCB3`. 3. *The pair as a slot in `A4`*:
`(k1), (k2)` of `κ_{A,A}(M, T* ⊙ (N ⊙ T))` (`kappaLower`) and the assembly `u` give `pre : A4 ⇒ 𝔚_A(Z₀)` (`pentLPre`),
`𝔚_A(Z) = pentLFrameA.obj Z`, `A5 = 𝔚_A(1)`, `P_C^{A4} = pre ; (P_C ⊗ 1_{C_1})^ = pentLPCA4`. 4. *The slot-generic straightening*
`Ψ_Z : 𝔚_A(Z) ⇒ 𝔚_B(Z)` (`pentLPsi`), (i) `Ψ_1 = str ; σ_T⁻¹ ; e_B⁻¹` (its definition), (ii) natural in `Z`
(`pentLPsi_natural`; each cell of kinds (β)-(ε) natural in the 1-cell it transports: `braidNat_natural`,
`StrongTrans.naturality_naturality`, `tensorator_natural`, associator/unitor naturality, the interchange law). 5. *`P_C`
commutes with the straightening*: `(P_C ⊗ 1_{C_1})^ ; Ψ_1 = Ψ_{Z₀} ; F(P_C)^` (4 (ii) at `π = P_C`). 6. *The right side*:
`γ_T ; P_C^{A4} ; Ψ_1 ; e_B = γ_T ; pre ; Ψ_{Z₀} ; F(P_C)^ ; e_B = γ_T ; pre ; Ψ_{Z₀} ; F-comp^ ; P_C^{B3}`. 7. *THE RESIDUE*
(`lem_compare_3_shadows_rearrangement_compat`, G3; the P_C-free equation, where the node rests): `ρ' = γ_T ; pre ; Ψ_{Z₀} ;
F-comp^` as 2-cells `A3 ⇒ B3`; composing with `P_C^{B3}` gives the claim. Steps 5-7 are
`Cattrace.compareThreeShadows_pentagon_core` at `FA := pentLFrameA`, `FB := pentLFrameB`, `Ψ := pentLPsi`,
`hΨ := pentLPsi_natural`, `pc := d.coevCounit`, `gammaT := pentLGammaT`, `pre := pentLPre`, `fcomp := pentLFComp`,
`eB := (pentLEB).hom`, `rho := (pentLRho).hom` and `hres :=` the residue theorem of
`Cattrace.Paper.CompareThreeShadowsRearrangementCompat`: the proof below is that one application. 8. *Consistency with region (F13)*: `u ; Ψ⁰_{Z₀} = [rest]`
(`lem_slot_generic_cells_decompose` (i)). 9. *Remark*: the reduction uses no property of `P_C` beyond its type. ∎ -/
theorem compareThreeShadows_pentagon :
    (pentLRho d M N P).hom ≫ pentLPCB3 d M N P =
      pentLGammaT d M N P ≫ pentLPCA4 d M N P ≫ (pentLPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫
        (pentLEB d M N P).hom :=
  compareThreeShadows_pentagon_core (pentLFrameA d M N P) (pentLFrameB d M N P) (pentLPsi d M N P)
    (fun π => pentLPsi_natural d M N P π) d.coevCounit (pentLGammaT d M N P) (pentLPre d M N P)
    (pentLFComp d M N P) (pentLEB d M N P).hom (pentLRho d M N P).hom
    (compareThreeShadows_rearrangement_compat d M N P)

end TwoDualizableData

end Cattrace
