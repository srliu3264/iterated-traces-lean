import Cattrace.Paper.CompareThreeShadowsPentagonCore
import Cattrace.Paper.CompareThreeShadowsPentagonRightWords
import Cattrace.Paper.CompareThreeShadowsPentagonRightCells
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory

/-!
# The mirror pentagon `A3'-B3'-B4'-A5'-A4'` (right comparison): the instance of the abstract core

DAG node `lem_compare_3_shadows_pentagon_right` (G4's split in eight steps, the mirror of G3's split of
`lem_compare_3_shadows_pentagon`). Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*, proof of
Theorem 6.18, line 1286 ("The comparison of the 3-fold twisting map and the other composite in eq:big_square is similar")
read with lines 1278-1280 ("The small regions commute by naturality. All but one are immediate."): the paper draws no
figure for this side; the region is the mirror image of the pentagon `A3-B3-B4-A5-A4` of Figure `fig:compare_3_shadows`
(`literature/iterated_traces-src/II-comparing_sided_trace_to_symmetric.tex`; PDF Figure 7.2, p. 27), with vertices
`A3', B3', B4', A5', A4'` built in `lem_right_composite_eq_3_fold_twisting` (steps 1-3, 10-13; its region (F10')), the one
region of the mirror figure that is neither a definition nor an instance of naturality or of the interchange law.

CLAIM (the node): `ρ'' ; P_C^{B3'} = γ_T ; P_C^{A4'} ; Ψ'_1 ; e'_B` as 2-cells `A3' ⇒ B4'` of `B(I, I)`, every cell other than
the two `P_C` a constraint composite or the Eckmann–Hilton symmetry of `B(I, I)`; written out,
`ρ'' ; (F-comp⁻¹_{C*_7,C_1} ; F(P_C))^ ; e'_B = γ_T ; pre' ; P_C^ ; Ψ'_1 ; e'_B`. The pair cancelled is `Z₀' = C*_7 ⊙ C_1`
(`C*_7` the `C*` of the second `D`'s `T*_A`, `C_1` the `C` of `S = ⟨M⟩`), which in the `A'`-frame meets at `I` with no strand
passing (a bare slot) and in the `B'`-frame sits under the two strands `E*_8`'s `A`, `C_c`'s `A*` (`R = A ⊗ A*`).

The words and cells are those of the generated parts `Cattrace.Paper.CompareThreeShadowsPentagonRightWords` and
`…RightCells` (`pentRPsi`, `pentRPsi_natural`, `pentRRho`; the
interface `PENTAGON_R_INTERFACE.md`, fixed with the node's statement and steps 1-4): `pentRS = S = ⟨M⟩`
(`d.sh.obj M` word for word), `pentRQplus = Q_+ = E*_y ⊙ b' ⊙ X_{T*} ⊙ X_N ⊙ X_D ⊙ X_P ⊙ C*_2` (the second shadow of `N ⊙ P`
with `T*_A` before `N` and `D = T_A ⊙ T*_A` between `N` and `P`), `pentRA3 = S ≫ Q_+`, `pentRA4 = Q_+ ≫ S`, `pentRB3`, `pentRB4`
(`C2` of `def_3_fold_twisting_gamma1` with the triangle `(C_5, E_6)` removed and `E_6 ⊙ E*_y` inserted after the crossings,
and that with the pair cancelled), the frames `pentRFrameA` (`𝔚'_A(Z) = W'_+ ⊙ (1 ⊗ C*_2) ⊙ R_{A⊗A*} ⊙ Z ⊙ X_M ⊙ b ⊙ E_6`, a
bare slot) and `pentRFrameB` (`𝔚'_B(Z) = B3'_left ⊙ F(Z) ⊙ B3'_right`, `F = − ⊗ R` in the shape of `pairCancel`'s source) as
functors `(A ⊗ A* ⟶ A ⊗ A*) ⥤ (I ⟶ I)` whose `map` is the action on the slot, `pentRA5 = 𝔚'_A(1)`, `pentRRho = ρ''` (the
family of `def_3_fold_twisting_map`'s `γ₁` at `b ⊙ E_6 ⊙ E*_y ⊙ b'` on the pair `(M's A, C_1's A*)` with the syllepsis
`ν_{A*,A}` and unitors; the node's (4)), `pentRPre = pre' = (transport) ; (k1') ; (k2') ; (k3') ; (k4') ; u'` (the opening of
`Q_+` by `shadowTransportIso`, `kappaMirror` at `M' = T*_A ⊙ N ⊙ T_A`, and the assembly `u'`; the node's step 3),
`pentRPsi Z = Ψ'_Z` (the slot-generic straightening, natural in `Z`: `pentRPsi_natural`; the node's (5)),
`pentRFComp = F-comp_{C*_7,C_1}` on the slot, `pentREB = e'_B`. Here: `pentRGammaT = γ_T = (β_ S Q_+).hom`, the symmetry of
`T = B(I, I)` (`Cattrace.EndMonoidal`, `unitEndSymmetry`; exactly as `big_square` writes `γ`; the node's (1)),
`pentRPCA4 = P_C^{A4'} = pre' ; P_C^` (the bare `P_C` of `def_penumbra_maps_B` [G1] on the slot; the node's (2)),
`pentRPCB3 = P_C^{B3'} = (F-comp⁻¹ ; F(P_C))^ ; e'_B` (the shape of `twistStage3a`: `pairCancel d.coevDual d.coev d.coevCounit`
whiskered; the node's (3)), and the claim `compareThreeShadows_pentagonRight`, the instance of
`Cattrace.compareThreeShadows_pentagon_core` (`Cattrace.Paper.CompareThreeShadowsPentagonCore`, the node's steps 5-7) at the
residue `lem_compare_3_shadows_rearrangement_compat_right` (G3): `ρ'' = γ_T ; pre' ; Ψ'_{Z₀'} ; F-comp^`, the P_C-free content
of the region (the node's step 7), which rests in turn on `lem_three_block_cyclic_shift_compat` / `gurski_osorno`.

Composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `I = unitObj B`, `A* = d.dual`, `R = A ⊗ A*`,
`Z₀' = C*_7 ⊙ C_1 = d.coevDual ≫ d.coev : R ⟶ R`, `P_C = d.coevCounit : Z₀' ⟶ 𝟙 R`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `γ_T := γ_{S,Q_+} : A3' ⇒ A4'`, the symmetry of `T = B(I, I)` (the node's (1); `def_unit_endomorphism_symmetry`,
`Cattrace.EndMonoidal.unitEndBraidedCategory`: `(β_ X Y).hom = unitEndSymmetry X Y`) at the two closed blocks
`S = pentRS`, `Q_+ = pentRQplus`; the mirror figure's `γ : A3' ↔ A4'`, carrying the second factor to the first place. -/
def pentRGammaT : pentRA3 d M N P ⟶ pentRA4 d M N P :=
  (β_ (pentRS d M N P) (pentRQplus d M N P)).hom

/-- `P_C^{A4'} := pre' ; P_C^ : A4' ⇒ 𝔚'_A(Z₀') ⇒ 𝔚'_A(1) = A5'` (the node's (2), step 3): the opening of `Q_+` (transport,
`(k1')-(k4')`) and the assembly `u'`, then the evaluation `P_C = d.coevCounit` of `C ⊣ C*` acting on the bare slot of the
`A'`-frame (`(pentRFrameA …).map`: `C*_7 : A ⊗ A* → I` and `C_1 : I → A ⊗ A*` meet at `I` with no strand passing, so this is
the bare `P_C` of `def_penumbra_maps_B` [G1]); the mirror figure's `P_C : A4' → A5'`. -/
noncomputable def pentRPCA4 : pentRA4 d M N P ⟶ pentRA5 d M N P :=
  pentRPre d M N P ≫ (pentRFrameA d M N P).map d.coevCounit

/-- `P_C^{B3'} := (F-comp⁻¹_{C*_7,C_1} ; F(P_C))^ ; e'_B : B3' ⇒ 𝔚'_B(Z₀') ⇒ 𝔚'_B(1) ⇒ B4'` (the node's (3), step 2): the pair
`C*_7 ⊙ C_1`, adjacent in `B3'` at the lowest level with the two strands `E*_8`'s `A`, `C_c`'s `A*` running over it, is
cancelled by `P_C` carried by `F = − ⊗ (A ⊗ A*)` (`def_tensor_with_0_cell`; the reading of the label `P_C` fixed in
`lem_right_composite_eq_3_fold_twisting` step 1, as `ε_C = F_A(P_C)` in `lem_dual_triangle_compare`), the unit `F(1)` removed
by `e'_B`; the mirror figure's `P_C : B3' → B4'`. Equal, by unfolding `pairCancel`, to `twistStage3a`'s shape
`B3'left ◁ ((α_ _ _ _).inv ≫ (pairCancel d.coevDual d.coev d.coevCounit ▷ B3'right) ≫ (λ_ _).hom)`. -/
noncomputable def pentRPCB3 : pentRB3 d M N P ⟶ pentRB4 d M N P :=
  (pentRFComp d M N P).inv ≫ (pentRFrameB d M N P).map d.coevCounit ≫ (pentREB d M N P).hom

/-- **The mirror pentagon** (DAG node `lem_compare_3_shadows_pentagon_right`, CLAIM): `ρ'' ; P_C^{B3'} = γ_T ; P_C^{A4'} ; Ψ'_1 ; e'_B`
as 2-cells `A3' ⇒ B4'` of `B(I, I)`.

**Proof** (the node's eight steps). 1. *Notation*: `Z₀' = C*_7 ⊙ C_1`, `P_C : Z₀' ⇒ 1`, `F = − ⊗ (A ⊗ A*)`, slots (bare in the
`A'`-frame, `F(Z)` in the `B'`-frame), the Lemmas A, B, C of `lem_penumbra_maps_B_natural`. 2. *The pair as a slot in `B3'`*:
`B3' = B3'_left ⊙ F(C*_7) ⊙ F(C_1) ⊙ B3'_right` (exactly the two strands `E*_8`'s `A`, `C_c`'s `A*` over the pair),
`𝔚'_B(Z) = pentRFrameB.obj Z`, `P_C^{B3'} = (F-comp⁻¹ ; F(P_C))^ ; e'_B = pentRPCB3`. 3. *The pair as a slot in `A4'`*: the
transport along `b_{(U,−)}` and `(k1')-(k4')` of the upper opening `κ'(N, P)` (`kappaMirror` at the upper datum and
`M' = T*_A ⊙ N ⊙ T_A`) give `Q_+ ⇒ W'_+ ⊙ (C*_7 ⊗ C*_2) ⊙ R_I`, and the assembly `u'` (the tensorator with two unitors and
the pseudonaturality `R_{(C*_7)}`, in its own direction) makes `C*_7 ⊙ C_1` one adjacent block: `pre' : A4' ⇒ 𝔚'_A(Z₀')`
(`pentRPre`), `𝔚'_A(Z) = pentRFrameA.obj Z`, `A5' = 𝔚'_A(1)`, `P_C^{A4'} = pre' ; P_C^ = pentRPCA4`. 4. *The slot-generic
straightening* `Ψ'_Z : 𝔚'_A(Z) ⇒ 𝔚'_B(Z)` (`pentRPsi`): (i) `Ψ'_1 = str' ; σ'_{T*}⁻¹ ; e'_B⁻¹` (its definition, the unit
axioms of `b, L, R, a` and of `⊗` at `Z = 1`), (ii) natural in `Z` (`pentRPsi_natural`; each cell of kinds (β)-(ε) natural in
the 1-cell it transports: `braidNat_natural`, `StrongTrans.naturality_naturality`, `tensorator_natural`, the naturality of
`α_, λ_, ρ_`, the naturality (N) of the symmetry of `B(I, I)`, Lemma C). 5. *`P_C` commutes with the straightening*:
`P_C^ ; Ψ'_1 = Ψ'_{Z₀'} ; F(P_C)^` (4 (ii) at `π = P_C`). 6. *The right side*: `γ_T ; P_C^{A4'} ; Ψ'_1 ; e'_B = γ_T ; pre' ;
Ψ'_{Z₀'} ; F(P_C)^ ; e'_B = γ_T ; pre' ; Ψ'_{Z₀'} ; F-comp^ ; P_C^{B3'}`. 7. *THE RESIDUE* (`lem_compare_3_shadows_rearrangement_compat_right`,
G3; the P_C-free equation, where the node rests — through it on `lem_three_block_cyclic_shift_compat` / `gurski_osorno`):
`ρ'' = γ_T ; pre' ; Ψ'_{Z₀'} ; F-comp^` as 2-cells `A3' ⇒ B3'`; composing with `P_C^{B3'}` gives the claim. Steps 5-7 are
`Cattrace.compareThreeShadows_pentagon_core` at `FA := pentRFrameA`, `FB := pentRFrameB`, `Ψ := pentRPsi`,
`hΨ := pentRPsi_natural`, `pc := d.coevCounit`, `gammaT := pentRGammaT`, `pre := pentRPre`, `fcomp := pentRFComp`,
`eB := (pentREB).hom`, `rho := (pentRRho).hom` and `hres := compareThreeShadows_rearrangement_compat_right d M N P`
(`Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight`, G3): the proof is that one application, and the module has no
`sorry` of its own (the `sorryAx` of `#print axioms` comes through the residue and the generated bookkeeping of the Words). 8. *Remarks*: steps 1-6 are the mirror of
`lem_compare_3_shadows_pentagon` steps 1-6 (bare slot, `u'` without `lem_whisker_cancel_equivalence`, the naturality of `γ_T`
unused); the reduction uses no property of `P_C` beyond its type; the residue presupposes of `γ₁`, `γ₂` only the forms of
`ρ''` and `σ'_{T*}` fixed by the generated part. ∎ -/
theorem compareThreeShadows_pentagonRight :
    (pentRRho d M N P).hom ≫ pentRPCB3 d M N P =
      pentRGammaT d M N P ≫ pentRPCA4 d M N P ≫ (pentRPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫
        (pentREB d M N P).hom :=
  compareThreeShadows_pentagon_core (pentRFrameA d M N P) (pentRFrameB d M N P) (pentRPsi d M N P)
    (fun π => pentRPsi_natural d M N P π) d.coevCounit (pentRGammaT d M N P) (pentRPre d M N P)
    (pentRFComp d M N P) (pentREB d M N P).hom (pentRRho d M N P).hom
    (compareThreeShadows_rearrangement_compat_right d M N P)

end TwoDualizableData

end Cattrace
