import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Compatibility of `(△*)⁻¹` with `△` (the mirror of Figure 6.25)

DAG node `lem_dual_triangle_compare_mirror`: the mirror image of `lem_dual_triangle_compare`
(Campbell–Ponto, Figure `fig:dual_triangle_compare`, "Further compatibility of `△*` and `△`",
`literature/iterated_traces-src/II-dual_triangle_compare.tex`, PDF Figure 6.25, p. 25), read for 1-cells into
`A` instead of out of `A`: the roles of `(C, E, △_A, P, Q*)` and `(E*, C*, △*_A, Q, P*)` exchanged. The paper
draws no figure for it ("The comparison of the 3-fold twisting map and the other composite in
`eq:big_square` is similar", line 1286); it is the one non-immediate square of the mirrored Figure 7.2,
used by `lem_right_composite_eq_3_fold_twisting` step 8.

Let `A` be a 2-dualizable 0-cell of a monoidal bicategory with data `d : Cattrace.TwoDualizableData A`
(`A* = d.dual`, `C = d.coev`, `E = d.ev`, `C* = d.coevDual`, `E* = d.evDual`, `△_A = d.triangle`,
`(△*_A)⁻¹ = d.triangleStarInv`; `Cattrace.Bicategory.Monoidal.TriangleStar`). With the two halves of the
composite dual pair `adj_T = d.triangleAdjunction` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`),

* `adj_P = d.adjP : P ⊣ P*`, `P = L^•_A ⊙ (C ⊗ U_A) ⊙ a`, `P* = a^• ⊙ (C* ⊗ U_A) ⊙ L_A`, with evaluation
  `ε_P = d.adjP.counit` — the figure's `P_C` on the adjacent pair `C* ⊙ C` with the suppressed structure
  (`u_L⁻¹`, the constraint cells of `− ⊗ A`, `c_a`);
* `adj_Q = d.adjQ : Q ⊣ Q*`, `Q = (U_A ⊗ E) ⊙ R_A`, `Q* = R^•_A ⊙ (U_A ⊗ E*)`, with coevaluation
  `η_Q = d.adjQ.unit` — the figure's `C_E` on the pair of strands `A* ⊗ A` with its suppressed structure
  (the constraint cells of `A ⊗ −`, `u_R`),

the lemma says that the two 2-cells `P* ⇒ Q` of the mirrored outer square agree:
`(i)` "`C_E` then `(△*)⁻¹`": `l_{P*}⁻¹ ; (η_Q ▷ P*) ; a_B ; (Q ◁ (△*_A)⁻¹) ; r_Q`, and
`(ii)` "`△` then `P_C`": `r_{P*}⁻¹ ; (P* ◁ △_A) ; a_B⁻¹ ; (ε_P ▷ Q) ; l_Q`.

## Typing through `d.TStar`, `d.T`

As in the module of `lem_dual_triangle_compare` (`DualTriangleCompare`, G4): `(△*_A)⁻¹ : d.TStar ⇒ U_A` and
`△_A : U_A ⇒ d.T` have the left-bracketed `d.TStar` and the right-nested `d.T`, whereas `η_Q`, `ε_P` live on
`Q ⊙ Q*` and `P* ⊙ P`, the adjoints of `adj_P.comp adj_Q`, which differ from `d.TStar`, `d.T` by associators of
`B` only. The statement therefore composes `(△*_A)⁻¹` with `d.splitRightIso.hom : Q* ⊙ P* ⟶ d.TStar` and `△_A`
with `d.splitLeftIso.inv : d.T ⟶ P ⊙ Q` (the rebracketing isomorphisms of `TriangleAdjunction`), keeping `η_Q`
and `ε_P` literally the unit and counit of `d.adjQ`, `d.adjP`. The four 1-cells `P, P*, Q, Q*` are the
abbreviations `d.splitP`, `d.splitPStar`, `d.splitQ`, `d.splitQStar` of the module `DualTriangleCompare` (the
adjoints in the types of `d.adjP`, `d.adjQ`), imported from there.

## Proof (the node's four steps)

1. The dual pairs: `adj_P`, `adj_Q` and `adj_P ∘ adj_Q`, whose counit is that of `adj_T` up to `splitLeftIso`,
   `splitRightIso` (`adjP_comp_adjQ_counit`).
2. `(△*_A)⁻¹` is the conjugate of `△_A` under `adj_T` and `U_A ⊣ U_A` (`triangleStarInv`, by definition;
   `lem_triangle_star_conjugate` (ii)); transported along step 1, `splitRightIso ; (△*_A)⁻¹` is the conjugate
   of `△_A ; splitLeftIso⁻¹ : U_A ⇒ P ⊙ Q` under `adj_P ∘ adj_Q` and `U_A ⊣ U_A`
   (`splitRightIso_hom_comp_triangleStarInv`). In the mirrored figure: the path `B3' →△ D3' →P_C D5' →L_E C3'`,
   the definition of `(△*)⁻¹` (Figure 6.23, right half) whiskered inside `Q ◁ −`.
3. The conjugate-of-a-composite identity in its right-adjoint form (DAG leaf
   `mathlib_conjugate_of_composite_adjunction_symm`, Mathlib `iterated_mateEquiv_conjugateEquiv_symm` with one
   mate inverted; here proved directly as `conjugateEquiv_comp_id_transpose`, the mirror of G4's
   `conjugateEquiv_id_comp_transpose`): for `β : U_X ⇒ P ⊙ Q`, inserting `η_Q` and applying the conjugate `β^†`
   equals whiskering `β` with `P*` and applying `ε_P`. Its proof is the mirrored figure's inner regions: the two
   interchange squares `B2' →△ C2' →C_E D3' = B2' →C_E B3' →△ D3'` and `C2' →P_C C3' →C_E D5' = C2' →C_E D3' →P_C D5'`
   (`whisker_exchange`), and `C3' →C_E D5' →L_E C3' = 𝟙`, the triangle identity "`C_E` then `L_E` on `E`" of
   `E ⊣ E*` carried by `A ⊗ −` and composed with those of `R_A` — the left triangle identity of `adj_Q`
   (`Adjunction.left_triangle`).
4. The context of `lem_right_composite_eq_3_fold_twisting` step 7 (a strand `A*` above, carried by `− ⊗ A*`,
   whiskered): the user's business.

Conventions as in `TriangleAdjunction`: composition is diagrammatic (`f ≫ g` = "`f` then `g`", the paper's
`f ⊙ g`); `a^•, L^•, R^•` are `assocInv`, `lunitInv`, `runitInv`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-- The conjugate-of-a-composite identity, right-adjoint form (DAG leaf
`mathlib_conjugate_of_composite_adjunction_symm`; Mathlib `iterated_mateEquiv_conjugateEquiv_symm` with one mate
inverted, proved here directly; the mirror of `Cattrace.conjugateEquiv_id_comp_transpose` of the module
`DualTriangleCompare`). For dual pairs `P ⊣ P*` and `Q ⊣ Q*` with `P : X → Y`, `Q : Y → X`, and
`β : U_X ⇒ P ⊙ Q`, let `β^†` be the conjugate of `β` under the composite `P ⊙ Q ⊣ Q* ⊙ P*` and `U_X ⊣ U_X`
(`conjugateEquiv (adjP.comp adjQ) (Adjunction.id X) β : Q* ⊙ P* ⇒ U_X`). Then, as 2-cells `P* ⇒ Q`,
`l_{P*}⁻¹ ; (η_Q ▷ P*) ; a_B ; (Q ◁ β^†) ; r_Q = r_{P*}⁻¹ ; (P* ◁ β) ; a_B⁻¹ ; (ε_P ▷ Q) ; l_Q`:
transposing `β` along `P` equals transposing its conjugate back along `Q`. Proof: unfold `β^†`
(`conjugateEquiv_adjunction_id`, `compCounit`), move `β` and then `ε_P` past `η_Q` by the interchange law
(`whisker_exchange`, the two squares of the mirrored Figure 6.25), and cancel `η_Q ▷ Q ; Q ◁ ε_Q` by the left
triangle identity of `Q ⊣ Q*` (the region `C3' →C_E D5' →L_E C3' = 𝟙` of the mirrored figure, the triangle
identity "`C_E` then `L_E` on `E`"). -/
theorem conjugateEquiv_comp_id_transpose {X Y : B} {P : X ⟶ Y} {Ps : Y ⟶ X} {Q : Y ⟶ X} {Qs : X ⟶ Y}
    (adjP : P ⊣ Ps) (adjQ : Q ⊣ Qs) (β : 𝟙 X ⟶ P ≫ Q) :
    (λ_ Ps).inv ≫ adjQ.unit ▷ Ps ≫ (α_ Q Qs Ps).hom ≫
        Q ◁ conjugateEquiv (adjP.comp adjQ) (Adjunction.id X) β ≫ (ρ_ Q).hom =
      (ρ_ Ps).inv ≫ Ps ◁ β ≫ (α_ Ps P Q).inv ≫ adjP.counit ▷ Q ≫ (λ_ Q).hom := by
  rw [conjugateEquiv_adjunction_id]
  calc
    _ = 𝟙 _ ⊗≫ (adjQ.unit ▷ (Ps ≫ 𝟙 X) ≫ (Q ≫ Qs) ◁ (Ps ◁ β)) ⊗≫
          Q ◁ Qs ◁ adjP.counit ▷ Q ⊗≫ Q ◁ adjQ.counit ⊗≫ 𝟙 _ := by
      simp only [Adjunction.comp_counit, Adjunction.compCounit]
      bicategory
    _ = 𝟙 _ ⊗≫ Ps ◁ β ⊗≫
          (adjQ.unit ▷ ((Ps ≫ P) ≫ Q) ≫ (Q ≫ Qs) ◁ (adjP.counit ▷ Q)) ⊗≫ Q ◁ adjQ.counit ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ Ps ◁ β ⊗≫ adjP.counit ▷ Q ⊗≫ (adjQ.unit ▷ Q ⊗≫ Q ◁ adjQ.counit) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ Ps ◁ β ⊗≫ adjP.counit ▷ Q ⊗≫ leftZigzag adjQ.unit adjQ.counit ⊗≫ 𝟙 _ := rfl
    _ = _ := by
      rw [adjQ.left_triangle]
      bicategory

end General

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {A : B}
  (d : TwoDualizableData A)

/-- Step 2 of `lem_dual_triangle_compare_mirror`: the rebracketing `Q* ⊙ P* ⟶ d.TStar` followed by `(△*_A)⁻¹` is
the conjugate of `△_A ; splitLeftIso⁻¹ : U_A ⇒ P ⊙ Q` under `adj_P ∘ adj_Q` and `U_A ⊣ U_A`. By definition
`(△*_A)⁻¹` is the conjugate of `△_A` under `adj_T` and `U_A ⊣ U_A` (`triangleStarInv`;
`lem_triangle_star_conjugate` (ii), `triangleStarInv_eq_conjugate`), and the counit of `adj_T` is that of
`adj_P ∘ adj_Q` up to `splitLeftIso`, `splitRightIso` (`adjP_comp_adjQ_counit`); the rest is the naturality of
the structural 2-cells of `B`. The mirror of `triangleStar_comp_splitRightIso_inv`. -/
theorem splitRightIso_hom_comp_triangleStarInv :
    d.splitRightIso.hom ≫ d.triangleStarInv =
      conjugateEquiv (d.adjP.comp d.adjQ) (Adjunction.id A) (d.triangle.hom ≫ d.splitLeftIso.inv) := by
  rw [triangleStarInv, conjugateEquiv_adjunction_id, conjugateEquiv_adjunction_id,
    ← d.adjP_comp_adjQ_counit]
  dsimp only [Adjunction.id, splitLeftIso, splitRightIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv]
  bicategory

/-- **The mirror of Figure 6.25** (DAG node `lem_dual_triangle_compare_mirror`): the two 2-cells `P* ⇒ Q` of
the mirrored outer square agree, where `P* = a^• ⊙ (C* ⊗ U_A) ⊙ L_A = d.splitPStar` and
`Q = (U_A ⊗ E) ⊙ R_A = d.splitQ` (the right adjoint of `d.adjP` and the left adjoint of `d.adjQ`),
`Q* = R^•_A ⊙ (U_A ⊗ E*) = d.splitQStar` and `P = L^•_A ⊙ (C ⊗ U_A) ⊙ a = d.splitP` (`DualTriangleCompare`).
`(i)` "`C_E` then `(△*)⁻¹`": `C_E` (with its structure, `η_Q = d.adjQ.unit`) applied to the pair of strands
`(A*, A)` entering `P*` above the strand `A` that `C*` consumes, after which `E*` and `C*`, which form the target
`T*_A` of `△*_A` on the lower strand, are collapsed by `(△*_A)⁻¹`. `(ii)` "`△` then `P_C`": `△_A` applied to the
strand `A` leaving `P*`, after which the adjacent pair `C* ⊙ C` is cancelled by `P_C` (with its structure,
`ε_P = d.adjP.counit`). `(△*_A)⁻¹ : d.TStar ⇒ U_A` and `△_A : U_A ⇒ d.T` are carried from `Q* ⊙ P*` and to
`P ⊙ Q` by `splitRightIso.hom`, `splitLeftIso.inv` (see the module docstring).

Proof: steps 1-2 are `splitRightIso_hom_comp_triangleStarInv`; step 3 is `conjugateEquiv_comp_id_transpose`
with `β := △_A ; splitLeftIso⁻¹` — the mirrored figure's inner regions (two interchange squares, the triangle
identity of `E ⊣ E*` carried by `A ⊗ −` as the left triangle identity of `adj_Q`); step 4 (the context, the strand
`A*` carried by `− ⊗ A*`) is the user's (`lem_right_composite_eq_3_fold_twisting` step 8). In the circuit of that
node, `C*` is `C*_2`, `(i)` is `κ_csh`'s `C_E` followed by `θ'`'s `(△*_A)⁻¹`, and `(ii)` is the `△_A` of `δδ`
followed by the `P_C` of `(P_C)²` on `C*_2 ⊙ C_5`. -/
theorem dualTriangleCompareMirror :
    (λ_ d.splitPStar).inv ≫ d.adjQ.unit ▷ d.splitPStar ≫ (α_ d.splitQ d.splitQStar d.splitPStar).hom ≫
        d.splitQ ◁ (d.splitRightIso.hom ≫ d.triangleStarInv) ≫ (ρ_ d.splitQ).hom =
      (ρ_ d.splitPStar).inv ≫ d.splitPStar ◁ (d.triangle.hom ≫ d.splitLeftIso.inv) ≫
        (α_ d.splitPStar d.splitP d.splitQ).inv ≫ d.adjP.counit ▷ d.splitQ ≫ (λ_ d.splitQ).hom := by
  rw [splitRightIso_hom_comp_triangleStarInv]
  exact conjugateEquiv_comp_id_transpose d.adjP d.adjQ _

end TwoDualizableData

end Cattrace
