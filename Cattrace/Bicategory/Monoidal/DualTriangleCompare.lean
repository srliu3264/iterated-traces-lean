import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.AdjointEquivalenceSymm
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TriangleStarConjugate
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Compatibility of `△*` with `△` (Figure 6.25)

DAG node `lem_dual_triangle_compare`: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, Figure `fig:dual_triangle_compare` ("Further compatibility of `△*` and `△`";
`literature/iterated_traces-src/II-dual_triangle_compare.tex`, PDF Figure 6.25, p. 25), cited in the proof
of Theorem 6.18, lines 1278-1282 ("The remaining square commutes by Figure `fig:dual_triangle_compare`"):
the one non-immediate square of Figure 7.2 (`lem_left_composite_eq_3_fold_twisting`).

Let `A` be a 2-dualizable 0-cell of a monoidal bicategory with data `d : Cattrace.TwoDualizableData A`
(`A* = d.dual`, `C = d.coev`, `E = d.ev`, `C* = d.coevDual`, `E* = d.evDual`, `△_A = d.triangle`,
`△*_A = d.triangleStar`; `Cattrace.Bicategory.Monoidal.TriangleStar`). With the two halves of the composite
dual pair `adj_T = d.triangleAdjunction` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`),

* `adj_P = d.adjP : P ⊣ P*`, `P = L^•_A ⊙ (C ⊗ U_A) ⊙ a` (`d.splitP`), `P* = a^• ⊙ (C* ⊗ U_A) ⊙ L_A`
  (`d.splitPStar`), with evaluation `ε_P = d.adjP.counit` — the figure's `P_C` on the adjacent pair `C* ⊙ C`
  together with the suppressed structure (`u_L⁻¹`, the constraint cells of `− ⊗ A`, `c_a`);
* `adj_Q = d.adjQ : Q ⊣ Q*`, `Q = (U_A ⊗ E) ⊙ R_A` (`d.splitQ`), `Q* = R^•_A ⊙ (U_A ⊗ E*)` (`d.splitQStar`),
  with coevaluation `η_Q = d.adjQ.unit` — the figure's `C_E` on the pair of strands `A* ⊗ A` with its
  suppressed structure (the constraint cells of `A ⊗ −`, `u_R`),

the lemma says that the two 2-cells `P ⇒ Q*` of the figure's outer square agree:
`(i)` "`△*` then `P_C`": `l_P⁻¹ ; (△*_A ▷ P) ; a_B ; (Q* ◁ ε_P) ; r_{Q*}`, and
`(ii)` "`C_E` then `△⁻¹`": `r_P⁻¹ ; (P ◁ η_Q) ; a_B⁻¹ ; (△_A⁻¹ ▷ Q*) ; l_{Q*}`.

## Typing through `d.TStar`, `d.T`

`△*_A : U_A ⇒ d.TStar` and `△_A⁻¹ : d.T ⇒ U_A` have the left-bracketed `d.TStar` and the right-nested `d.T`
as `Adjunction.comp` produces them, whereas `ε_P`, `η_Q` live on `Q* ⊙ P*` and `P ⊙ Q`, the adjoints of
`adj_P.comp adj_Q`, which differ from `d.TStar`, `d.T` by associators of `B` only. The statement therefore
composes `△*_A` with `d.splitRightIso.inv : d.TStar ⟶ Q* ⊙ P*` and `△_A⁻¹` with
`d.splitLeftIso.hom : P ⊙ Q ⟶ d.T` (the rebracketing isomorphisms of `TriangleAdjunction`, with
`adjP_comp_adjQ_unit`, `adjP_comp_adjQ_counit`): this keeps `ε_P` and `η_Q` literally the counit and unit of
`d.adjP`, `d.adjQ`, which is what the proof transports along; stating it on `d.TStar` directly would need
`ε_P` rebracketed instead, the same content with a worse fit to `adjP`. The node's "`B`'s associators are
inserted between bracketings" is exactly these two isomorphisms.

## Proof (the node's four steps)

1. The dual pairs: `adj_P`, `adj_Q` and `adj_P ∘ adj_Q`, whose unit and counit are those of `adj_T` up to
   `splitLeftIso`, `splitRightIso` (`adjP_comp_adjQ_unit`).
2. `△*_A` is the conjugate of `△_A⁻¹` under `U_A ⊣ U_A` and `adj_T`, i.e. `η_T ; (△_A⁻¹ ▷ T*_A) ; l`
   (`lem_triangle_star_conjugate`, `triangleStar_eq_conjugate` of
   `Cattrace.Bicategory.Monoidal.TriangleStarConjugate`); transported along step 1, `△*_A ; splitRightIso⁻¹` is the conjugate of
   `splitLeftIso ; △_A⁻¹ : P ⊙ Q ⇒ U_A` under `U_A ⊣ U_A` and `adj_P ∘ adj_Q`
   (`triangleStar_comp_splitRightIso_inv`). In the figure: the path `B2 →I_C D2 →C_E D3 →△⁻¹ C2`, the
   definition of `△*` whiskered onto the strand `A` above `C`.
3. The conjugate-of-a-composite identity (DAG leaf `mathlib_conjugate_of_composite_adjunction`, Mathlib
   `iterated_mateEquiv_conjugateEquiv` with one mate inverted; here proved directly as
   `conjugateEquiv_id_comp_transpose`): for `α : P ⊙ Q ⇒ U_X`, whiskering its conjugate with `P` and applying
   `ε_P` equals inserting `η_Q` and applying `α`. Its proof is the figure's inner regions: the two
   interchange squares `D3 →△⁻¹ C2 →P_C C3 = D3 →P_C D5 →△⁻¹ C3` and `D2 →C_E D3 →P_C D5 = D2 →P_C D6 →C_E D5`
   (`whisker_exchange`), and `B2 →I_C D2 →P_C D6 = 𝟙` with `D6 = B2`, the triangle identity of `C ⊣ C*`
   carried by `− ⊗ A` and composed with those of `L_A`, `a` — the left triangle identity of `adj_P`
   (`Adjunction.left_triangle`); then `D6 →C_E D5 = B2 →C_E B3`, `D5 = B3`, `D5 →△⁻¹ C3`.
4. The figure's context (grey boxes `t_c`, `t_a`, a strand `A*` above): the equality there follows by
   applying `− ⊗ A*` and whiskering, which is the user's business (`lem_left_composite_eq_3_fold_twisting`).

Conventions as in `TriangleAdjunction`: composition is diagrammatic (`f ≫ g` = "`f` then `g`", the paper's
`f ⊙ g`); `a^•, L^•, R^•` are `assocInv`, `lunitInv`, `runitInv`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

section General

variable {B : Type u} [Bicategory.{w, v} B]

/-- The conjugate-of-a-composite identity (DAG leaf `mathlib_conjugate_of_composite_adjunction`; Mathlib
`iterated_mateEquiv_conjugateEquiv` with one mate inverted, proved here directly). For dual pairs
`P ⊣ P*` and `Q ⊣ Q*` with `P : X → Y`, `Q : Y → X`, and `α : P ⊙ Q ⇒ U_X`, let `α^†` be the conjugate of `α`
under `U_X ⊣ U_X` and the composite `P ⊙ Q ⊣ Q* ⊙ P*`. Then, as 2-cells `P ⇒ Q*`,
`l_P⁻¹ ; (α^† ▷ P) ; a_B ; (Q* ◁ ε_P) ; r_{Q*} = r_P⁻¹ ; (P ◁ η_Q) ; a_B⁻¹ ; (α ▷ Q*) ; l_{Q*}`:
transposing `α` along `Q` equals transposing its conjugate back along `P`. Proof: unfold `α^†`
(`conjugateEquiv_apply'`, `compUnit`), move `α` and then `η_Q` past `ε_P` by the interchange law
(`whisker_exchange`, the two squares of Figure 6.25), and cancel `η_P ▷ P ; P ◁ ε_P` by the left triangle
identity of `P ⊣ P*` (the triangle identity `B2 →I_C D2 →P_C D6 = 𝟙` of the figure). -/
theorem conjugateEquiv_id_comp_transpose {X Y : B} {P : X ⟶ Y} {Ps : Y ⟶ X} {Q : Y ⟶ X} {Qs : X ⟶ Y}
    (adjP : P ⊣ Ps) (adjQ : Q ⊣ Qs) (α : P ≫ Q ⟶ 𝟙 X) :
    (λ_ P).inv ≫ conjugateEquiv (Adjunction.id X) (adjP.comp adjQ) α ▷ P ≫ (α_ Qs Ps P).hom ≫
        Qs ◁ adjP.counit ≫ (ρ_ Qs).hom =
      (ρ_ P).inv ≫ P ◁ adjQ.unit ≫ (α_ P Q Qs).inv ≫ α ▷ Qs ≫ (λ_ Qs).hom := by
  rw [conjugateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ adjP.unit ▷ P ⊗≫ P ◁ (adjQ.unit ▷ (Ps ≫ P)) ⊗≫
          (α ▷ (Qs ≫ Ps ≫ P) ≫ 𝟙 X ◁ (Qs ◁ adjP.counit)) ⊗≫ 𝟙 _ := by
      simp only [Adjunction.comp_unit, Adjunction.compUnit, Adjunction.id]
      bicategory
    _ = 𝟙 _ ⊗≫ adjP.unit ▷ P ⊗≫
          P ◁ (adjQ.unit ▷ (Ps ≫ P) ≫ (Q ≫ Qs) ◁ adjP.counit) ⊗≫ α ▷ Qs ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (adjP.unit ▷ P ⊗≫ P ◁ adjP.counit) ⊗≫ P ◁ adjQ.unit ⊗≫ α ▷ Qs ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ leftZigzag adjP.unit adjP.counit ⊗≫ P ◁ adjQ.unit ⊗≫ α ▷ Qs ⊗≫ 𝟙 _ := rfl
    _ = _ := by
      rw [adjP.left_triangle]
      bicategory

end General

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {A : B}
  (d : TwoDualizableData A)

/-- `P = L^•_A ⊙ (C ⊗ U_A) ⊙ a : A → A ⊗ (A* ⊗ A)`, the left adjoint of `d.adjP` (the paper's `X = C ⊗ U_A`
read from `A`: strands from bottom to top `C`'s `A`, `C`'s `A*`, the strand `A`). -/
abbrev splitP : A ⟶ A ⊗ (d.dual ⊗ A) :=
  (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) ≫ assoc A d.dual A

/-- `P* = a^• ⊙ (C* ⊗ U_A) ⊙ L_A : A ⊗ (A* ⊗ A) → A`, the right adjoint of `d.adjP`. -/
abbrev splitPStar : A ⊗ (d.dual ⊗ A) ⟶ A :=
  assocInv A d.dual A ≫ ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)

/-- `Q = (U_A ⊗ E) ⊙ R_A : A ⊗ (A* ⊗ A) → A`, the left adjoint of `d.adjQ`. -/
abbrev splitQ : A ⊗ (d.dual ⊗ A) ⟶ A :=
  (𝟙 A ⊗ₘ d.ev) ≫ runit A

/-- `Q* = R^•_A ⊙ (U_A ⊗ E*) : A → A ⊗ (A* ⊗ A)`, the right adjoint of `d.adjQ` (the paper's `Y = U_A ⊗ E*`
read from `A`: the strand `A`, `E*`'s `A*`, `E*`'s `A`). -/
abbrev splitQStar : A ⟶ A ⊗ (d.dual ⊗ A) :=
  runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)

/-- Step 2 of `lem_dual_triangle_compare`: `△*_A`, followed by the rebracketing `d.TStar ⟶ Q* ⊙ P*`, is the
conjugate of `splitLeftIso ; △_A⁻¹ : P ⊙ Q ⇒ U_A` under `U_A ⊣ U_A` and `adj_P ∘ adj_Q`. `△*_A` is
`η_T ; (△_A⁻¹ ▷ T*_A) ; l_{T*_A}` (`triangleStar_eq_conjugate`, `lem_triangle_star_conjugate` (i)), and the
unit `η_T` of `adj_T` is that of `adj_P ∘ adj_Q` up to `splitLeftIso`, `splitRightIso` (`adjP_comp_adjQ_unit`);
the rest is the naturality of the structural 2-cells of `B` (`bicategory`). -/
theorem triangleStar_comp_splitRightIso_inv :
    d.triangleStar ≫ d.splitRightIso.inv =
      conjugateEquiv (Adjunction.id A) (d.adjP.comp d.adjQ) (d.splitLeftIso.hom ≫ d.triangle.inv) := by
  rw [triangleStar_eq_conjugate, conjugateEquiv_apply', ← d.adjP_comp_adjQ_unit]
  dsimp only [Adjunction.id, splitLeftIso, splitRightIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv]
  bicategory

/-- **Figure 6.25** (DAG node `lem_dual_triangle_compare`): the two 2-cells `P ⇒ Q*` of its outer square
agree. `(i)` "`△*` then `P_C`": `△*_A` applied to the strand `A` entering above `C`, after which `C*`, which
consumes that strand and `E*`'s `A*`, is cancelled against `C` by `P_C` (with its suppressed structure,
`ε_P = d.adjP.counit`). `(ii)` "`C_E` then `△⁻¹`": `C_E` applied to the pair `(C`'s `A*`, the strand `A)`
leaving `P` (with its structure, `η_Q = d.adjQ.unit`), after which `C`, `E` and the strand, which form the
target `T_A` of `△_A`, are collapsed by `△_A⁻¹`. `△*_A : U_A ⇒ d.TStar` and `△_A⁻¹ : d.T ⇒ U_A` are carried
to `Q* ⊙ P*` and from `P ⊙ Q` by `splitRightIso.inv`, `splitLeftIso.hom` (see the module docstring).

Proof: steps 1-2 are `triangleStar_comp_splitRightIso_inv`; step 3 is `conjugateEquiv_id_comp_transpose`
with `α := splitLeftIso ; △_A⁻¹` — the figure's inner regions (two interchange squares, the triangle identity
of `C ⊣ C*` carried by `− ⊗ A` as the left triangle identity of `adj_P`, `D6 = B2`, `D5 = B3`); step 4
(the context `t_c`, `t_a`, `− ⊗ A*`) is the user's. -/
theorem dualTriangleCompare :
    (λ_ d.splitP).inv ≫ (d.triangleStar ≫ d.splitRightIso.inv) ▷ d.splitP ≫
        (α_ d.splitQStar d.splitPStar d.splitP).hom ≫ d.splitQStar ◁ d.adjP.counit ≫
        (ρ_ d.splitQStar).hom =
      (ρ_ d.splitP).inv ≫ d.splitP ◁ d.adjQ.unit ≫ (α_ d.splitP d.splitQ d.splitQStar).inv ≫
        (d.splitLeftIso.hom ≫ d.triangle.inv) ▷ d.splitQStar ≫ (λ_ d.splitQStar).hom := by
  rw [triangleStar_comp_splitRightIso_inv]
  exact conjugateEquiv_id_comp_transpose d.adjP d.adjQ _

end TwoDualizableData

end Cattrace
