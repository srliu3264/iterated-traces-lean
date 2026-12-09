import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Bicategory.Monoidal.TensorInterchangeUnit

/-!
# Equation (P6) for the penumbra of Theorem 6.18: right unitality of `⟨⟨−⟩⟩`

DAG node `lem_penumbra_B_P6` (G4): the sixth square of the figure `def:penumbra` (Campbell–Ponto,
*Iterated traces in 2-categories and Lefschetz theorems*, `literature/iterated_traces-src/iterated_traces.tex`
lines 855-858; PDF Figure 6.1), equation (P6) of `def_penumbra`, for the functors
`⟨−⟩, ⟨⟨−⟩⟩, ⟨⟨−⟩, ⟨−⟩⟩ : B(A, A) → B(I, I)` of `Cattrace.Paper.PenumbraFunctorsB` (`def_penumbra_functors_B`)
and the structure maps of `Cattrace.Paper.PenumbraMapsB` (`def_penumbra_maps_B`) built from the chosen
2-dualizability data `data : ∀ A, TwoDualizableData A` of a symmetric monoidal bicategory `B`
(proof of Theorem 6.18, lines 1262-1264: "the required commutative diagrams follow from conditions on
the bicategory and the triangle identities in Figures `fig:coeval_1_cell` and `fig:coeval_1_cell_2`"):

`(id_{⟨⟨M⟩⟩} ⊗ ι_⟨⟨) ; λ_⟩⟨ ; ⟨⟨r_B⟩⟩ = r_T : ⟨⟨M⟩⟩ ⊗ I → ⟨⟨M⟩⟩`, with `λ_⟩⟨` at `(M, U_A)`,

in `T = B(I, I)` with the product `⊙ = ≫` (the scoped instance `Cattrace.EndMonoidal.endMonoidalCategory`,
whose `◁` and `ρ_` are the bicategory's on 1-cells `I → I`: `Cattrace.EndMonoidal.whiskerLeft_def`,
`rightUnitor_def`). The theorem is stated in exactly the shape of the field
`Cattrace.Penumbra.right_unitality_dsh` with `dsh := PenumbraFunctorsB.dsh data`,
`csh := PenumbraFunctorsB.csh data`, `lambda_dsh := PenumbraMapsB.lambda_dsh data`,
`iota_csh := PenumbraMapsB.iota_csh data`, so that the penumbra of `thm_monoidal_to_umbra` can take it
as that field in one application; the monoidal structure of `T` is written by name
(`MonoidalCategoryStruct.whiskerLeft`, `MonoidalCategoryStruct.rightUnitor`) to keep clear of the
bicategory's `◁`, `ρ_` on the 2-cells of `B`, and `example` below checks the field shape with the notations.

The proof is `Cattrace.TwoDualizableData.right_unitality_dsh`, the statement for one 0-cell `A` with its
data `d` in the bicategory's own notation, which the family version reads off through the `rfl` lemmas
`Cattrace.EndMonoidal.whiskerLeft_def`, `rightUnitor_def`. It follows the node's ten steps as a chain of
equalities between composites glued by `⊗≫`, with the coherence steps (1, 2, 6, 7, 10 of the node) left to
the `bicategory` tactic and the four laws beyond coherence applied by name: the interchange law
(`whisker_exchange`, step 4), the triangle identity (T2) of `C ⊣ C*` (`Adjunction.right_triangle`, step 5),
the cancellation `ι⁻¹ ; ι = 1` (step 9) and the right unit axiom of the pseudofunctor `⊗` in the form
`Cattrace.MonoidalBicategory.tensorRightMerge_id_right` of `Cattrace.Bicategory.Monoidal.TensorInterchangeUnit`
(DAG node `lem_tensor_interchange_unit_strand_unitor`; steps 8-9).
-/

universe w v u

open CategoryTheory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

open Bicategory in
/-- (P6) for one 0-cell `A` with its 2-dualizability data `d`, in the bicategory's notation:
`⟨⟨M⟩⟩ ◁ ι_csh ≫ λ_dsh(M, U_A) ≫ ⟨⟨r_M⟩⟩ = r_{⟨⟨M⟩⟩}` as 2-cells `⟨⟨M⟩⟩ ⊙ U_I ⇒ ⟨⟨M⟩⟩` of `B(I, I)` (DAG node
`lem_penumbra_B_P6`; the family version `PenumbraFunctorsB.right_unitality_dsh` is the field shape).

**Proof** (the node's steps, in the order of the chain below; `W = E* ⊙ b' ⊙ X_M`, `X_1 = U_A ⊗ U`,
`ι = ι_{A,A*}`). Unfold `ι_csh`, `λ_dsh` and `⟨⟨r_M⟩⟩`. (1) By coherence the left side is the chain of the
cells `C* ◁ I_C`, `(C* ⊙ C) ◁ (ι⁻¹ ▷ C*)`, `P_C ▷ (X_1 ⊙ C*)`, each on the block after `W`, followed by
`(φ_{M,U_A} ; (r_M ⊗ 1_U)) ▷ C*` on the block after `V = E* ⊙ b'` (`bicategory`; this absorbs the node's
steps 1-3, the triangle axiom of step 2 being a coherence identity). (2) `φ_{M,U_A} ; (r_M ⊗ 1_U) =
(X_M ◁ ι) ; r_{X_M}` (`tensorRightMerge_id_right`, the node's steps 8-9: functoriality of `⊗` on 2-cells,
`l_U = r_U`, and the right unit axiom of `⊗`). (3) Coherence puts `(C* ⊙ C) ◁ (ι⁻¹ ▷ C*)` and
`P_C ▷ (X_1 ⊙ C*)` side by side and the `ι` of (2) on the block `X_1 ⊙ C*` (steps 6-7). (4) The interchange
law swaps the first two (`whisker_exchange`, step 4): `P_C ▷ (1 ⊙ C*)` then `1 ◁ (ι⁻¹ ▷ C*)`. (5) Coherence
puts `ι⁻¹ ▷ C*` and `ι ▷ C*` side by side, where they cancel (step 9), and what remains after `W` is
`C* ◁ I_C ⊗≫ P_C ▷ C*`, the right zigzag of the dual pair `(C, C*)`. (6) The triangle identity (T2),
`C* ◁ I_C ⊗≫ P_C ▷ C* = r_{C*} ; l_{C*}⁻¹` (`Adjunction.right_triangle`, step 5), and coherence
(`r_{W ⊙ C*} = W ◁ r_{C*}` up to the associator, step 10) give `r_{⟨⟨M⟩⟩}`. ∎ -/
theorem right_unitality_dsh (M : A ⟶ A) :
    d.dsh.obj M ◁ d.iotaCsh ≫ d.lambdaDsh M (𝟙 A) ≫ d.dsh.map (ρ_ M).hom =
      (ρ_ (d.dsh.obj M)).hom := by
  have ht := d.adjCoev.right_triangle
  unfold Bicategory.rightZigzag at ht
  have hmerge := tensorRightMerge_id_right M d.dual
  simp only [iotaCsh, lambdaDsh, dsh_map, dsh_obj, coevUnit, coevCounit] at *
  calc _
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ 𝟙 (unitObj B)) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (d.coevDual ◁ d.adjCoev.unit))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevDual ≫ d.coev) ◁
            (((tensorFun B).mapId (A, d.dual)).inv ▷ d.coevDual)))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
            (d.adjCoev.counit ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M (𝟙 A) d.dual ≫
            (tensorFun B).map₂ ((ρ_ M).hom ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual)) := by
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ 𝟙 (unitObj B)) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (d.coevDual ◁ d.adjCoev.unit))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevDual ≫ d.coev) ◁
            (((tensorFun B).mapId (A, d.dual)).inv ▷ d.coevDual)))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
            (d.adjCoev.counit ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ (((M ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).mapId (A, d.dual)).hom ≫
            (ρ_ (M ⊗ₘ 𝟙 d.dual)).hom) ▷ d.coevDual)) := by
        rw [hmerge]
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ 𝟙 (unitObj B)) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (d.coevDual ◁ d.adjCoev.unit))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
            ((d.coevDual ≫ d.coev) ◁ (((tensorFun B).mapId (A, d.dual)).inv ▷ d.coevDual) ≫
              d.adjCoev.counit ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
            (((tensorFun B).mapId (A, d.dual)).hom ▷ d.coevDual))) ⊗≫
          𝟙 (d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) := by
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ 𝟙 (unitObj B)) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (d.coevDual ◁ d.adjCoev.unit))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
            (d.adjCoev.counit ▷ (𝟙 (A ⊗ d.dual) ≫ d.coevDual) ≫
              𝟙 (A ⊗ d.dual) ◁ (((tensorFun B).mapId (A, d.dual)).inv ▷ d.coevDual)))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
            (((tensorFun B).mapId (A, d.dual)).hom ▷ d.coevDual))) ⊗≫
          𝟙 (d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) := by
        have hx : (d.coevDual ≫ d.coev) ◁ (((tensorFun B).mapId (A, d.dual)).inv ▷ d.coevDual) ≫
            d.adjCoev.counit ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual) ≫ d.coevDual) =
          d.adjCoev.counit ▷ (𝟙 (A ⊗ d.dual) ≫ d.coevDual) ≫
            𝟙 (A ⊗ d.dual) ◁ (((tensorFun B).mapId (A, d.dual)).inv ▷ d.coevDual) :=
          whisker_exchange _ _
        rw [hx]
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ 𝟙 (unitObj B)) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (d.coevDual ◁ d.adjCoev.unit))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (d.adjCoev.counit ▷ d.coevDual))) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
            (((tensorFun B).mapId (A, d.dual)).inv ▷ d.coevDual ≫
              ((tensorFun B).mapId (A, d.dual)).hom ▷ d.coevDual))) ⊗≫
          𝟙 (d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) := by
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ 𝟙 (unitObj B)) ⊗≫
          d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
            (d.coevDual ◁ d.adjCoev.unit ⊗≫ d.adjCoev.counit ▷ d.coevDual))) ⊗≫
          𝟙 (d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) := by
        rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
        bicategory
    _ = _ := by
        rw [ht]
        bicategory


end TwoDualizableData

namespace PenumbraFunctorsB

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A)

/-- (P6) for the penumbra of Theorem 6.18 (DAG node `lem_penumbra_B_P6`): for `M ∈ B(A, A)`,
`(id_{⟨⟨M⟩⟩} ⊗ ι_⟨⟨) ; λ_⟩⟨(M, U_A) ; ⟨⟨r_B⟩⟩ = r_T` as 2-cells `⟨⟨M⟩⟩ ⊙ U_I ⇒ ⟨⟨M⟩⟩` of `B(I, I)`, the shape of
the field `Cattrace.Penumbra.right_unitality_dsh`. Here `⟨⟨M⟩⟩ = E* ⊙ b' ⊙ X_M ⊙ C*`, `ι_⟨⟨ = I_C ; (r_C⁻¹ ▷ C*) ; ((C ◁ ι⁻¹) ▷ C*)`,
`λ_⟩⟨(M, U_A) = [P_C on C* ⊙ C] ; [l] ; [φ_{M,U_A}]` (`Cattrace.Paper.PenumbraMapsB`).

Proof (the node's ten steps; `r`, `l`, `a` the unitors and associator of `B`, `◁`, `▷` its whiskerings,
`;` diagrammatic composition, `W := E* ⊙ b' ⊙ X_M`, `V := E* ⊙ b'`, `X_f := f ⊗ U_{A*}`, `1 := U_{A ⊗ A*}`):

1. Conventions. Associators of B are left implicit: any two composites of associators and unitors
   between the same 1-cells are equal, so whiskerings may be re-bracketed freely ((W ⊙ C*) ◁ η = W ◁
   (C* ◁ η), η ▷ (g ⊙ h) = (η ▷ g) ▷ h, up to associators), and whiskering is functorial for
   vertical composition (f ◁ (η ; θ) = (f ◁ η) ; (f ◁ θ), (η ; θ) ▷ h = (η ▷ h) ; (θ ▷ h)). In T =
   B(I, I): X ⊗ Y = X ⊙ Y, id_X ⊗ η = X ◁ η, r_T = r (the right unitor of B).
   [`mathlib_bicategory_coherence`, `mathlib_bicategory`, `mathlib_endomorphism_monoidal_category`,
   `def_unit_endomorphism_category`]

2. The inserted unit may be attached to C* instead of C. Put u₀ := l_{C*}^{-1} ; (ι^{-1} ▷ C*) : C*
   ⇒ 1 ⊙ C* ⇒ X_{U_A} ⊙ C*. By the triangle axiom of B, a_{C,1,C*} ; (C ◁ l_{C*}) = r_C ▷ C*, so
   r_C^{-1} ▷ C* = (C ◁ l_{C*}^{-1}) ; a_{C,1,C*}^{-1}; and (C ◁ ι^{-1}) ▷ C* = a_{C,1,C*} ; (C ◁
   (ι^{-1} ▷ C*)) ; a_{C,X_{U_A},C*}^{-1} (whisker_assoc). Hence (r_C^{-1} ▷ C*) ; ((C ◁ ι^{-1}) ▷
   C*) = (C ◁ u₀) ; a^{-1}_{C,X_{U_A},C*}, i.e. ι_csh = I_C ; (C ◁ u₀) up to the associator, which
   step 1 leaves implicit. [`mathlib_bicategory_coherence`, `mathlib_bicategory`,
   `def_penumbra_maps_B`]

3. Unfold the left side with step 2 and the definitions of λ_dsh and ⟨⟨r_B⟩⟩: LHS = (⟨⟨M⟩⟩ ◁ I_C) ;
   (W ◁ ((C* ⊙ C) ◁ u₀)) ; (W ◁ (P_C ▷ (X_{U_A} ⊙ C*))) ; (W ◁ l_{X_{U_A} ⊙ C*}) ; (V ◁ (χ^{-1} ▷
   C*)) ; (V ◁ ((id_{M ⊙ U_A} ⊗ l_U) ▷ C*)) ; (V ◁ ((r_M ⊗ id_U) ▷ C*)), a 2-cell W ⊙ C* ⊙ U_I ⇒ W ⊙
   C*; here ⟨⟨M⟩⟩ ◁ (C ◁ u₀) = W ◁ ((C* ⊙ C) ◁ u₀) and ⟨⟨M⟩⟩ ◁ I_C = W ◁ (C* ◁ I_C) by step 1, and
   φ_{M,U_A} = χ^{-1} ; (id ⊗ l_U) by definition. The 1-cells along the way are W ⊙ C* ⊙ U_I, W ⊙ C*
   ⊙ C ⊙ C*, W ⊙ C* ⊙ C ⊙ X_{U_A} ⊙ C*, W ⊙ 1 ⊙ X_{U_A} ⊙ C*, W ⊙ X_{U_A} ⊙ C*, V ⊙ ((M ⊙ U_A) ⊗ (U
   ⊙ U)) ⊙ C*, V ⊙ X_{M ⊙ U_A} ⊙ C*, V ⊙ X_M ⊙ C* = ⟨⟨M⟩⟩. [`def_penumbra_maps_B`,
   `def_penumbra_functors_B`, `def_penumbra`, `def_dual_pair`, `def_monoidal_bicategory`]

4. Interchange law, for η := P_C : C* ⊙ C ⇒ 1 and θ := u₀ : C* ⇒ X_{U_A} ⊙ C*, which act on the
   disjoint factors C* ⊙ C and C* of (C* ⊙ C) ⊙ C*: ((C* ⊙ C) ◁ u₀) ; (P_C ▷ (X_{U_A} ⊙ C*)) = (P_C
   ▷ C*) ; (1 ◁ u₀). Whiskering by W on the left (step 1), LHS = (W ◁ (C* ◁ I_C)) ; (W ◁ (P_C ▷ C*))
   ; (W ◁ (1 ◁ u₀)) ; (W ◁ l_{X_{U_A} ⊙ C*}) ; (V ◁ (χ^{-1} ▷ C*)) ; (V ◁ ((id_{M ⊙ U_A} ⊗ l_U) ▷
   C*)) ; (V ◁ ((r_M ⊗ id_U) ▷ C*)). [`mathlib_whisker_exchange`, `mathlib_bicategory_coherence`]

5. Triangle identity (T2) of the dual pair (C, C*) with coevaluation I_C and evaluation P_C
   (Definition 2.9; Mathlib Bicategory.Adjunction.right_triangle, the right zigzag C* ◁ I_C ⊗≫ P_C ▷
   C* equals (ρ_ C*).hom ≫ (λ_ C*).inv): (C* ◁ I_C) ; (P_C ▷ C*) = r_{C*} ; l_{C*}^{-1} as 2-cells
   C* ⊙ U_I ⇒ 1 ⊙ C*. Hence LHS = (W ◁ r_{C*}) ; (W ◁ l_{C*}^{-1}) ; (W ◁ (1 ◁ u₀)) ; (W ◁
   l_{X_{U_A} ⊙ C*}) ; (V ◁ (χ^{-1} ▷ C*)) ; (V ◁ ((id_{M ⊙ U_A} ⊗ l_U) ▷ C*)) ; (V ◁ ((r_M ⊗ id_U)
   ▷ C*)). [`def_dual_pair`, `def_2_dualizable`, `mathlib_bicategory_coherence`]

6. Naturality of the left unitor in the 2-cell u₀ : C* ⇒ X_{U_A} ⊙ C*: (1 ◁ u₀) ; l_{X_{U_A} ⊙ C*} =
   l_{C*} ; u₀, so l_{C*}^{-1} ; (1 ◁ u₀) ; l_{X_{U_A} ⊙ C*} = u₀. Hence LHS = (W ◁ r_{C*}) ; (W ◁
   u₀) ; (V ◁ (χ^{-1} ▷ C*)) ; (V ◁ ((id_{M ⊙ U_A} ⊗ l_U) ▷ C*)) ; (V ◁ ((r_M ⊗ id_U) ▷ C*)), where
   W ◁ u₀ : W ⊙ C* ⇒ W ⊙ X_{U_A} ⊙ C* inserts the unit 1-cell 1 before C* and rewrites it as X_{U_A}
   = U_A ⊗ U. [`mathlib_bicategory_coherence`, `mathlib_associator_unitor_naturality`]

7. Unit coherence of B, moving the insertion of the unit 1-cell from C* to X_M: by the triangle
   axiom a_{X_M, 1, C*} ; (X_M ◁ l_{C*}) = r_{X_M} ▷ C*, X_M ◁ l_{C*}^{-1} = (r_{X_M}^{-1} ▷ C*) up
   to the associator, and X_M ◁ (ι^{-1} ▷ C*) = (X_M ◁ ι^{-1}) ▷ C* up to the associator; so,
   writing W ◁ u₀ = V ◁ (X_M ◁ u₀) and collecting the whiskerings ▷ C* (step 1), LHS = (W ◁ r_{C*})
   ; (V ◁ (Φ ▷ C*)) with Φ := r_{X_M}^{-1} ; (X_M ◁ ι^{-1}) ; χ^{-1}_{(M,U),(U_A,U)} ; (id_{M ⊙ U_A}
   ⊗ l_U) ; (r_M ⊗ id_U) : X_M ⇒ X_M. [`mathlib_bicategory_coherence`]

8. Functoriality of ⊗ on 2-cells (the pseudofunctor ⊗ : B × B → B preserves vertical composition,
   Mathlib PrelaxFunctor.map₂_comp; 2-cells of B × B compose componentwise,
   mathlib_product_bicategory): (id_{M ⊙ U_A} ⊗ l_U) ; (r_M ⊗ id_U) = ⊗.map₂((id_{M ⊙ U_A}, l_U) ;
   (r_M, id_U)) = ⊗.map₂(r_M, l_U) = r_M ⊗ l_U; and l_U = r_U at the unit 1-cell U (Mathlib
   Bicategory.unitors_equal), so this is r_M ⊗ r_U = ⊗.map₂(r_{(M,U)}), where r_{(M,U)} = (r_M, r_U)
   is the right unitor of B × B at the 1-cell (M, U) : (A, A*) → (A, A*). So Φ = r_{X_M}^{-1} ; (X_M
   ◁ ι^{-1}) ; χ^{-1}_{(M,U),(U_A,U)} ; ⊗.map₂(r_{(M,U)}). [`def_monoidal_bicategory`,
   `mathlib_pseudofunctor`, `mathlib_product_bicategory`, `mathlib_bicategory_coherence`]

9. Right unit axiom of the pseudofunctor ⊗ at the 1-cell (M, U) of B × B (here (M, U) ⊙ U_{(A,A*)} =
   (M ⊙ U_A, U ⊙ U), U_{(A,A*)} = (U_A, U), ⊗(U_{(A,A*)}) = X_{U_A}, mapComp_{(M,U),(U_A,U)} = χ,
   mapId_{(A,A*)} = ι): ⊗.map₂(r_{(M,U)}) = χ_{(M,U),(U_A,U)} ; (X_M ◁ ι) ; r_{X_M}. Substituting, Φ
   = r_{X_M}^{-1} ; (X_M ◁ ι^{-1}) ; χ^{-1} ; χ ; (X_M ◁ ι) ; r_{X_M} = id_{X_M}.
   [`mathlib_pseudofunctor_right_unitor`, `def_monoidal_bicategory`]

10. Hence LHS = (W ◁ r_{C*}) ; (V ◁ (id_{X_M} ▷ C*)) = W ◁ r_{C*}, and W ◁ r_{C*} = r_{W ⊙ C*} =
   r_{⟨⟨M⟩⟩} up to the associator (r_{f ⊙ g} = a ; (f ◁ r_g), Mathlib rightUnitor_comp), which is
   r_T at ⟨⟨M⟩⟩. This is equation (P6). [`mathlib_bicategory_coherence`,
   `mathlib_endomorphism_monoidal_category`, `def_penumbra`]
-/

theorem right_unitality_dsh {A : B} (M : A ⟶ A) :
    MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.dsh data A).obj M)
          (PenumbraMapsB.iota_csh data A) ≫
        PenumbraMapsB.lambda_dsh data M (𝟙 A) ≫
        (PenumbraFunctorsB.dsh data A).map (Bicategory.rightUnitor M).hom =
      (MonoidalCategoryStruct.rightUnitor ((PenumbraFunctorsB.dsh data A).obj M)).hom := by
  rw [EndMonoidal.whiskerLeft_def, EndMonoidal.rightUnitor_def]
  exact (data A).right_unitality_dsh M

open MonoidalCategory in
/-- The statement has the shape of the field `Cattrace.Penumbra.right_unitality_dsh`, with the monoidal
notations of `T = I ⟶ I`. -/
example {A : B} (M : A ⟶ A) :
    (PenumbraFunctorsB.dsh data A).obj M ◁ PenumbraMapsB.iota_csh data A ≫
        PenumbraMapsB.lambda_dsh data M (𝟙 A) ≫
        (PenumbraFunctorsB.dsh data A).map (Bicategory.rightUnitor M).hom =
      (ρ_ ((PenumbraFunctorsB.dsh data A).obj M)).hom :=
  right_unitality_dsh data M

end PenumbraFunctorsB

end Cattrace
