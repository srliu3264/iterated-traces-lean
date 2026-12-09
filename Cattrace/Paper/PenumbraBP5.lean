import Cattrace.Paper.PenumbraMapsB

/-!
# (P5): left unitality of `⟨−⟩` for the penumbra of Theorem 6.18

DAG node `lem_penumbra_B_P5`. Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
proof of Theorem 6.18 (`literature/iterated_traces-src/iterated_traces.tex` lines 1262-1264: "the required
commutative diagrams follow from conditions on the bicategory and the triangle identities in Figures
`fig:coeval_1_cell` and `fig:coeval_1_cell_2`"); the equation is the fifth square of the figure `def:penumbra`
(lines 848-851; PDF Figure 6.1, third row left), the field `left_unitality_sh` of `Cattrace.Penumbra`
(DAG node `def_penumbra`, (P5)):

`(ι_csh ⊗ id_⟨M⟩) ; λ_sh ; ⟨l_B⟩ = l_T : I ⊗ ⟨M⟩ → ⟨M⟩`, with `λ_sh` at `(U_A, M)`,

for the functors `⟨−⟩ = PenumbraFunctorsB.sh data` (`Cattrace.Paper.PenumbraFunctorsB`, DAG node
`def_penumbra_functors_B`) and the maps `ι_csh = PenumbraMapsB.iota_csh data`, `λ_sh = PenumbraMapsB.lambda_sh data`
(`Cattrace.Paper.PenumbraMapsB`, DAG node `def_penumbra_maps_B`) of a symmetric monoidal bicategory `B` all of
whose 0-cells carry chosen 2-dualizability data `data : ∀ A, TwoDualizableData A`, in the monoidal category
`T = B(I, I)` (DAG node `def_unit_endomorphism_category`): the hom-category `unitObj B ⟶ unitObj B` with G2's
scoped instance `Cattrace.EndMonoidal.endMonoidalCategory` (product `≫`, unit `𝟙 I`, whiskerings those of `B`,
unitors `λ_`, `ρ_` of `B`), the instance `Cattrace.Paper.PenumbraMapsB` checks its shapes against.

## Statement

`PenumbraFunctorsB.left_unitality_sh data M`, in exactly the shape of the field it will instantiate in
`thm_monoidal_to_umbra`'s `Penumbra`:

`iota_csh A ▷ (sh A).obj M ≫ lambda_sh (𝟙 A) M ≫ (sh A).map (Bicategory.leftUnitor M).hom = (λ_ ((sh A).obj M)).hom`,

where `▷` is the right whiskering of `T` (`MonoidalCategoryStruct.whiskerRight`, which under the `EndMonoidal`
instance is `B`'s `▷` on 2-cells of `I ⟶ I`) and `λ_` on the right is the left unitor of `T`
(`MonoidalCategoryStruct.leftUnitor`, `B`'s `λ_` at the 1-cell `⟨M⟩ : I → I`); `Bicategory.leftUnitor M` is
`l_B : U_A ⊙ M ⇒ M`. The monoidal structure of `T` is written by name, as `PenumbraMapsB` does, to keep clear
of the `⊗` of 0-cells and of `B`'s own `▷`; `(sh A).map (Bicategory.leftUnitor M).hom` is `⟨l_B⟩`.

## Proof (the node's seven steps; proved below)

In Lean: step 0 is `change` (the `EndMonoidal` instance is the bicategory's structure by `rfl`) and the
unfolding of `iotaCsh`, `lambdaSh`; steps 2-5 are a `calc` whose coherence steps are the `bicategory`
tactic (the structural cells that `⊗≫` inserts, the triangle axiom, `leftUnitor_comp`), with one
`whisker_exchange` (the unit constraint `u` on the first `C` past `P_C`) and `d.adjCoev.left_triangle`
(the left zigzag of `C ⊣ C*`, presented by `bicategory` as `leftZigzag`); step 6 is `core`, proved by
`PrelaxFunctor.map₂_comp`, the componentwise unitor of `B × B` (`Prod.ext`) and `Pseudofunctor.map₂_left_unitor`,
then `Iso.inv_hom_id`, `inv_hom_whiskerRight`. No axiom beyond `propext`, `Classical.choice`, `Quot.sound`.

Notation: `U := U_{A*}`, `b := b_{A,A*}`, `Y := b ⊙ E`, `X := (M ⊗ U) ⊙ Y`, so `⟨M⟩ = C ⊙ X` and
`⟨U_A ⊙ M⟩ = C ⊙ (((U_A ⊙ M) ⊗ U) ⊙ Y)`; `u : U_{A⊗A*} ⇒ U_A ⊗ U` the unit constraint of `⊗` at `(A, A*)`
(`((tensorFun B).mapId (A, A*)).inv`), `χ : (U_A ⊗ U) ⊙ (M ⊗ U) ⇒ (U_A ⊙ M) ⊗ (U ⊙ U)` its composition
constraint at `(U_A, U), (M, U)` (the paper's interchange 2-cell, `(tensorRightComp (𝟙 A) M A*).inv`).

1. **Unfolding.** `ι_csh = I_C ; (r_C⁻¹ ▷ C*) ; ((C ◁ u) ▷ C*)` ([K1]-[K3] of `PenumbraMapsB.iotaCsh`);
   `λ_sh (U_A, M) = α_1 ; ((C ⊙ (U_A ⊗ U)) ◁ (P_C ▷ X)) ; ((C ⊙ (U_A ⊗ U)) ◁ l_X) ; α_2 ; (C ◁ (χ ▷ Y)) ;
   (C ◁ ((id ⊗ l_U) ▷ Y))` ([I1]-[I3] of `lambdaSh`, with the associators `α_1`, `α_2` that `⊗≫` inserts);
   `⟨l_B⟩ = C ◁ ((l_M ⊗ id_U) ▷ Y)` (`sh_map`); `l_T = l_{C ⊙ X}`. Any other arrangement of the structural cells
   between the same 1-cells is the same 2-cell (`mathlib_bicategory_coherence`).
2. **Interchange.** With `θ := r_C⁻¹ ; (C ◁ u) : C ⇒ C ⊙ (U_A ⊗ U)`, `ι_csh = I_C ; (θ ▷ C*)`; `θ` acts on the
   first factor `C` of `(C ⊙ C*) ⊙ (C ⊙ X)` while `P_C ▷ X` and `l_X` act on `C* ⊙ C ⊙ X`, so by
   `whisker_exchange` and the naturality of the associator the left side is
   `(I_C ▷ (C ⊙ X)) ; α_1' ; (C ◁ (P_C ▷ X)) ; (C ◁ l_X) ; (θ ▷ X) ; α_2 ; (C ◁ (χ ▷ Y)) ; (C ◁ ((id ⊗ l_U) ▷ Y)) ;
   (C ◁ ((l_M ⊗ id_U) ▷ Y))`.
3. **The triangle identity of `C ⊣ C*`.** The first four factors are `Λ = a⁻¹_{U_I,C,X} ; (((I_C ▷ C) ; a_{C,C*,C} ;
   (C ◁ P_C) ; r_C) ▷ X)` (naturality of the associator, the triangle axiom of `B`); (T1) of the dual pair
   `(C, C*, I_C, P_C)` (`d.adjCoev.left_triangle`, DAG node `def_dual_pair`; Figure 6.19, third subfigure)
   gives `(I_C ▷ C) ; a ; (C ◁ P_C) ; r_C = l_C`, so `Λ = a⁻¹ ; (l_C ▷ X) = l_{C ⊙ X} = l_T`
   (`leftUnitor_comp`). Hence the left side is `l_T ; Ψ` with `Ψ := (θ ▷ X) ; α_2 ; (C ◁ (χ ▷ Y)) ;
   (C ◁ ((id ⊗ l_U) ▷ Y)) ; (C ◁ ((l_M ⊗ id_U) ▷ Y)) : C ⊙ X ⇒ C ⊙ X`.
4. **`Ψ` is a whiskering by `C`.** `(θ ▷ X) ; a_{C, U_A ⊗ U, X} = (C ◁ l_X⁻¹) ; (C ◁ (u ▷ X))` (naturality of the
   associator and the triangle axiom), so `Ψ = C ◁ Ψ'` with
   `Ψ' = l_X⁻¹ ; (u ▷ X) ; a⁻¹ ; (χ ▷ Y) ; ((id ⊗ l_U) ▷ Y) ; ((l_M ⊗ id_U) ▷ Y) : X ⇒ X`.
5. **`Ψ'` is a whiskering by `Y`.** `l_X⁻¹ = (l⁻¹_{M ⊗ U} ▷ Y) ; a` (`leftUnitor_comp_inv`), the associators
   cancel against `u ▷ X`, and `((id ⊗ l_U) ; (l_M ⊗ id_U)) = l_M ⊗ l_U` (`⊗` preserves vertical composition of
   2-cells, `PrelaxFunctor.map₂_comp`); so `Ψ' = Ψ'' ▷ Y` with `Ψ'' = l⁻¹_{M ⊗ U} ; (u ▷ (M ⊗ U)) ; χ ; (l_M ⊗ l_U)`.
6. **The left unit axiom of `⊗`.** For the 1-cell `(M, U)` of `B × B`, `l_{(M,U)} = (l_M, l_U)`, and
   `Pseudofunctor.map₂_left_unitor` (DAG node `mathlib_pseudofunctor_left_unitor`) reads
   `l_M ⊗ l_U = χ⁻¹ ; (u⁻¹ ▷ (M ⊗ U)) ; l_{M ⊗ U}`, i.e. `(u ▷ (M ⊗ U)) ; χ ; (l_M ⊗ l_U) = l_{M ⊗ U}`; hence
   `Ψ'' = l⁻¹_{M ⊗ U} ; l_{M ⊗ U} = id`.
7. **Conclusion.** `Ψ = C ◁ (id ▷ Y) = id_{⟨M⟩}`, so the left side is `l_T ; id = l_T`: (P5). Only the triangle
   identity of `C ⊣ C*` on `C` and the left unit axiom of `⊗` are used; the braiding, `E` and `E ⊣ E*` are inert.

Conventions as in `Cattrace.Paper.PenumbraMapsB`: composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`);
`X ⊗ Y`, `f ⊗ₘ g` the tensor product of `B`; the bicategory's isomorphisms are written by name.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod

namespace Cattrace

namespace PenumbraFunctorsB

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A)

/-- **(P5), left unitality of `⟨−⟩`** for the penumbra of Theorem 6.18 (DAG node `lem_penumbra_B_P5`; the fifth
square of the figure `def:penumbra`, `iterated_traces.tex` lines 848-851; the field `left_unitality_sh` of
`Cattrace.Penumbra`): for every 0-cell `A` and `M ∈ B(A, A)`,
`(ι_csh ⊗ id_⟨M⟩) ; λ_sh(U_A, M) ; ⟨l_B⟩ = l_T` as maps `I ⊗ ⟨M⟩ → ⟨M⟩` of `T = B(I, I)`, where `⊗` is the
product `≫` of `T`, `l_B : U_A ⊙ M ⇒ M` the left unitor of `B(A, A)` and `l_T` the left unitor of `T` at `⟨M⟩`.

**Proof** (the node's seven steps, in the module docstring): unfold `ι_csh = I_C ; (r_C⁻¹ ▷ C*) ; ((C ◁ u) ▷ C*)`
and `λ_sh = P_C ; l ; χ ; (id ⊗ l_U)` (`PenumbraMapsB`); move the unit-constraint cell `θ = r_C⁻¹ ; (C ◁ u)` past
`P_C` by the interchange law (`whisker_exchange`) and the naturality of the associator; the triangle identity (T1)
of the dual pair `C ⊣ C*` (`(data A).adjCoev.left_triangle`, Figure 6.19) turns `I_C`, `P_C` and the unitors into
`l_T`; what remains is `C ◁ ((l⁻¹_{M ⊗ U} ; (u ▷ (M ⊗ U)) ; χ ; (l_M ⊗ l_U)) ▷ Y)`, whose middle is the identity by the
left unit axiom of the pseudofunctor `⊗` at the 1-cell `(M, U_{A*})` of `B × B` (`Pseudofunctor.map₂_left_unitor`,
with `⊗` preserving vertical composition of 2-cells); so the left side is `l_T`. The braiding `b_{A,A*}`, `E` and the
dual pair `E ⊣ E*` play no part. ∎ -/
theorem left_unitality_sh {A : B} (M : A ⟶ A) :
    MonoidalCategoryStruct.whiskerRight (PenumbraMapsB.iota_csh data A) ((sh data A).obj M) ≫
        PenumbraMapsB.lambda_sh data (𝟙 A) M ≫ (sh data A).map (Bicategory.leftUnitor M).hom =
      (MonoidalCategoryStruct.leftUnitor ((sh data A).obj M)).hom := by
  -- Notation: `d` the data at `A`, `Z = A*`, `C`, `C*`, `η = I_C`, `ε = P_C`, `Y = b ⊙ E`, `X = X_M ⊙ Y`.
  set d := data A with hd
  -- Step 0: the monoidal structure of `T` is the bicategory's (`EndMonoidal`, by `rfl`), and the three maps
  -- unfold to their composites (`iotaCsh`, `lambdaSh`, `sh_map`).
  change d.iotaCsh ▷ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
      d.lambdaSh (𝟙 A) M ≫
      d.coev ◁ ((tensorFun B).map₂ ((Bicategory.leftUnitor M).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷
        (braid A d.dual ≫ d.ev)) =
    (Bicategory.leftUnitor (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))).hom
  dsimp only [TwoDualizableData.iotaCsh, TwoDualizableData.lambdaSh, TwoDualizableData.coevUnit,
    TwoDualizableData.coevCounit]
  -- Step 6 (prepared): the left unit axiom of `⊗` at the 1-cell `(M, U)` of `B × B`, with the merge
  -- `φ_{U_A,M} = χ⁻¹ ; (𝟙 ⊗ l_U)` and `⟨l_B⟩ = (l_M ⊗ 𝟙)`: the cell `Ψ'' : X_M ⇒ X_M` is the identity.
  have core : (Bicategory.leftUnitor (M ⊗ₘ 𝟙 d.dual)).inv ≫
      ((tensorFun B).mapId (A, d.dual)).inv ▷ (M ⊗ₘ 𝟙 d.dual) ≫
      tensorRightMerge (𝟙 A) M d.dual ≫
      (tensorFun B).map₂ ((Bicategory.leftUnitor M).hom ×ₘ 𝟙 (𝟙 d.dual)) = 𝟙 (M ⊗ₘ 𝟙 d.dual) := by
    dsimp only [tensorRightMerge, tensorHom]
    -- `⊗` preserves vertical composition: the two `map₂`'s are one, `map₂ (λ_ (M ×ₘ 𝟙 Z)).hom`.
    have hprod : (𝟙 (𝟙 A ≫ M) ×ₘ (Bicategory.leftUnitor (𝟙 d.dual)).hom) ≫
        ((Bicategory.leftUnitor M).hom ×ₘ 𝟙 (𝟙 d.dual)) =
        (Bicategory.leftUnitor (M ×ₘ 𝟙 d.dual)).hom := by
      apply Prod.ext <;> simp
    rw [Category.assoc, ← PrelaxFunctor.map₂_comp, hprod, (tensorFun B).map₂_left_unitor]
    -- `𝟙 A ×ₘ 𝟙 Z` is `𝟙 (A, Z)` (componentwise identities); the tensorators cancel, then
    -- `u ▷ W ≫ ι.hom ▷ W = 𝟙` (`inv_hom_whiskerRight`) and `l⁻¹ ; l = 𝟙`.
    erw [Iso.inv_hom_id_assoc]
    simp
  -- Steps 2-5 and 7: the main computation.
  calc _ = 𝟙 _ ⊗≫ d.adjCoev.unit ▷ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
          d.coev ◁ (((tensorFun B).mapId (A, d.dual)).inv ▷
              ((d.coevDual ≫ d.coev) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
            (𝟙 A ⊗ₘ 𝟙 d.dual) ◁
              (d.adjCoev.counit ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
          d.coev ◁ (tensorRightMerge (𝟙 A) M d.dual ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          d.coev ◁ ((tensorFun B).map₂ ((Bicategory.leftUnitor M).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷
            (braid A d.dual ≫ d.ev)) := by
        bicategory
    -- Step 2: interchange, `u` on the first `C` past `P_C` on `C* ⊙ C`.
    _ = 𝟙 _ ⊗≫ d.adjCoev.unit ▷ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
          d.coev ◁ (𝟙 (A ⊗ d.dual) ◁
              (d.adjCoev.counit ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
            ((tensorFun B).mapId (A, d.dual)).inv ▷
              (𝟙 (A ⊗ d.dual) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
          d.coev ◁ (tensorRightMerge (𝟙 A) M d.dual ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          d.coev ◁ ((tensorFun B).map₂ ((Bicategory.leftUnitor M).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷
            (braid A d.dual ≫ d.ev)) := by
        rw [← whisker_exchange (f := 𝟙 (A ⊗ d.dual)) (g := 𝟙 A ⊗ₘ 𝟙 d.dual)
          ((tensorFun B).mapId (A, d.dual)).inv
          (d.adjCoev.counit ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))]
    -- Step 3: the left zigzag of `C ⊣ C*` appears on the strand `C`.
    _ = 𝟙 _ ⊗≫ leftZigzag d.adjCoev.unit d.adjCoev.counit ▷
            ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
          d.coev ◁ (((tensorFun B).mapId (A, d.dual)).inv ▷
            ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
          d.coev ◁ (tensorRightMerge (𝟙 A) M d.dual ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          d.coev ◁ ((tensorFun B).map₂ ((Bicategory.leftUnitor M).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷
            (braid A d.dual ≫ d.ev)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((Bicategory.leftUnitor d.coev).hom ≫ (Bicategory.rightUnitor d.coev).inv) ▷
            ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
          d.coev ◁ (((tensorFun B).mapId (A, d.dual)).inv ▷
            ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
          d.coev ◁ (tensorRightMerge (𝟙 A) M d.dual ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          d.coev ◁ ((tensorFun B).map₂ ((Bicategory.leftUnitor M).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷
            (braid A d.dual ≫ d.ev)) := by
        rw [d.adjCoev.left_triangle]
    -- Steps 4-5: everything after `l_T` is `C ◁ (Ψ'' ▷ Y)`.
    _ = (Bicategory.leftUnitor (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))).hom ≫
          d.coev ◁ (((Bicategory.leftUnitor (M ⊗ₘ 𝟙 d.dual)).inv ≫
            ((tensorFun B).mapId (A, d.dual)).inv ▷ (M ⊗ₘ 𝟙 d.dual) ≫
            tensorRightMerge (𝟙 A) M d.dual ≫
            (tensorFun B).map₂ ((Bicategory.leftUnitor M).hom ×ₘ 𝟙 (𝟙 d.dual))) ▷
              (braid A d.dual ≫ d.ev)) := by
        bicategory
    -- Steps 6-7: `Ψ'' = 𝟙`.
    _ = _ := by rw [core]; simp

end PenumbraFunctorsB

end Cattrace
