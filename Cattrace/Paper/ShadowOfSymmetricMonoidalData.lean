import Cattrace.Bicategory.Shadow
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Paper.ShadowEitherSideShadow

/-!
# The shadow of Proposition 6.11: the data

The construction behind Proposition 6.11 of J. A. Campbell, K. Ponto, *Iterated traces in 2-categories
and Lefschetz theorems* (arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`,
`prop:shadow`, line 1085; proof lines 1090-1111, the circuit after line 1091 and Figure
`fig:shadow_isomorphism`, `II-shadow_isomorphism.tex`, PDF Figure 6.13, p. 21): for a symmetric monoidal
bicategory `B` with a 1-dualizability datum `data A = (A*, C_A, E_A, △_A, △_{A*})` (Definition 6.4,
`Cattrace.OneDualizableData A`) chosen for every 0-cell `A`,

* the functors `⟨−⟩_A : B(A, A) → B(I, I)`, `⟨M⟩_A = C_A ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E_A`
  (`ShadowOfSymmetricMonoidal.sh data A`): the lower shadow functor of DAG node
  `def_shadow_functor_either_side` for the datum of `A` read as a lower one-sided datum,
  `ShadowDatum.shadowFunctor (data A).toShadowDatum` (`Cattrace.Paper.ShadowEitherSide`);
* the shadow isomorphisms `θ_{M,N} : ⟨M ⊙ N⟩_R ≅ ⟨N ⊙ M⟩_S` of Figure 6.13
  (`ShadowOfSymmetricMonoidal.theta data M N`): `ShadowDatum.thetaLower` of DAG node
  `def_shadow_isomorphism_either_side` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`), the composite
  "insert the triangle `△_S` after `M`, rearrange by `γ`, remove the triangle `△_R` before `M`";
* the shadow structure on these functors with this `θ` (`ShadowOfSymmetricMonoidal.shadowStructure data`):
  the general theorem of DAG node `lem_shadow_either_side`, `ShadowDatum.shadowStructure`
  (`Cattrace.Paper.ShadowEitherSideShadow`), at the lower data `fun A => (data A).toShadowDatum`; its five
  axiom fields are the sibling nodes `lem_shadow_either_side_natural` (`thetaLower_naturality_left/right`),
  `lem_shadow_either_side_assoc` (`thetaLower_hexagon`) and `lem_shadow_either_side_unit`
  (`thetaLower_leftUnitor/rightUnitor`), as that module records them;
* the bundled shadow `ShadowOfSymmetricMonoidal.shadow data : Shadow B (unitObj B ⟶ unitObj B)`
  (`Cattrace.Shadow`), "a shadow on `B` valued in `B(I, I)`".

The target theorem `Cattrace.shadowOfSymmetricMonoidal` (`Cattrace.Targets.ShadowOfSymmetricMonoidal`, DAG
node `prop_shadow`) asserts the five shadow axioms for `sh` and `theta`; this module holds the data, as
`Cattrace.Paper.PenumbraDualPair` holds the data of Lemma 5.2, because a target module holds its target
theorem only (`dag/README.md` § Modules). The statement of Theorem 6.18 (`thm_monoidal_to_umbra`) builds
its umbra's first shadow from `shadowStructure`.

## Conventions

As in `Cattrace.Paper.ShadowEitherSide`: `B(A, A)` is `A ⟶ A`, `M ⊙ N` (first `M`, then `N`) is `M ≫ N`,
`U_A` is `𝟙 A`, `I` is `unitObj B`, `X ⊗ Y`, `f ⊗ₘ g` the tensor of the monoidal bicategory,
`b_{X,Y} = braid X Y` the braiding; composition is diagrammatic, `f ≫ g` = "`f` then `g`". `sh` and `theta`
are `abbrev`s, so that their values unfold to the library's composites (`sh_obj`, `theta_hom`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace ShadowOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  (data : ∀ A : B, OneDualizableData A)

/-- The shadow functor `⟨−⟩_A : B(A, A) → B(I, I)` of Proposition 6.11 for the 0-cell `A`:
`⟨M⟩_A = C_A ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E_A` (the circuit after line 1091 of the paper: `C`, then
`M ⊗ U`, then `E`, "with the symmetry where the circuit crosses"), on 2-cells by whiskering; the lower
shadow functor `ShadowDatum.shadowFunctor` of the datum `data A` read as a lower one-sided datum
(DAG node `def_shadow_functor_either_side`; `prop_shadow`, step 2). -/
abbrev sh (A : B) : (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B) :=
  ShadowDatum.shadowFunctor (data A).toShadowDatum

/-- `⟨M⟩_A = C_A ⊙ ((M ⊗ U_{A*}) ⊙ (b_{A,A*} ⊙ E_A))`, the paper's composite bracketed from the right. -/
theorem sh_obj (A : B) (M : A ⟶ A) :
    (sh data A).obj M =
      (data A).coev ≫ ((M ⊗ₘ 𝟙 (data A).dual) ≫ (braid A (data A).dual ≫ (data A).ev)) :=
  rfl

/-- On a 2-cell `α : M ⇒ M'`, `⟨α⟩_A = C_A ◁ ((α ⊗ 1_{U_{A*}}) ▷ (b_{A,A*} ⊙ E_A))`. -/
theorem sh_map (A : B) {M M' : A ⟶ A} (α : M ⟶ M') :
    (sh data A).map α =
      (data A).coev ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (data A).dual)) ▷
        (braid A (data A).dual ≫ (data A).ev)) :=
  rfl

/-- The shadow isomorphism `θ_{M,N} : ⟨M ⊙ N⟩_R ≅ ⟨N ⊙ M⟩_S` of Proposition 6.11 (Figure 6.13 of the PDF,
GOAL.md's Figure 10; proof of Proposition 6.11, line 1107): `ShadowDatum.thetaLower` for the data of `R`
and `S`, the composite `Sh_R(M ◁ (l⁻¹ ; (△_S ▷ N))) ; γ_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l))` — insert the
triangle of `S` after `M`, rearrange, remove the triangle of `R` before `M` (DAG node
`def_shadow_isomorphism_either_side`; `prop_shadow`, step 3). -/
abbrev theta {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (sh data R).obj (M ≫ N) ≅ (sh data S).obj (N ≫ M) :=
  ShadowDatum.thetaLower (data R).toShadowDatum (data S).toShadowDatum M N

/-- `θ_{M,N}` as the paper's composite of the three 2-cells of Figure 6.13 (`thetaLower_hom`). -/
theorem theta_hom {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (theta data M N).hom =
      (sh data R).map (M ◁ ((λ_ N).inv ≫ (data S).triangle.hom ▷ N)) ≫
        (ShadowDatum.gammaLower (data R).toShadowDatum (data S).toShadowDatum M N).hom ≫
        (sh data S).map (N ◁ ((data R).triangle.inv ▷ M ≫ (λ_ M).hom)) :=
  rfl

/-- The shadow structure of Proposition 6.11 on the functors `⟨−⟩_A`, with the isomorphisms `θ`
(Definition 2.12, `Cattrace.ShadowStructure`): the general theorem of DAG node `lem_shadow_either_side`,
`ShadowDatum.shadowStructure`, at the lower data `fun A => (data A).toShadowDatum` (`prop_shadow`, step 4).
Its `θ` is `theta data` by definition (`shadowStructure_θ`); its five axiom fields are the named theorems
of `Cattrace.Paper.ShadowEitherSideShadow` (naturality in each variable, the hexagon, the two unit
triangles; the sibling nodes `lem_shadow_either_side_natural`, `_assoc`, `_unit`). No `sorry` of its own. -/
def shadowStructure : ShadowStructure (fun A : B => sh data A) :=
  ShadowDatum.shadowStructure (fun A => (data A).toShadowDatum)

/-- The isomorphism of the shadow structure is `θ_{M,N}`, by definition. -/
@[simp]
theorem shadowStructure_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (shadowStructure data).θ M N = theta data M N :=
  rfl

/-- The shadow of Proposition 6.11 as a bundled shadow on `B` valued in `B(I, I)` (`Cattrace.Shadow`):
the functors `⟨−⟩_A` with their shadow structure. -/
def shadow : Shadow B (unitObj B ⟶ unitObj B) where
  sh A := sh data A
  str := shadowStructure data

@[simp] theorem shadow_sh (A : B) : (shadow data).sh A = sh data A := rfl

@[simp] theorem shadow_str : (shadow data).str = shadowStructure data := rfl

end ShadowOfSymmetricMonoidal

end Cattrace
