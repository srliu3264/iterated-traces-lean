import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Paper.ShadowEitherSideNaturalUpper
import Cattrace.Paper.ShadowEitherSideAssocUpper
import Cattrace.Paper.ShadowEitherSideUnitLeftUpper
import Cattrace.Paper.ShadowEitherSideUnitUpper
import Cattrace.Bicategory.Shadow

/-!
# The shadow of an upper one-sided dualizability datum (the second shadow of Theorem 6.18): the statements

DAG node `lem_shadow_either_side_upper` (the upper side of `lem_shadow_either_side`; the mirror of
`lem_shadow_either_side_lower`, stated in `Cattrace.Paper.ShadowEitherSideShadow`). Source: Campbell–Ponto,
*Iterated traces in 2-categories and Lefschetz theorems* (`literature/iterated_traces-src/iterated_traces.tex`),
proof of Theorem 6.18, lines 1244-1257 ("Then Proposition 6.11 implies there is a second shadow defined on
`B(A, A)` as the bicategorical composition" `E*`, `b`, `M ⊗ U`, `C*`; PDF Figure 6.26(B)), read as the mirror
of the proof of Proposition 6.11 (lines 1090-1111, Figures 6.13-6.15) with the braiding before `M`.

## The statement (the node)

Let an upper one-sided dualizability datum `(A', C'_A, E'_A, △_A, △'_A)` be chosen for every 0-cell `A` of the
symmetric monoidal bicategory `B` (`δ A : ShadowDatum .upper A`, `Cattrace.Paper.ShadowEitherSide`:
`C'_A : I → A' ⊗ A`, `E'_A : A ⊗ A' → I`, `T_A = R_A⁻¹ ⊙ (U_A ⊗ C'_A) ⊙ a⁻¹ ⊙ (E'_A ⊗ U_A) ⊙ L_A`,
`△_A : U_A ≅ T_A`). Then the upper shadow functors `Sh_A(M) = C'_A ⊙ b_{A',A} ⊙ (M ⊗ U_{A'}) ⊙ E'_A`
(`(δ A).shadowFunctor`) with the upper shadow isomorphisms `θ^{up}_{M,N} : Sh_R(M ⊙ N) ≅ Sh_S(N ⊙ M)`
(`thetaUpper (δ R) (δ S) M N`, `Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`:
`Sh_R(M ◁ (l°⁻¹ ; △_S ▷ N)) ; γ^{up}_{M,N} ; Sh_S(N ◁ (△_R⁻¹ ▷ M ; l°))`, with
`γ^{up} = β⁻¹ ; γ° ; β` the mirror rearrangement conjugated by the transport `β : Sh° ≅ Sh` of
`Cattrace.Paper.ShadowUpperTransport`) form a shadow on `B` valued in the category `B(I, I)`
(Definition 2.12, `Cattrace.ShadowStructure`):
(N) `Sh_R(α ⊙ β) ; θ^{up}_{M',N'} = θ^{up}_{M,N} ; Sh_S(β ⊙ α)`;
(H) `θ^{up}_{M⊙N,Q} ; Sh_P(a°⁻¹_{Q,M,N}) = Sh_R(a°_{M,N,Q}) ; θ^{up}_{M,N⊙Q} ; Sh_S(a°_{N,Q,M}) ; θ^{up}_{N,Q⊙M}`;
(U) `θ^{up}_{M,U_A} ; Sh_A(l°_M) = Sh_A(r°_M)` and `θ^{up}_{U_A,M} ; Sh_A(r°_M) = Sh_A(l°_M)`.

## Layout (the mirror of `ShadowEitherSideShadow`)

* `ShadowDatum.shadowStructureUpper δ : ShadowStructure (fun A => (δ A).shadowFunctor)`, the shadow, with
  `θ := thetaUpper (δ R) (δ S) M N` and the five axiom fields given by the theorems below.
* The axiom fields are the sibling nodes' theorems where those are landed, and a named theorem with `sorry`
  here otherwise: (N) `thetaUpper_naturality_left`, `thetaUpper_naturality_right` (G1,
  `Cattrace.Paper.ShadowEitherSideNaturalUpper`, `lem_shadow_either_side_natural_upper`, imported; the node's
  joint form `thetaUpper_naturality` is derived from them below); (H) `thetaUpper_hexagon` (G1,
  `Cattrace.Paper.ShadowEitherSideAssocUpper`, `lem_shadow_either_side_assoc_upper`, imported); (U)
  `thetaUpper_rightUnitor` (G4, `Cattrace.Paper.ShadowEitherSideUnitLeftUpper`,
  `lem_shadow_either_side_unit_left_upper`, imported) and `thetaUpper_leftUnitor` (G3,
  `Cattrace.Paper.ShadowEitherSideUnitUpper`, `lem_shadow_either_side_unit_upper`, imported). So this module
  states no axiom itself; its one proof is the joint form of (N). The names mirror the lower theorems `thetaLower_naturality_left/right`, `thetaLower_hexagon`,
  `thetaLower_rightUnitor` of `Cattrace.Paper.ShadowEitherSideNatural/Assoc/UnitLeft` and the lower module's
  `shadowStructure_leftUnitor`.

## The node's steps

1. *Functors.* The upper `Sh_A` of `def_shadow_functor_either_side` (`shadowFunctor`, a functor as there), the
   mirror functor `Sh°_A(M) = C' ⊙ (U_{A'} ⊗ M) ⊙ b_{A',A} ⊙ E'` and the natural isomorphism `β : Sh°_A ≅ Sh_A`
   of `def_shadow_functor_upper_transport` (`mirrorShadowFunctor`, `shadowTransport`).
2. *Isomorphisms.* `θ^{up}_{M,N}` of `def_shadow_isomorphism_either_side_upper` (`thetaUpper`), invertible as a
   composite of invertible 2-cells (`△` invertible, `γ^{up}` invertible, `Sh` of an isomorphism).
3. (N): `lem_shadow_either_side_natural_upper`.
4. (H): `lem_shadow_either_side_assoc_upper`.
5. (U): `lem_shadow_either_side_unit_upper` and `lem_shadow_either_side_unit_left_upper`.
6. Steps 1-5 are the data and axioms of a shadow valued in the hom-category `B(I, I)` (`def_shadow`; the
   underlying category of `def_unit_endomorphism_category` (a)): the definition `shadowStructureUpper` below.
   Equivalently, the mirrored lower structure `(Sh°, θ°)` is a shadow by the mirror of the lower proof and
   transporting it along `β` (`lem_shadow_transport_nat_iso`, `Cattrace.ShadowStructure.transport`) gives
   `(Sh, θ^{up})`; the two descriptions of `θ^{up}` agree by definition (`thetaUpper_eq_mirror`).
7. *Instance.* With the upper data `(A*, E*_A, C*_A, △*_A, △*'_A)` of `def_triangle_star` for 2-dualizable
   0-cells (`TwoDualizableData.upperShadowDatum`), `Sh_A` is literally `⟨⟨−⟩⟩` of `def_penumbra_functors_B`
   (`TwoDualizableData.dsh_eq_upper_shadowFunctor : d.dsh = shadowFunctor d.upperShadowDatum`, `rfl`, in
   `Cattrace.Paper.PenumbraFunctorsB`) and `θ^{up}` is the `θ'` of `lem_dual_shadow`; so
   `shadowStructureUpper (fun A => (D A).upperShadowDatum)` is a `ShadowStructure (fun A => (D A).dsh)` by
   `rfl` on the functors. Not restated here; it belongs to `lem_dual_shadow`.

## Conventions

As in `Cattrace.Paper.ShadowEitherSide` and `Cattrace.Bicategory.Shadow`: composition is diagrammatic (`f ≫ g`
is "`f` then `g`"); the node's `l°, r°, a°` are Mathlib's `λ_`, `ρ_`, `α_` of `B`; `α ⊙ β := (α ▷ N) ; (M' ◁ β)`;
`Sh_A(α)` is `(shadowFunctor d).map α`; the value category `B(I, I)` is the hom-category `unitObj B ⟶ unitObj B`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Naturality

variable {R S : B} (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)

/-- Axiom (N) in the node's joint form: for `α : M ⇒ M'`, `β : N ⇒ N'`,
`Sh_R(α ⊙ β) ; θ^{up}_{M',N'} = θ^{up}_{M,N} ; Sh_S(β ⊙ α)` with `α ⊙ β = (α ▷ N) ; (M' ◁ β)` (step 4 of
`lem_shadow_either_side_natural_upper`): from the two one-variable forms by functoriality and one interchange. -/
theorem thetaUpper_naturality {M M' : R ⟶ S} {N N' : S ⟶ R} (α : M ⟶ M') (β : N ⟶ N') :
    (shadowFunctor dR).map (α ▷ N ≫ M' ◁ β) ≫ (thetaUpper dR dS M' N').hom =
      (thetaUpper dR dS M N).hom ≫ (shadowFunctor dS).map (β ▷ M ≫ N' ◁ α) := by
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, thetaUpper_naturality_right, ← Category.assoc,
    thetaUpper_naturality_left, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, whisker_exchange]

end Naturality

variable (δ : ∀ A : B, ShadowDatum .upper A)

/-- **The second shadow of Theorem 6.18, for upper one-sided data** (Campbell–Ponto, proof of Theorem 6.18, lines
1244-1257, Figure 6.26(B): "Proposition 6.11 implies there is a second shadow"; DAG node
`lem_shadow_either_side_upper`, steps 1-6): for an upper one-sided dualizability datum `δ A` chosen for every
0-cell `A` of the symmetric monoidal bicategory `B`, the upper shadow functors `Sh_A = (δ A).shadowFunctor` with
the isomorphisms `θ^{up}_{M,N} = thetaUpper (δ R) (δ S) M N` form a shadow on `B` valued in the category `B(I, I)`
(Definition 2.12, `Cattrace.ShadowStructure`): naturality of `θ^{up}` in both variables
(`thetaUpper_naturality_left/right`, `lem_shadow_either_side_natural_upper`), the hexagon (`thetaUpper_hexagon`,
`lem_shadow_either_side_assoc_upper`), the first unit triangle (`thetaUpper_leftUnitor`,
`lem_shadow_either_side_unit_upper`) and the second unit triangle (`thetaUpper_rightUnitor` of
`Cattrace.Paper.ShadowEitherSideUnitLeftUpper`, `lem_shadow_either_side_unit_left_upper`). With the upper data
`TwoDualizableData.upperShadowDatum` of `def_triangle_star` the functors are `⟨⟨−⟩⟩` of
`def_penumbra_functors_B` (`TwoDualizableData.dsh_eq_upper_shadowFunctor`, `rfl`) and `θ^{up}` the `θ'` of
`lem_dual_shadow`. The mirror of `shadowStructure` (`Cattrace.Paper.ShadowEitherSideShadow`). -/
def shadowStructureUpper : ShadowStructure (fun A : B => (δ A).shadowFunctor) where
  θ M N := thetaUpper (δ _) (δ _) M N
  θ_naturality_left f N := thetaUpper_naturality_left (δ _) (δ _) f N
  θ_naturality_right M _ _ g := thetaUpper_naturality_right (δ _) (δ _) M g
  θ_hexagon M N P := thetaUpper_hexagon (δ _) (δ _) (δ _) M N P
  θ_leftUnitor M := thetaUpper_leftUnitor (δ _) M
  θ_rightUnitor M := thetaUpper_rightUnitor (δ _) M

/-- The shadow isomorphism of `shadowStructureUpper δ` is `thetaUpper`, by definition. -/
@[simp] theorem shadowStructureUpper_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (shadowStructureUpper δ).θ M N = thetaUpper (δ R) (δ S) M N :=
  rfl

end Cattrace.ShadowDatum
