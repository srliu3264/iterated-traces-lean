import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Paper.ShadowEitherSideNatural
import Cattrace.Paper.ShadowEitherSideAssoc
import Cattrace.Paper.ShadowEitherSideUnitLeft
import Cattrace.Paper.ShadowEitherSideUnit
import Cattrace.Bicategory.Shadow

/-!
# The shadow of a one-sided dualizability datum (Proposition 6.11, lower side): the statements

DAG node `lem_shadow_either_side`. Source: Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems* (`literature/iterated_traces-src/iterated_traces.tex`), Proposition 6.11
(`prop:shadow`) and its proof, lines 1085-1111, with Figures `fig:shadow_isomorphism`,
`fig:shadow_isomorphism_assoc`, `fig:shadow_isomorphism_unit` (`II-shadow_isomorphism*.tex`; local PDF
Figures 6.13-6.15, p. 21); the upper side: proof of Theorem 6.18, lines 1244-1257, PDF Figure 6.26(B).
The two-sided form of the node is the agents' (G1 and G4, 2026-10-25), so that `lem_dual_shadow` does
not repeat the proof.

## The statement (the node)

Let a one-sided dualizability datum `(A', C'_A, E'_A, △_A, △'_A)` of one side be chosen for every 0-cell
`A` of the symmetric monoidal bicategory `B` (`Cattrace.ShadowDatum s A`, `Cattrace.Paper.ShadowEitherSide`;
only `△` enters the functors and `θ`, `△'` is used by the unit axiom through `lem_shadow_triangle_rotation`).
Then the shadow functors `Sh_A : B(A, A) → B(I, I)` (`ShadowDatum.shadowFunctor`) together with the
isomorphisms `θ_{M,N} : Sh_R(M ⊙ N) ≅ Sh_S(N ⊙ M)` (`ShadowDatum.thetaLower`) form a shadow on `B` valued in
the category `B(I, I)` (Definition 2.12, `Cattrace.ShadowStructure`): (N) `θ` is natural in `M` and `N`;
(H) the hexagon; (U) the two unit triangles `θ_{M,U} ; Sh(l°_M) = Sh(r°_M)` and `θ_{U,M} ; Sh(r°_M) = Sh(l°_M)`.

## What is stated here, and the two sides

The library has `θ` for the **lower side only** (`ShadowDatum.thetaLower`; its middle factor `gammaLower`
of `Cattrace.Bicategory.Monoidal.ShadowRearrangement` has no upper counterpart yet, see the docstring of
`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`). So this module states the lower side: the datum is
`δ : ∀ A : B, ShadowDatum .lower A`, the functors are `fun A => (δ A).shadowFunctor` and `θ := thetaLower`.
With the lower data of Definition 6.4 (`OneDualizableData.toShadowDatum`) this is Proposition 6.11
exactly (`prop_shadow`, the node's step 8). The upper side (the second shadow `⟨⟨−⟩⟩` of Theorem 6.18,
`lem_dual_shadow`) needs a statement of its own once the upper `θ` exists; the node's step 7 proves it by
transporting the mirrored lower structure along the natural isomorphism `β_M = C' ◁ (b_{(U_{A'},M)} ▷ E')`
(`lem_braiding_naturality_2cell_natural`) with `Cattrace.ShadowStructure.transport`
(`Cattrace.Bicategory.ShadowTransport`, `lem_shadow_transport_nat_iso`).

## Layout

* `ShadowDatum.shadowStructure δ : ShadowStructure (fun A => (δ A).shadowFunctor)`, the shadow, with
  `θ := thetaLower (δ R) (δ S) M N` and the five axiom fields given by the theorems below.
* The axiom fields are the sibling nodes' theorems where those are landed, and a named theorem with
  `sorry` otherwise: the naturality fields are `lem_shadow_either_side_natural`'s
  `ShadowDatum.thetaLower_naturality_left`, `thetaLower_naturality_right` (landed,
  `Cattrace.Paper.ShadowEitherSideNatural`, imported here, applied at `δ R, δ S`); the hexagon field is `lem_shadow_either_side_assoc`'s theorem
  `ShadowDatum.thetaLower_hexagon` (landed, `Cattrace.Paper.ShadowEitherSideAssoc`, imported here, applied at
  the data `δ R, δ S, δ T'`); `shadowStructure_leftUnitor` from
  `lem_shadow_either_side_unit` (first half of (U), Figure 6.15): the theorem `ShadowDatum.thetaLower_leftUnitor`
  (landed, `Cattrace.Paper.ShadowEitherSideUnit`, imported here, applied at `δ C`; proved from
  `gammaPrime_contraction`, modulo (ZZ)), of which `shadowStructure_leftUnitor` is the one-line instance;
  the rightUnitor field is `lem_shadow_either_side_unit_left`'s theorem `ShadowDatum.thetaLower_rightUnitor`
  (landed, `Cattrace.Paper.ShadowEitherSideUnitLeft`, imported here, applied at `δ C`).

## The node's steps

1. *Data and functors.* For every 0-cell `A` the chosen datum gives the triangle 1-cell `T_A` and the
   functor `Sh_A : B(A, A) → B(I, I)` (`shadowFunctor`), the composite of the hom-functor of `⊗` with the
   pre- and post-composition functors by `C'_A`, `b`, `E'_A`.
2. *The isomorphisms.* `θ_{M,N} = Sh_R(M ◁ (l°⁻¹ ; △_S ▷ N)) ; γ_{M,N} ; Sh_S(N ◁ (△_R⁻¹ ▷ M ; l°))`
   (`thetaLower`: `thetaInsert ≪≫ gammaLower ≪≫ thetaRemove`; Figure 6.13: `△`, `γ`, `△⁻¹`), an isomorphism
   since each factor is one.
3. (N) `θ` is natural in `M` and `N`: `lem_shadow_either_side_natural`.
4. (H) the hexagon of Definition 2.12 (i): `lem_shadow_either_side_assoc` (Figure 6.14).
5. (U) the two unit triangles of Definition 2.12 (ii): `lem_shadow_either_side_unit` (Figure 6.15) and
   `lem_shadow_either_side_unit_left`.
6. *Lower side.* Steps 1-5 are the data and axioms of a shadow on `B` valued in `B(I, I)`, the
   hom-category of `B` at `I` (the underlying category of `def_unit_endomorphism_category`). This is the
   definition `shadowStructure` below.
7. *Upper side.* Through the mirror dictionary, steps 1-5 give the functor
   `Sh°_A(M) = C' ⊙ (U_{A'} ⊗ M) ⊙ b_{A',A} ⊙ E'` with the mirrored `θ°`; the upper functor
   `Sh_A(M) = C' ⊙ b_{A',A} ⊙ (M ⊗ U_{A'}) ⊙ E'` of `shadowFunctor` is naturally isomorphic to it by
   `β_M := C' ◁ (b_{(U_{A'},M)} ▷ E')`, and the upper `θ_{M,N} := β⁻¹ ; θ° ; β` is a shadow structure by
   `ShadowStructure.transport`. (Not stated here; see above.)
8. *Instances.* Lower: a 1-dualizability datum for every 0-cell (Definition 6.4) is a lower datum, and
   `Sh`, `θ` are the paper's shadow and shadow isomorphism (`prop_shadow`). Upper: for 2-dualizable
   0-cells the data `(A*, E*_A, C*_A, △*_A, △*')` are upper data, `Sh_A` is `⟨⟨−⟩⟩` of
   `def_penumbra_functors_B` and `θ` the `θ'` of `lem_dual_shadow`.

## Conventions

As in `Cattrace.Paper.ShadowEitherSide` and `Cattrace.Bicategory.Shadow`: composition is diagrammatic
(`f ≫ g` is "`f` then `g`"); `X ⊗ Y`, `f ⊗ₘ g`; the node's `l°, r°, a°` are Mathlib's `λ_`, `ρ_`, `α_`
of `B`; `Sh_A(α)` is `(shadowFunctor d).map α`; the value category `B(I, I)` is the hom-category
`unitObj B ⟶ unitObj B`.

-- used by: `prop_shadow` (instantiates `shadowStructure` at the lower data `OneDualizableData.toShadowDatum`),
`lem_dual_shadow` (upper side, later), `thm_monoidal_to_umbra`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable (δ : ∀ A : B, ShadowDatum .lower A)

/-- Axiom (U), first triangle of Definition 2.12 (ii) (DAG node `lem_shadow_either_side` step 5;
Figure 6.15, `fig:shadow_isomorphism_unit`): for `M ∈ B(A, A)`, `θ_{M,U_A} ; Sh_A(l°_M) = Sh_A(r°_M)` as
2-cells `Sh_A(M ⊙ U_A) ⇒ Sh_A(M)` (the field `θ_leftUnitor`). Proof: `thetaLower_leftUnitor`
(`Cattrace.Paper.ShadowEitherSideUnit`, `lem_shadow_either_side_unit_lower`), at the datum `δ C`; kept as a
theorem of its own so that no declaration disappears. -/
theorem shadowStructure_leftUnitor {C : B} (M : C ⟶ C) :
    (thetaLower (δ C) (δ C) M (𝟙 C)).hom ≫ ((δ C).shadowFunctor).map (λ_ M).hom =
      ((δ C).shadowFunctor).map (ρ_ M).hom :=
  thetaLower_leftUnitor (δ C) M

/-- **Proposition 6.11 for one-sided data, lower side** (Campbell–Ponto, `prop:shadow`, lines 1085-1111;
DAG node `lem_shadow_either_side`, steps 1-6): for a lower one-sided dualizability datum `δ A` chosen for
every 0-cell `A` of the symmetric monoidal bicategory `B`, the shadow functors `Sh_A = (δ A).shadowFunctor`
with the isomorphisms `θ_{M,N} = thetaLower (δ R) (δ S) M N` form a shadow on `B` valued in the category
`B(I, I)` (Definition 2.12, `Cattrace.ShadowStructure`): naturality of `θ` in both variables, the hexagon
and the two unit triangles: naturality is `thetaLower_naturality_left/right` (`lem_shadow_either_side_natural`), the hexagon is `thetaLower_hexagon` (`lem_shadow_either_side_assoc`), the second unit triangle is `thetaLower_rightUnitor` (`lem_shadow_either_side_unit_left`), and the first unit triangle is `shadowStructure_leftUnitor` above (`lem_shadow_either_side_unit`, G1). With the
data of Definition 6.4 (`OneDualizableData.toShadowDatum`) this is the paper's shadow, `prop_shadow`. -/
def shadowStructure : ShadowStructure (fun A : B => (δ A).shadowFunctor) where
  θ M N := thetaLower (δ _) (δ _) M N
  θ_naturality_left f N := thetaLower_naturality_left (δ _) (δ _) f N
  θ_naturality_right M _ _ g := thetaLower_naturality_right (δ _) (δ _) M g
  θ_hexagon M N P := thetaLower_hexagon (δ _) (δ _) (δ _) M N P
  θ_leftUnitor M := thetaLower_leftUnitor (δ _) M
  θ_rightUnitor M := thetaLower_rightUnitor (d := δ _) (M := M)

/-- The shadow isomorphism of `shadowStructure δ` is `thetaLower`, by definition. -/
@[simp] theorem shadowStructure_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (shadowStructure δ).θ M N = thetaLower (δ R) (δ S) M N :=
  rfl

end Cattrace.ShadowDatum
