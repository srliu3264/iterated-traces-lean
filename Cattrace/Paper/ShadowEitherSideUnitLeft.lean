import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Shadow
import Cattrace.Paper.ShadowUnitContractionLeft

/-!
# The unit axiom of the either-side shadow isomorphism, `U_A` on the left (lower side)

DAG node `lem_shadow_either_side_unit_left` (G1's split of Proposition 6.11 through
`lem_shadow_either_side`): the second half of axiom (U) of `lem_shadow_either_side`, the right
triangle of the unit diagram of Definition 2.12 (Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems*, `literature/iterated_traces-src/iterated_traces.tex` lines 328-331), for the
shadow isomorphism `θ` of the lower side (`Cattrace.ShadowDatum.thetaLower`): for a 0-cell `A`, a
one-sided dualizability datum `d` of the lower side for `A` (`Cattrace.ShadowDatum`) and `M ∈ B(A, A)`,

`θ_{U_A,M} ; Sh_A(r°_M) = Sh_A(l°_M)` as 2-cells `Sh_A(U_A ⊙ M) ⇒ Sh_A(M)`.

The paper draws only one of the two unit conditions (line 1110, Figure `fig:shadow_isomorphism_unit`,
PDF Figure 6.15, p. 21) and asserts the other with it (line 1111); this is the other one, the mirror
image of that figure in the `⊙`-direction, `U_A` placed before `M`. It is stated in exactly the shape
of the field `Cattrace.ShadowStructure.θ_rightUnitor` of `Cattrace.Bicategory.Shadow`, so that the
shadow structure of `lem_shadow_either_side` can take it as that field. The first half,
`θ_{M,U_A} ; Sh_A(l°_M) = Sh_A(r°_M)` (the field `θ_leftUnitor`, Figure 6.15 itself), is the node
`lem_shadow_either_side_unit`, proved through `lem_shadow_triangle_rotation`.

Conventions as in `Cattrace.Bicategory.Monoidal.ShadowIsomorphism`: composition is diagrammatic
(`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` its `α ; β`), `λ_` and `ρ_` are the unitors `l°`, `r°` of `B`
for `⊙`, `M ◁ α` and `α ▷ N` the whiskerings; `Sh_A = shadowFunctor d`, `T = d.T`, `△ = d.triangle`,
`U = 𝟙 A`; `θ_{U,M} = thetaLower d d (𝟙 A) M`, with the datum `d` of `A` in both places. Only the
lower side is stated, as `thetaLower` is; the upper side follows the node's mirror dictionary once the
upper `θ` exists.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- The second unit triangle for the shadow isomorphism `θ` of Proposition 6.11, lower side (DAG node
`lem_shadow_either_side_unit_left`; axiom (ii) of Definition 2.12, right triangle, lines 328-331; the
unit condition the paper does not draw, line 1110): `θ_{U_A,M} ; Sh_A(r°_M) = Sh_A(l°_M)` as 2-cells
`Sh_A(U_A ⊙ M) ⇒ Sh_A(M)`, in the shape of the field `ShadowStructure.θ_rightUnitor`.

**Proof** (the node's seven steps; the mirror image in the `⊙`-direction of Figure 6.15, with
`U := 𝟙 A` before `M`; nodes `Z2' = Sh(U M)`, `Z3' = Sh(U T M)`, `Y3' = Sh(M T U)`, `X5' = Sh(M U)` in
the left column, `A1' = Sh(M)`, `A2' = Sh(T M)`, `A3' = Sh(M T)`, `A4' = Sh(M)` in the right one).

1. *Unfolding.* Put `φ := l°_M⁻¹ ; (△ ▷ M) : M ⇒ U ⊙ M ⇒ T ⊙ M` and
   `ψ := (△⁻¹ ▷ U) ; l°_U : T ⊙ U ⇒ U ⊙ U ⇒ U`. By definition (`thetaLower_hom` at `(M, N) := (U, M)`),
   `θ_{U,M} = Sh(U ◁ φ) ; γ_{U,M} ; Sh(M ◁ ψ)`, with `γ_{U,M} = gammaLower d d (𝟙 A) M` the
   rearrangement; the left side of the claim is `L := Sh(U ◁ φ) ; γ_{U,M} ; Sh(M ◁ ψ) ; Sh(r°_M)`.
2. *Region `Z2'-Z3'-A2'-A1'`:* `Sh(U ◁ φ) = Sh(l°_M) ; Sh(φ) ; Sh(l°⁻¹_{T ⊙ M})`, by the naturality of the
   left unitor at `φ`, `(U ◁ φ) ; l°_{T ⊙ M} = l°_M ; φ` (`Bicategory.leftUnitor_naturality`), composed with
   `l°⁻¹_{T ⊙ M}` and mapped by the functor `Sh` (`Functor.map_comp`).
3. *Region `Y3'-X5'-A4'-A3'`:* `Sh(M ◁ ψ) ; Sh(r°_M) = Sh(M ◁ r°_T) ; Sh((M ◁ △⁻¹) ; r°_M)`: `l°_U = r°_U`
   for the unit 1-cell (`Bicategory.unitors_equal`), so `ψ = (△⁻¹ ▷ U) ; r°_U = r°_T ; △⁻¹` by the naturality
   of the right unitor at `△⁻¹` (`Bicategory.rightUnitor_naturality`); whiskering is functorial
   (`Bicategory.whiskerLeft_comp`); then `Sh` and reassociation.
4. *Region `Z3'-Y3'-A3'-A2'` (definitional):* `Sh(l°⁻¹_{T ⊙ M}) ; γ_{U,M} ; Sh(M ◁ r°_T) = γ''_M`, the
   2-cell `γ''_M : Sh(T ⊙ M) ⇒ Sh(M ⊙ T)` of `lem_shadow_rearrangement_unit_contraction_left`, by its
   definition.
5. *Region `A2'-A3'-A4'` (the contraction region):* `γ''_M ; Sh((M ◁ △⁻¹) ; r°_M) = Sh((△⁻¹ ▷ M) ; l°_M)`
   as 2-cells `Sh(T ⊙ M) ⇒ Sh(M)`, by `lem_shadow_rearrangement_unit_contraction_left` (in the mirror
   figure this region carries the pseudonaturality 2-cells of the braiding moving the double loop past the
   strands, which transport the equality and cancel: `braidNat_natural`,
   `Cattrace.Bicategory.Monoidal.BraidingNaturality`).
6. *Assembly.* `L = Sh(l°_M) ; Sh(φ) ; Sh(l°⁻¹_{T ⊙ M}) ; γ_{U,M} ; Sh(M ◁ r°_T) ; Sh((M ◁ △⁻¹) ; r°_M)`
   (steps 2, 3) `= Sh(l°_M) ; Sh(φ) ; γ''_M ; Sh((M ◁ △⁻¹) ; r°_M)` (step 4)
   `= Sh(l°_M) ; Sh(φ) ; Sh((△⁻¹ ▷ M) ; l°_M)` (step 5)
   `= Sh(l°_M) ; Sh(l°_M⁻¹ ; (△ ▷ M) ; (△⁻¹ ▷ M) ; l°_M) = Sh(l°_M) ; Sh(id_M) = Sh(l°_M)`, by the
   functoriality of `Sh` (`Functor.map_comp`, `Functor.map_id`), `(△ ▷ M) ; (△⁻¹ ▷ M) = id`
   (`Bicategory.comp_whiskerRight`, `id_whiskerRight`) and `l°_M⁻¹ ; l°_M = id`.
7. *Both sides.* Steps 1-6 use only the definitions of `θ`, `γ`, `γ''`, the naturality of the unitors,
   `unitors_equal` and the functoriality of `Sh`, none of which depends on the side; read through the
   node's mirror dictionary they prove the upper case as well, once the upper `θ` is stated. ∎

The other half of axiom (U), `θ_{M,U_A} ; Sh_A(l°_M) = Sh_A(r°_M)` (the field `θ_leftUnitor`), is the
node `lem_shadow_either_side_unit`, whose contraction region is `lem_shadow_triangle_rotation`'s route. -/
@[reassoc]
theorem thetaLower_rightUnitor :
    (thetaLower d d (𝟙 A) M).hom ≫ (shadowFunctor d).map (ρ_ M).hom =
      (shadowFunctor d).map (λ_ M).hom := by
  -- step 2: `U ◁ φ = l°_M ; φ ; l°⁻¹_{T ⊙ M}` (naturality of the left unitor at `φ`)
  have h2 : 𝟙 A ◁ ((λ_ M).inv ≫ d.triangle.hom ▷ M) =
      (λ_ M).hom ≫ ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫ (λ_ (d.T ≫ M)).inv := by
    rw [← cancel_mono (λ_ (d.T ≫ M)).hom, leftUnitor_naturality, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  -- step 3: `ψ = r°_T ; △⁻¹` (`l°_U = r°_U`, naturality of the right unitor at `△⁻¹`)
  have h3 : d.triangle.inv ▷ 𝟙 A ≫ (λ_ (𝟙 A)).hom = (ρ_ d.T).hom ≫ d.triangle.inv := by
    rw [unitors_equal, rightUnitor_naturality]
  -- step 4: `γ''_M = Sh(l°⁻¹_{T ⊙ M}) ; γ_{U,M} ; Sh(M ◁ r°_T)`, by definition
  have hγ : (gammaDoublePrime d M).hom =
      (shadowFunctor d).map (λ_ (d.T ≫ M)).inv ≫ (gammaLower d d (𝟙 A) M).hom ≫
        (shadowFunctor d).map (M ◁ (ρ_ d.T).hom) :=
    rfl
  -- step 1 (unfold `θ`), then steps 2, 3
  rw [thetaLower_hom, h2, h3, whiskerLeft_comp]
  simp only [Functor.map_comp, Category.assoc]
  -- step 4, then step 5 (the contraction identity of `lem_shadow_rearrangement_unit_contraction_left`)
  rw [← reassoc_of% hγ, ← Functor.map_comp (shadowFunctor d) (M ◁ d.triangle.inv) (ρ_ M).hom,
    unitContractionLeft d M]
  -- step 6: `Sh(l°_M) ; Sh(l°_M⁻¹ ; (△ ▷ M) ; (△⁻¹ ▷ M) ; l°_M) = Sh(l°_M)`
  simp only [← Functor.map_comp, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]

end ShadowDatum

end Cattrace
