import Cattrace.Bicategory.Shadow
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Shadow pre-structures, and the unit triangle that the hexagon implies

DAG node `lem_shadow_unit_left_of_hexagon`. Source: Campbell–Ponto, *Iterated traces in 2-categories
and Lefschetz theorems* (`literature/iterated_traces-src/iterated_traces.tex`), Definition 2.12
(`defn_shadow`, lines 310-331), whose axioms are (i) the hexagon and (ii) the two unit triangles; the
statement is the agents' (2026-11-12). Its pattern is Joyal–Street, *Braided tensor categories* (1986),
Proposition 1 (`literature/joyal-street-braided-monoidal-categories-1986/JS1.txt` line 521: the unit
identities of a braiding follow from the hexagons and naturality), as Mathlib proves
`CategoryTheory.BraidedCategory.braiding_rightUnitor` from the hexagon and naturality — there one
cancels tensoring with the unit, here the isomorphism `Sh(r° ▷ P) ; θ_{M,P}`.

## Main definitions and results

* `Cattrace.ShadowPreStructure sh`: a *shadow pre-structure* on a family of functors
  `sh R = ⟨−⟩ : B(R, R) → T`: the data `θ_{M,N} : ⟨M ⊙ N⟩ ≅ ⟨N ⊙ M⟩` with its naturality in both
  variables and the hexagon (i) of Definition 2.12 — the fields `θ`, `θ_naturality_left`,
  `θ_naturality_right`, `θ_hexagon` of `Cattrace.ShadowStructure` with the same types, without the two
  unit fields.
* `Cattrace.ShadowStructure.toPre`: the pre-structure underlying a shadow structure.
* `Cattrace.ShadowPreStructure.θ_rightUnitor_of_hexagon`: in every shadow pre-structure the second unit
  triangle of Definition 2.12 (ii) holds, `θ_{U_C,X} ; ⟨r°_X⟩ = ⟨l°_X⟩` for every `X : C → C` — the field
  `θ_rightUnitor` of `Cattrace.ShadowStructure`. So this axiom of Definition 2.12 is redundant.
  `θ_id_comp_eq` is the intermediate form `θ_{U_S, P ⊙ M} = ⟨l°_{P ⊙ M} ; r°_{P ⊙ M}⁻¹⟩`, and
  `θ_id_eq` the final one `θ_{U_C,X} = ⟨l°_X ; r°_X⁻¹⟩`.

The other unit triangle, `θ_{X,U_C} ; ⟨l°_X⟩ = ⟨r°_X⟩` (the field `θ_leftUnitor`, Figure 6.15 of the
paper), does *not* follow from the hexagon and naturality: it is equivalent to `θ` being involutive,
`θ_{M,N} ; θ_{N,M} = id`, and fails in the one-object bicategory of the group `ℤ/2` with the swap as
`θ_{s,e}` (DAG node `lem_shadow_unit_right_iff_involutive`, `Cattrace.Bicategory.ShadowUnitIffInvolutive`).
The hexagon is not symmetric in its arguments (its first argument is the one carried around), so the
two halves of (ii) are not interchangeable.

## Naming

The DAG names the unit axioms by the position of the unit: its "unit left" (`U_C` before `X`,
`lem_shadow_either_side_unit_left_lower_weak`, `_upper_weak`) is Lean's field `θ_rightUnitor` (the
unitor applied is `r°`); its "unit" (Figure 6.15, `X` before `U_C`) is Lean's `θ_leftUnitor`.

## Conventions

As in `Cattrace.Bicategory.Shadow`: composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`,
`α ≫ β` its `α ; β`), the unit 1-cell `U_R` is `𝟙 R`, the associator `a°` is `α_`, the unitors `l°`, `r°`
are `λ_`, `ρ_`, whiskering `f ⊙ N`, `M ⊙ g` is `f ▷ N`, `M ◁ g`; `⟨α⟩` is `(sh R).map α`. Nothing of a
monoidal structure on `B` enters: the lemma holds for every pre-structure on every bicategory.

Instances (where the lemma is used): the lower and upper shadow isomorphisms of Proposition 6.11 over
the weak class, `lem_shadow_either_side_unit_left_lower_weak` / `_upper_weak`, whose pre-structures are
`thetaLower` / the upper `θ` with their naturality (`lem_shadow_either_side_natural_lower`, `_upper_weak`)
and hexagon (`lem_shadow_either_side_assoc_lower_weak`, `_upper_weak`) as the four fields; in the
quasistrict library `(Cattrace.ShadowDatum.shadowStructure δ).toPre` is such a pre-structure.
-/

universe w v u v' u'

open CategoryTheory Bicategory

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T]

/-- A shadow *pre*-structure on a family of functors `sh R = ⟨−⟩ : B(R, R) → T`, one for every 0-cell
`R` of the bicategory `B`, valued in the category `T`: the data and the first three axioms of
Definition 2.12 of Campbell–Ponto (`iterated_traces.tex` lines 310-323) — the isomorphisms
`θ_{M,N} : ⟨M ⊙ N⟩ → ⟨N ⊙ M⟩`, natural in `M` and `N`, satisfying the hexagon (axiom (i)) — without
the two unit triangles (axiom (ii), lines 324-331). The four fields are those of
`Cattrace.ShadowStructure` with the same types (`Cattrace.Bicategory.Shadow`). The second unit triangle
holds in every pre-structure (`ShadowPreStructure.θ_rightUnitor_of_hexagon`); the first holds iff `θ` is
involutive (`Cattrace.Bicategory.ShadowUnitIffInvolutive`). -/
structure ShadowPreStructure (sh : ∀ R : B, (R ⟶ R) ⥤ T) where
  /-- The shadow isomorphism `θ = θ_{M,N} : ⟨M ⊙ N⟩ → ⟨N ⊙ M⟩` for `M ∈ B(R, S)` and `N ∈ B(S, R)`
  (Definition 2.12, lines 313-315). -/
  θ : ∀ {R S : B} (M : R ⟶ S) (N : S ⟶ R), (sh R).obj (M ≫ N) ≅ (sh S).obj (N ≫ M)
  /-- Naturality of `θ` in `M`: for a 2-cell `f : M → M'` in `B(R, S)` and `N ∈ B(S, R)`,
  `⟨f ⊙ N⟩ ; θ_{M',N} = θ_{M,N} ; ⟨N ⊙ f⟩` (Definition 2.12, lines 313-315, "natural"). -/
  θ_naturality_left : ∀ {R S : B} {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R),
    (sh R).map (f ▷ N) ≫ (θ M' N).hom = (θ M N).hom ≫ (sh S).map (N ◁ f) := by cat_disch
  /-- Naturality of `θ` in `N`: for `M ∈ B(R, S)` and a 2-cell `g : N → N'` in `B(S, R)`,
  `⟨M ⊙ g⟩ ; θ_{M,N'} = θ_{M,N} ; ⟨g ⊙ M⟩` (Definition 2.12, lines 313-315, "natural"). -/
  θ_naturality_right : ∀ {R S : B} (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N'),
    (sh R).map (M ◁ g) ≫ (θ M N').hom = (θ M N).hom ≫ (sh S).map (g ▷ M) := by cat_disch
  /-- Axiom (i), the hexagon of Definition 2.12 (lines 316-323): for `M ∈ B(R, S)`, `N ∈ B(S, T')`,
  `P ∈ B(T', R)`, `θ_{M ⊙ N, P} ; ⟨a⁻¹⟩ = ⟨a⟩ ; θ_{M, N ⊙ P} ; ⟨a⟩ ; θ_{N, P ⊙ M}`, the associators
  placed as the typing requires. -/
  θ_hexagon : ∀ {R S T' : B} (M : R ⟶ S) (N : S ⟶ T') (P : T' ⟶ R),
    (θ (M ≫ N) P).hom ≫ (sh T').map (α_ P M N).inv =
      (sh R).map (α_ M N P).hom ≫ (θ M (N ≫ P)).hom ≫ (sh S).map (α_ N P M).hom ≫
        (θ N (P ≫ M)).hom := by cat_disch

attribute [reassoc (attr := simp)] ShadowPreStructure.θ_naturality_left
  ShadowPreStructure.θ_naturality_right
attribute [reassoc] ShadowPreStructure.θ_hexagon

variable {sh : ∀ R : B, (R ⟶ R) ⥤ T}

/-- The shadow pre-structure underlying a shadow structure (`Cattrace.ShadowStructure`): the same
`θ`, naturality and hexagon, the two unit triangles forgotten. -/
def ShadowStructure.toPre (S : ShadowStructure sh) : ShadowPreStructure sh where
  θ M N := S.θ M N
  θ_naturality_left f N := S.θ_naturality_left f N
  θ_naturality_right M _ _ g := S.θ_naturality_right M g
  θ_hexagon M N P := S.θ_hexagon M N P

@[simp] theorem ShadowStructure.toPre_θ (S : ShadowStructure sh) {R S' : B} (M : R ⟶ S')
    (N : S' ⟶ R) : S.toPre.θ M N = S.θ M N :=
  rfl

namespace ShadowPreStructure

variable (S : ShadowPreStructure sh)

/-- Steps 1-3 of the node `lem_shadow_unit_left_of_hexagon`: for `M ∈ B(R, S)`, `P ∈ B(S, R)`,
`θ_{U_S, P ⊙ M} = ⟨l°_{P ⊙ M} ; r°_{P ⊙ M}⁻¹⟩` — `θ` with the unit in front of a composite is the
structural isomorphism.

**Proof.** The hexagon at `(M, U_S, P)`: `θ_{M ⊙ U, P} ; ⟨a⁻¹_{P,M,U}⟩ = ⟨a_{M,U,P}⟩ ; θ_{M, U ⊙ P} ;
⟨a_{U,P,M}⟩ ; θ_{U, P ⊙ M}`. Naturality in the first variable at `r°_M : M ⊙ U ⇒ M` gives
`θ_{M ⊙ U, P} = ⟨r°_M ▷ P⟩ ; θ_{M,P} ; ⟨P ◁ r°_M⟩⁻¹`, and in the second at `l°_P : U ⊙ P ⇒ P` gives
`θ_{M, U ⊙ P} = ⟨M ◁ l°_P⟩ ; θ_{M,P} ; ⟨l°_P ▷ M⟩⁻¹`. By the triangle axiom of `B`,
`a_{M,U,P} ; (M ◁ l°_P) = r°_M ▷ P` (`Bicategory.triangle`), so both sides of the hexagon begin with the
isomorphism `⟨r°_M ▷ P⟩ ; θ_{M,P}`; cancelling it leaves `⟨P ◁ r°_M⟩⁻¹ ; ⟨a⁻¹_{P,M,U}⟩ =
⟨l°_P ▷ M⟩⁻¹ ; ⟨a_{U,P,M}⟩ ; θ_{U, P ⊙ M}`, i.e. `θ_{U, P ⊙ M} = ⟨a⁻¹_{U,P,M} ; (l°_P ▷ M) ;
(P ◁ r°_M)⁻¹ ; a⁻¹_{P,M,U}⟩`, and the structural 2-cell in brackets is `l°_{P ⊙ M} ; r°_{P ⊙ M}⁻¹` by the
coherence of `B` (`leftUnitor_comp`, `rightUnitor_comp_inv`; the `bicategory` tactic). ∎ -/
theorem θ_id_comp_eq {R S' : B} (M : R ⟶ S') (P : S' ⟶ R) :
    (S.θ (𝟙 S') (P ≫ M)).hom = (sh S').map ((λ_ (P ≫ M)).hom ≫ (ρ_ (P ≫ M)).inv) := by
  -- step 2: both `θ`'s with a unit, through `θ_{M,P}`
  have hL : (S.θ (M ≫ 𝟙 S') P).hom =
      (sh R).map ((ρ_ M).hom ▷ P) ≫ (S.θ M P).hom ≫ (sh S').map (P ◁ (ρ_ M).inv) := by
    rw [S.θ_naturality_left_assoc, ← Functor.map_comp, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id, Functor.map_id, Category.comp_id]
  have hR : (S.θ M (𝟙 S' ≫ P)).hom =
      (sh R).map (M ◁ (λ_ P).hom) ≫ (S.θ M P).hom ≫ (sh S').map ((λ_ P).inv ▷ M) := by
    rw [S.θ_naturality_right_assoc, ← Functor.map_comp, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Functor.map_id, Category.comp_id]
  -- step 1: the hexagon at `(M, U_S, P)`, with step 2 substituted and the triangle applied
  have h := S.θ_hexagon M (𝟙 S') P
  rw [hL, hR] at h
  simp only [Category.assoc] at h
  rw [← Functor.map_comp_assoc (sh R) (α_ M (𝟙 S') P).hom (M ◁ (λ_ P).hom), triangle] at h
  -- step 3: cancel the isomorphism `⟨r°_M ▷ P⟩ ; θ_{M,P}`, then coherence
  rw [cancel_epi, cancel_epi] at h
  rw [← cancel_epi ((sh S').map (α_ (𝟙 S') P M).hom),
    ← cancel_epi ((sh S').map ((λ_ P).inv ▷ M)), ← h]
  simp only [← Functor.map_comp]
  congr 1
  bicategory

/-- The second unit triangle of Definition 2.12 (ii) in the form `θ_{U_C,X} = ⟨l°_X ; r°_X⁻¹⟩`, for
every `X ∈ B(C, C)` (step 4 of the node `lem_shadow_unit_left_of_hexagon`).

**Proof.** `θ_id_comp_eq` at `(M, P) := (U_C, X)`: `θ_{U, X ⊙ U} = ⟨l°_{X ⊙ U} ; r°_{X ⊙ U}⁻¹⟩`.
Naturality in the second variable at `r°_X : X ⊙ U ⇒ X`: `⟨U ◁ r°_X⟩ ; θ_{U,X} = θ_{U, X ⊙ U} ;
⟨r°_X ▷ U⟩`. Hence `θ_{U,X} = ⟨(U ◁ r°_X)⁻¹ ; l°_{X ⊙ U} ; r°_{X ⊙ U}⁻¹ ; (r°_X ▷ U)⟩`, and the bracket
is the structural 2-cell `l°_X ; r°_X⁻¹` by coherence (`leftUnitor_naturality` at `r°_X` and
`rightUnitor_naturality` at `r°_X`, i.e. `r°_X ▷ U = r°_{X ⊙ U}`). ∎ -/
theorem θ_id_eq {C : B} (X : C ⟶ C) :
    (S.θ (𝟙 C) X).hom = (sh C).map ((λ_ X).hom ≫ (ρ_ X).inv) := by
  rw [← cancel_epi ((sh C).map (𝟙 C ◁ (ρ_ X).hom)), S.θ_naturality_right, S.θ_id_comp_eq]
  simp only [← Functor.map_comp]
  congr 1
  bicategory

/-- **The second unit triangle follows from the hexagon** (DAG node `lem_shadow_unit_left_of_hexagon`;
Definition 2.12 (ii), the right triangle, `iterated_traces.tex` lines 324-331; the agents' statement,
2026-11-12): in every shadow pre-structure, for every 0-cell `C` and `X ∈ B(C, C)`,
`θ_{U_C,X} ; ⟨r°_X⟩ = ⟨l°_X⟩` as morphisms `⟨U_C ⊙ X⟩ → ⟨X⟩` of `T` — exactly the field
`Cattrace.ShadowStructure.θ_rightUnitor`. (The DAG calls this the "unit left" axiom: the unit is on
the left.)

**Proof** (the node's steps 1-4). 1. The hexagon at `(M, U_S, P)` for `M ∈ B(R, S)`, `P ∈ B(S, R)`:
`θ_{M ⊙ U, P} ; ⟨a⁻¹_{P,M,U}⟩ = ⟨a_{M,U,P}⟩ ; θ_{M, U ⊙ P} ; ⟨a_{U,P,M}⟩ ; θ_{U, P ⊙ M}`.
2. Naturality rewrites both `θ`'s with a unit through `θ_{M,P}`: at `r°_M`,
`θ_{M ⊙ U, P} = ⟨r°_M ▷ P⟩ ; θ_{M,P} ; ⟨P ◁ r°_M⟩⁻¹`; at `l°_P`,
`θ_{M, U ⊙ P} = ⟨M ◁ l°_P⟩ ; θ_{M,P} ; ⟨l°_P ▷ M⟩⁻¹`.
3. The triangle axiom `a_{M,U,P} ; (M ◁ l°_P) = r°_M ▷ P` makes both sides begin with the isomorphism
`⟨r°_M ▷ P⟩ ; θ_{M,P}`; cancelling it and using the coherence of `B` for the residual structural
2-cell, `θ_{U_S, P ⊙ M} = ⟨l°_{P ⊙ M} ; r°_{P ⊙ M}⁻¹⟩` (`θ_id_comp_eq`).
4. For an arbitrary `X ∈ B(C, C)` take `(M, P) := (U_C, X)` in step 3 and use naturality in the second
variable at `r°_X : X ⊙ U ⇒ X`: `θ_{U,X} = ⟨(U ◁ r°_X)⁻¹ ; l°_{X ⊙ U} ; r°_{X ⊙ U}⁻¹ ; (r°_X ▷ U)⟩ =
⟨l°_X ; r°_X⁻¹⟩` by coherence (`θ_id_eq`). Composing with `⟨r°_X⟩` gives the claim. ∎

Only the hexagon at triples with the unit in the middle slot and the naturality are used; `θ` need not
be involutive. The other triangle, `θ_{X,U} ; ⟨l°_X⟩ = ⟨r°_X⟩`, does not follow
(`Cattrace.Bicategory.ShadowUnitIffInvolutive`). -/
theorem θ_rightUnitor_of_hexagon {C : B} (M : C ⟶ C) :
    (S.θ (𝟙 C) M).hom ≫ (sh C).map (ρ_ M).hom = (sh C).map (λ_ M).hom := by
  rw [S.θ_id_eq, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ShadowPreStructure

end Cattrace
