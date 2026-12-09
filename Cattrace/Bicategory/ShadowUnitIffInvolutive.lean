import Cattrace.Bicategory.ShadowUnitOfHexagon

/-!
# The first unit triangle of a shadow is equivalent to the involutivity of `θ`

DAG node `lem_shadow_unit_right_iff_involutive`. Source: Campbell–Ponto, *Iterated traces in
2-categories and Lefschetz theorems* (`literature/iterated_traces-src/iterated_traces.tex`),
Definition 2.12 (`defn_shadow`, lines 310-331), whose axioms are (i) the hexagon and (ii) the two unit
triangles; the statement is the agents' (2026-11-12). Pattern: Joyal–Street, *Braided tensor
categories* (1986), Proposition 1 (`literature/joyal-street-braided-monoidal-categories-1986/JS1.txt`
line 521), as Mathlib proves `CategoryTheory.BraidedCategory.braiding_leftUnitor` from the hexagon and
naturality — here the hexagon at `(M, N, U_R)`, with the cancellation of the isomorphism `⟨r°_{M ⊙ N}⟩`.

Let `S` be a shadow pre-structure on `sh` (`Cattrace.ShadowPreStructure`: `θ` with its naturality and
the hexagon, no unit axiom). Call `θ` *involutive at* `(M, N)` if `θ_{M,N} ; θ_{N,M} = id`, and say the
*first unit triangle holds at* `X : C → C` if `θ_{X,U_C} ; ⟨l°_X⟩ = ⟨r°_X⟩` (Definition 2.12 (ii), the
triangle Figure 6.15 of the paper draws; the field `θ_leftUnitor` of `Cattrace.ShadowStructure`).

## Main results

* `θ_comp_id_leftUnitor`: `θ_{M ⊙ N, U_R} ; ⟨l°_{M ⊙ N}⟩ = ⟨r°_{M ⊙ N}⟩ ; θ_{M,N} ; θ_{N,M}`, the
  hexagon at `(M, N, U_R)` after naturality, the triangle and coherence.
* (a) `involutive_iff_θ_leftUnitor_comp`: `θ` is involutive at `(M, N)` iff the first unit triangle
  holds at `M ⊙ N`.
* (b) `θ_leftUnitor_iff_involutive_unit`: the first unit triangle holds at `X` iff `θ` is involutive at
  `(X, U_C)`.
* (c) `θ_leftUnitor_iff_involutive`: the first unit triangle holds at every `X` iff `θ` is involutive
  at every `(M, N)`.
* `toShadowStructure`: a pre-structure with `θ` involutive at every pair is a shadow structure
  (Definition 2.12): the first unit triangle by (c), the second by
  `ShadowPreStructure.θ_rightUnitor_of_hexagon` (`Cattrace.Bicategory.ShadowUnitOfHexagon`,
  `lem_shadow_unit_left_of_hexagon`). Corollary: a pre-structure is a shadow iff `θ` is involutive.

(d) Neither holds in general (the node's remark, not formalized here): in the one-object bicategory of
the discrete group `ℤ/2 = {e, s}` (strict, identity 2-cells only, unit `e`) with `T = Set`,
`⟨e⟩ = {0}`, `⟨s⟩ = {0, 1}`, `θ_{s,e} = θ_{s,s} =` the swap of `{0, 1}`, `θ_{e,e} = θ_{e,s} = id`, the
hexagon `θ_{gh,k} = θ_{g,hk} ; θ_{h,kg}` holds for all eight triples (`(s,s,e)` and `(s,s,s)` read
`id = swap ; swap`, the others are tautologies; `θ_{s,s}` must be the swap, as `(s,s,e)` forces
`θ_{s,s} = θ_{s,e}⁻¹`), naturality is empty, the second unit triangle holds (`θ_{e,g} = id`), and
`θ_{s,e} ; l = r` fails, `θ` being non-involutive at `(s, e)` in accordance with (b). So the first unit
triangle is a genuine axiom relative to the hexagon and naturality; in the application to
Proposition 6.11 it is where the symmetry of the monoidal bicategory enters
(`lem_necklace_swap_involutive_lower_weak`).

## Naming

The DAG's "unit" axiom (Figure 6.15, `X` before `U_C`; `lem_shadow_either_side_unit_lower_weak`,
`_upper_weak`) is Lean's field `θ_leftUnitor` (the unitor applied is `l°`); the DAG's "unit left"
(`U_C` before `X`) is Lean's `θ_rightUnitor`, proved for every pre-structure in
`Cattrace.Bicategory.ShadowUnitOfHexagon`.

## Conventions

As in `Cattrace.Bicategory.Shadow`: composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`,
`α ≫ β` its `α ; β`), `𝟙 R` is the unit 1-cell `U_R`, `α_`, `λ_`, `ρ_` are `a°`, `l°`, `r°`, `f ▷ N` and
`M ◁ g` the whiskerings, `⟨α⟩` is `(sh R).map α`.

Instances: `lem_shadow_either_side_unit_lower_weak` (⇐ of (c) at the lower pre-structure of
Proposition 6.11, with the involutivity `lem_shadow_isomorphism_involutive_lower_weak`) and its upper
twin.
-/

universe w v u v' u'

open CategoryTheory Bicategory

namespace Cattrace.ShadowPreStructure

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T]
variable {sh : ∀ R : B, (R ⟶ R) ⥤ T} (S : ShadowPreStructure sh)

/-- The hexagon at `(M, N, U_R)` reduced (step (a) of the node `lem_shadow_unit_right_iff_involutive`):
for `M ∈ B(R, S)`, `N ∈ B(S, R)`,
`θ_{M ⊙ N, U_R} ; ⟨l°_{M ⊙ N}⟩ = ⟨r°_{M ⊙ N}⟩ ; θ_{M,N} ; θ_{N,M}`
as morphisms `⟨(M ⊙ N) ⊙ U_R⟩ → ⟨M ⊙ N⟩`.

**Proof.** The hexagon at `(M, N, U_R)`: `θ_{M ⊙ N, U} ; ⟨a⁻¹_{U,M,N}⟩ = ⟨a_{M,N,U}⟩ ; θ_{M, N ⊙ U} ;
⟨a_{N,U,M}⟩ ; θ_{N, U ⊙ M}`. Naturality in the second variable at `r°_N : N ⊙ U ⇒ N` and at
`l°_M : U ⊙ M ⇒ M`: `θ_{M, N ⊙ U} = ⟨M ◁ r°_N⟩ ; θ_{M,N} ; ⟨r°_N ▷ M⟩⁻¹` and
`θ_{N, U ⊙ M} = ⟨N ◁ l°_M⟩ ; θ_{N,M} ; ⟨l°_M ▷ N⟩⁻¹`. The middle factor
`⟨r°_N ▷ M⟩⁻¹ ; ⟨a_{N,U,M}⟩ ; ⟨N ◁ l°_M⟩` is the identity by the triangle axiom
`a_{N,U,M} ; (N ◁ l°_M) = r°_N ▷ M` (`Bicategory.triangle`); `a_{M,N,U} ; (M ◁ r°_N) = r°_{M ⊙ N}`
(`rightUnitor_comp`) and `a⁻¹_{U,M,N} = l°_{M ⊙ N} ; (l°_M⁻¹ ▷ N)` (`leftUnitor_comp`) by coherence.
Hence `θ_{M ⊙ N, U} ; ⟨l°_{M ⊙ N}⟩ ; ⟨l°_M⁻¹ ▷ N⟩ = ⟨r°_{M ⊙ N}⟩ ; θ_{M,N} ; θ_{N,M} ; ⟨l°_M⁻¹ ▷ N⟩`,
and `⟨l°_M⁻¹ ▷ N⟩` is an isomorphism, so it cancels on the right. ∎ -/
theorem θ_comp_id_leftUnitor {R S' : B} (M : R ⟶ S') (N : S' ⟶ R) :
    (S.θ (M ≫ N) (𝟙 R)).hom ≫ (sh R).map (λ_ (M ≫ N)).hom =
      (sh R).map (ρ_ (M ≫ N)).hom ≫ (S.θ M N).hom ≫ (S.θ N M).hom := by
  -- naturality in the second variable at `r°_N` and at `l°_M`
  have h1 : (S.θ M (N ≫ 𝟙 R)).hom =
      (sh R).map (M ◁ (ρ_ N).hom) ≫ (S.θ M N).hom ≫ (sh S').map ((ρ_ N).inv ▷ M) := by
    rw [S.θ_naturality_right_assoc, ← Functor.map_comp, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Functor.map_id, Category.comp_id]
  have h2 : (S.θ N (𝟙 R ≫ M)).hom =
      (sh S').map (N ◁ (λ_ M).hom) ≫ (S.θ N M).hom ≫ (sh R).map ((λ_ M).inv ▷ N) := by
    rw [S.θ_naturality_right_assoc, ← Functor.map_comp, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Functor.map_id, Category.comp_id]
  -- the hexagon at `(M, N, U_R)`, with the two substitutions
  have h := S.θ_hexagon M N (𝟙 R)
  rw [h1, h2] at h
  simp only [Category.assoc] at h
  -- the middle factor is the identity (triangle), and `a ; (M ◁ r°) = r°` (coherence)
  rw [← Functor.map_comp_assoc (sh S') (α_ N (𝟙 R) M).hom (N ◁ (λ_ M).hom), triangle,
    ← Functor.map_comp_assoc (sh S') ((ρ_ N).inv ▷ M) ((ρ_ N).hom ▷ M), inv_hom_whiskerRight,
    Functor.map_id, Category.id_comp,
    ← Functor.map_comp_assoc (sh R) (α_ M N (𝟙 R)).hom (M ◁ (ρ_ N).hom), ← rightUnitor_comp] at h
  -- cancel `⟨l°_M⁻¹ ▷ N⟩` on the right, after `a⁻¹ = l°_{M ⊙ N} ; (l°_M⁻¹ ▷ N)`
  rw [← cancel_mono ((sh R).map ((λ_ M).inv ▷ N))]
  simp only [Category.assoc]
  rw [← Functor.map_comp (sh R) (λ_ (M ≫ N)).hom, leftUnitor_comp, Category.assoc,
    hom_inv_whiskerRight, Category.comp_id]
  exact h

/-- (a) of the node `lem_shadow_unit_right_iff_involutive`: for `M ∈ B(R, S)`, `N ∈ B(S, R)`, `θ` is
involutive at `(M, N)` — `θ_{M,N} ; θ_{N,M} = id` — iff the first unit triangle of Definition 2.12 (ii)
holds at `M ⊙ N`: `θ_{M ⊙ N, U_R} ; ⟨l°_{M ⊙ N}⟩ = ⟨r°_{M ⊙ N}⟩`.

**Proof.** By `θ_comp_id_leftUnitor` the left side of the triangle is
`⟨r°_{M ⊙ N}⟩ ; θ_{M,N} ; θ_{N,M}`, and `⟨r°_{M ⊙ N}⟩` is an isomorphism, so it equals `⟨r°_{M ⊙ N}⟩`
iff `θ_{M,N} ; θ_{N,M} = id`. ∎ -/
theorem involutive_iff_θ_leftUnitor_comp {R S' : B} (M : R ⟶ S') (N : S' ⟶ R) :
    ((S.θ M N).hom ≫ (S.θ N M).hom = 𝟙 _) ↔
      ((S.θ (M ≫ N) (𝟙 R)).hom ≫ (sh R).map (λ_ (M ≫ N)).hom = (sh R).map (ρ_ (M ≫ N)).hom) := by
  rw [S.θ_comp_id_leftUnitor M N]
  constructor
  · intro h
    rw [h, Category.comp_id]
  · intro h
    exact (cancel_epi ((sh R).map (ρ_ (M ≫ N)).hom)).mp (h.trans (Category.comp_id _).symm)

/-- (b) of the node `lem_shadow_unit_right_iff_involutive`: for `X ∈ B(C, C)`, the first unit
triangle holds at `X` — `θ_{X,U_C} ; ⟨l°_X⟩ = ⟨r°_X⟩` (the field `θ_leftUnitor` at `X`) — iff `θ` is
involutive at `(X, U_C)`: `θ_{X,U_C} ; θ_{U_C,X} = id`.

**Proof.** By `lem_shadow_unit_left_of_hexagon` (`θ_rightUnitor_of_hexagon`),
`⟨l°_X⟩ = θ_{U_C,X} ; ⟨r°_X⟩`, so the triangle reads `θ_{X,U} ; θ_{U,X} ; ⟨r°_X⟩ = ⟨r°_X⟩`, which
holds iff `θ_{X,U} ; θ_{U,X} = id` since `⟨r°_X⟩` is an isomorphism. ∎ -/
theorem θ_leftUnitor_iff_involutive_unit {C : B} (X : C ⟶ C) :
    ((S.θ X (𝟙 C)).hom ≫ (sh C).map (λ_ X).hom = (sh C).map (ρ_ X).hom) ↔
      ((S.θ X (𝟙 C)).hom ≫ (S.θ (𝟙 C) X).hom = 𝟙 _) := by
  rw [← S.θ_rightUnitor_of_hexagon X]
  constructor
  · intro h
    rw [← cancel_mono ((sh C).map (ρ_ X).hom), Category.assoc, h, Category.id_comp]
  · intro h
    rw [← Category.assoc, h, Category.id_comp]

/-- (c) of the node `lem_shadow_unit_right_iff_involutive`: the first unit triangle of
Definition 2.12 (ii) holds at every `X ∈ B(C, C)` (the field `θ_leftUnitor`) iff `θ` is involutive at
every pair `(M, N)`.

**Proof.** If the triangle holds at every `X`, then at `X = M ⊙ N` for every composable pair, so `θ`
is involutive at `(M, N)` by (a). If `θ` is involutive at every pair, then at `(X, U_C)` for every `X`,
so the triangle holds at `X` by (b). ∎ -/
theorem θ_leftUnitor_iff_involutive :
    (∀ {C : B} (X : C ⟶ C),
        (S.θ X (𝟙 C)).hom ≫ (sh C).map (λ_ X).hom = (sh C).map (ρ_ X).hom) ↔
      (∀ {R S' : B} (M : R ⟶ S') (N : S' ⟶ R), (S.θ M N).hom ≫ (S.θ N M).hom = 𝟙 _) := by
  constructor
  · intro h R S' M N
    exact (S.involutive_iff_θ_leftUnitor_comp M N).mpr (h (M ≫ N))
  · intro h C X
    exact (S.θ_leftUnitor_iff_involutive_unit X).mpr (h X (𝟙 C))

/-- A shadow pre-structure whose `θ` is involutive at every pair, `θ_{M,N} ; θ_{N,M} = id`, is a shadow
structure (Definition 2.12, `Cattrace.ShadowStructure`): the first unit triangle by (c)
(`θ_leftUnitor_iff_involutive`), the second by `lem_shadow_unit_left_of_hexagon`
(`θ_rightUnitor_of_hexagon`). With `ShadowStructure.toPre` this says a pre-structure is a shadow iff `θ`
is involutive (the node's corollary). -/
def toShadowStructure
    (h : ∀ {R S' : B} (M : R ⟶ S') (N : S' ⟶ R), (S.θ M N).hom ≫ (S.θ N M).hom = 𝟙 _) :
    ShadowStructure sh where
  θ M N := S.θ M N
  θ_naturality_left f N := S.θ_naturality_left f N
  θ_naturality_right M _ _ g := S.θ_naturality_right M g
  θ_hexagon M N P := S.θ_hexagon M N P
  θ_leftUnitor X := (S.θ_leftUnitor_iff_involutive_unit X).mpr (h X (𝟙 _))
  θ_rightUnitor X := S.θ_rightUnitor_of_hexagon X

@[simp] theorem toShadowStructure_θ
    (h : ∀ {R S' : B} (M : R ⟶ S') (N : S' ⟶ R), (S.θ M N).hom ≫ (S.θ N M).hom = 𝟙 _)
    {R S' : B} (M : R ⟶ S') (N : S' ⟶ R) : (S.toShadowStructure h).θ M N = S.θ M N :=
  rfl

/-- The pre-structure underlying `toShadowStructure` is the one started from. -/
theorem toShadowStructure_toPre
    (h : ∀ {R S' : B} (M : R ⟶ S') (N : S' ⟶ R), (S.θ M N).hom ≫ (S.θ N M).hom = 𝟙 _) :
    (S.toShadowStructure h).toPre = S :=
  rfl

end Cattrace.ShadowPreStructure
