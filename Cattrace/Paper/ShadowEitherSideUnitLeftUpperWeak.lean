import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Paper.ShadowEitherSideNaturalUpper
import Cattrace.Paper.ShadowEitherSideAssocUpperWeak

/-!
# The unit axiom of the upper shadow isomorphism, `U_A` on the left — the weak twin (statement)

DAG node `lem_shadow_either_side_unit_left_upper_weak` (G3's; the weak twin, `dag/README.md`'s `_weak` rule, of
`lem_shadow_either_side_unit_left_upper` = `thetaUpper_rightUnitor` of `Cattrace.Paper.ShadowEitherSideUnitLeftUpper`):
the same statement, word for word, over a symmetric monoidal bicategory in the FULLY WEAK sense of Definitions 6.3 and
6.10 (`Cattrace.SymmetricMonoidalBicategoryWeak`, `def_symmetric_monoidal_bicategory_weak`; the human's direction of
2026-11-11, `SETUP.md`), for the upper shadow functor `Sh_A = shadowFunctor d` (`Cattrace.Paper.ShadowEitherSide`, bound
`[BraidedMonoidalBicategoryStructWeak B]` in S14's generalization set) and the upper shadow isomorphism
`θ^{up} = thetaUpper` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`, bound `[SymmetricMonoidalBicategoryWeak B]`
there): for an upper one-sided dualizability datum `d` for `A` and `M ∈ B(A, A)`,

`θ^{up}_{U_A,M} ; Sh_A(r°_M) = Sh_A(l°_M)` as 2-cells `Sh_A(U_A ⊙ M) ⇒ Sh_A(M)`,

the shape of the field `Cattrace.ShadowStructure.θ_rightUnitor` (`Cattrace.Bicategory.Shadow`), taken by the weak
upper shadow structure `shadowStructureUpper_weak` (`Cattrace.Paper.ShadowEitherSideShadowUpperWeak`) in one
application. This module states the theorem; its proof is the named `sorry` below, with the plan in the docstring.
(2026-11-14: PROVED — the plan's steps (1)-(4) are the private `ds_id_comp_eq`, `ds_id_eq` below; imports of the two cited modules added.)
Conventions as in `Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper` and the quasistrict module.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : ShadowDatum .upper A) (M : A ⟶ A)

/-- Private, steps (1)-(3) of the theorem's plan (`ShadowPreStructure.θ_id_comp_eq` replayed at the datum `d`):
`θ^{up}_{U, P ⊙ X} = Sh(l°_{P ⊙ X} ; r°_{P ⊙ X}⁻¹)` from the hexagon at `(X, U, P)`, the two naturality rewrites, the
triangle, `cancel_epi` and coherence. -/
private theorem ds_id_comp_eq (X P : A ⟶ A) :
    (thetaUpper d d (𝟙 A) (P ≫ X)).hom =
      (shadowFunctor d).map ((λ_ (P ≫ X)).hom ≫ (ρ_ (P ≫ X)).inv) := by
  have hL : (thetaUpper d d (X ≫ 𝟙 A) P).hom =
      (shadowFunctor d).map ((ρ_ X).hom ▷ P) ≫ (thetaUpper d d X P).hom ≫
        (shadowFunctor d).map (P ◁ (ρ_ X).inv) := by
    rw [reassoc_of% (thetaUpper_naturality_left d d (ρ_ X).hom P), ← Functor.map_comp, ← whiskerLeft_comp,
      Iso.hom_inv_id, whiskerLeft_id, Functor.map_id, Category.comp_id]
  have hR : (thetaUpper d d X (𝟙 A ≫ P)).hom =
      (shadowFunctor d).map (X ◁ (λ_ P).hom) ≫ (thetaUpper d d X P).hom ≫
        (shadowFunctor d).map ((λ_ P).inv ▷ X) := by
    rw [reassoc_of% (thetaUpper_naturality_right d d X (λ_ P).hom), ← Functor.map_comp, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, Functor.map_id, Category.comp_id]
  have h := thetaUpper_hexagon_weak d d d X (𝟙 A) P
  rw [hL, hR] at h
  simp only [Category.assoc] at h
  rw [← Functor.map_comp_assoc (shadowFunctor d) (α_ X (𝟙 A) P).hom (X ◁ (λ_ P).hom), Bicategory.triangle] at h
  rw [cancel_epi, cancel_epi] at h
  rw [← cancel_epi ((shadowFunctor d).map (α_ (𝟙 A) P X).hom),
    ← cancel_epi ((shadowFunctor d).map ((λ_ P).inv ▷ X)), ← h]
  simp only [← Functor.map_comp]
  congr 1
  bicategory

/-- Private, step (4) (`ShadowPreStructure.θ_id_eq` replayed at `d`): `θ^{up}_{U,X} = Sh(l°_X ; r°_X⁻¹)`, from
`ds_id_comp_eq` at `(U, X)` and the naturality of `θ^{up}` in the second variable at `r°_X`, by coherence. -/
private theorem ds_id_eq (X : A ⟶ A) :
    (thetaUpper d d (𝟙 A) X).hom = (shadowFunctor d).map ((λ_ X).hom ≫ (ρ_ X).inv) := by
  rw [← cancel_epi ((shadowFunctor d).map (𝟙 A ◁ (ρ_ X).hom)), thetaUpper_naturality_right, ds_id_comp_eq]
  simp only [← Functor.map_comp]
  congr 1
  bicategory

/-- **Axiom (U), second triangle of Definition 2.12 (ii), for the upper shadow isomorphism over a weak symmetric
monoidal bicategory** (DAG node `lem_shadow_either_side_unit_left_upper_weak`, the weak twin of `thetaUpper_rightUnitor`,
`Cattrace.Paper.ShadowEitherSideUnitLeftUpper`): `θ^{up}_{U_A,M} ; Sh_A(r°_M) = Sh_A(l°_M)`.

SOURCE: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
`literature/iterated_traces-src/iterated_traces.tex`: proof of Theorem 6.18, lines 1244-1257 ("Proposition 6.11 implies
there is a second shadow", PDF Figure 6.26 (B)), read as the mirror of the proof of Proposition 6.11 (lines 1090-1111,
Figures 6.13-6.15) with the braiding before `M`; Definition 2.12 (ii), lines 324-329, the undrawn unit triangle; over
the weak Definitions 6.3 and 6.10 (lines 940-1000).

PROOF PLAN (the node's steps 1-6 = G4's re-plan of 2026-11-12 mirrored; nothing side-specific, no symmetry input): the
claim follows from the hexagon and the naturality of `θ^{up}` by the coherence of `B` alone (Joyal–Street, Prop. 1
pattern). Write `Sh = shadowFunctor d`, `θ = thetaUpper d d`, `U = 𝟙 A`.
(1) The hexagon at `(M, U, P)`, `M P : A ⟶ A` — G1's `lem_shadow_either_side_assoc_upper_weak`, Lean
`thetaUpper_hexagon_weak d d d M (𝟙 A) P` (the weak twin of `Cattrace.Paper.ShadowEitherSideAssocUpper` l. 177):
`θ_{M⊙U,P} ; Sh(a°⁻¹_{P,M,U}) = Sh(a°_{M,U,P}) ; θ_{M,U⊙P} ; Sh(a°_{U,P,M}) ; θ_{U,P⊙M}`.
(2) Naturality at `r°_M` (first variable) and `l°_P` (second) — `lem_shadow_either_side_natural_upper_weak`, Lean
`thetaUpper_naturality_left d d`, `thetaUpper_naturality_right d d` (S14's re-bound
`Cattrace.Paper.ShadowEitherSideNaturalUpper` l. 101, 153): `θ_{M⊙U,P} = Sh(r°_M ▷ P) ; θ_{M,P} ; Sh(P ◁ r°_M)⁻¹` and
`θ_{M,U⊙P} = Sh(M ◁ l°_P) ; θ_{M,P} ; Sh(l°_P ▷ M)⁻¹`.
(3) Mathlib's `Bicategory.triangle`, `a°_{M,U,P} ; (M ◁ l°_P) = r°_M ▷ P`: both sides of (1) begin with the isomorphism
`Sh(r°_M ▷ P) ; θ_{M,P}`; `cancel_epi` leaves `θ_{U,P⊙M} = Sh(a°⁻¹_{U,P,M} ; (l°_P ▷ M) ; (P ◁ r°_M)⁻¹ ; a°⁻¹_{P,M,U})
= Sh(l°_{P⊙M} ; r°⁻¹_{P⊙M})` (coherence of `B` for `⊙`: the `bicategory` tactic).
(4) At `P := M`, `M := U`: `θ_{U,M⊙U} = Sh(l°_{M⊙U} ; r°⁻¹_{M⊙U})`; naturality in the second variable at `r°_M` and
coherence (`(U ◁ r°_M) ; l°_M = l°_{M⊙U} ; r°_M`, `r°_{M⊙U} ; r°_M = (r°_M ▷ U) ; r°_M`) give
`θ_{U,M} = Sh(l°_M ; r°_M⁻¹)`, i.e. the claim.
IN LEAN: the one-datum transcription (all indices at `A`) of the landed generic proof `Cattrace.ShadowPreStructure.θ_id_comp_eq`
→ `θ_id_eq` → `θ_rightUnitor_of_hexagon` (`Cattrace.Bicategory.ShadowUnitOfHexagon`, G4's `lem_shadow_unit_left_of_hexagon`),
whose structure form wants data at every 0-cell (that form is what `shadowStructureUpper_weak` can use directly).
The only weak-specific input is the hexagon twin; its weak content is G2's cocycle `lem_shadow_rearrangement_cocycle_upper_weak`
with the residue twins (O°) `lem_shadow_three_block_openings_agree_upper_weak` and (Σ°)
`lem_shadow_three_block_swaps_compose_upper_weak` (`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.2,
md5 ebec281a94dac1f533371d6a85d28a6b). Estimate: 0.1 hd once the hexagon twin is landed (route (ii), direct): the
transcription is written and compiles against the stub (`lean/.sandbox/G3/weak_wave/scratch/ProbeUnitLeft.lean`, 35 lines, 1.6 s;
`triangle` must be written `Bicategory.triangle` inside `namespace Cattrace.ShadowDatum`, where `triangle` is the datum's field);
route (i), strictification, is not used: the proof is coherence-only on top of the twins.
EDGE CASES CHECKED: `M = U`: the right side `Sh(λ_ U)` is `Sh(ρ_ U)` (`unitors_equal`), so the claim says
`θ^{up}_{U,U} = 𝟙` — as (3) gives at `P = M = U`. The ℤ/2 model of the node's step 7 (`θ_{e,·} = id`, `θ_{s,e} = swap`)
satisfies the hexagon and THIS triangle but not the other one: this half is the one that follows from the hexagon,
the other half (`thetaUpper_leftUnitor_weak`) does not. Typing: `thetaUpper d d (𝟙 A) M : Sh(U ⊙ M) ≅ Sh(M ⊙ U)`,
`(ρ_ M).hom : M ⊙ U ⟶ M`, `(λ_ M).hom : U ⊙ M ⟶ M`, both sides `Sh(U ⊙ M) ⟶ Sh(M)` — the original's text verbatim. -/
theorem thetaUpper_rightUnitor_weak :
    (thetaUpper d d (𝟙 A) M).hom ≫ (shadowFunctor d).map (ρ_ M).hom = (shadowFunctor d).map (λ_ M).hom := by
  rw [ds_id_eq, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ShadowDatum

end Cattrace
