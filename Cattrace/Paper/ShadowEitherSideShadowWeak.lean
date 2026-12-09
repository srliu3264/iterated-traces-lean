import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Shadow
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.DualizableWeak
import Cattrace.Paper.ShadowEitherSideNatural
import Cattrace.Bicategory.Monoidal.Weak.ShadowEitherSideAssoc
import Cattrace.Paper.ShadowEitherSideUnitLeftWeak
import Cattrace.Paper.ShadowEitherSideUnitWeak
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak

/-!
# The shadow of a one-sided dualizability datum over a WEAK symmetric monoidal bicategory (Proposition 6.11, lower side)

DAG node `lem_shadow_either_side_lower_weak`: the weak twin (`dag/README.md`, the `_weak` rule for the two targets of 2026-11-11;
the human's decision in `SETUP.md`) of `lem_shadow_either_side_lower` (`Cattrace.Paper.ShadowEitherSideShadow`,
`ShadowDatum.shadowStructure`): the same construction over a symmetric monoidal bicategory in the FULLY WEAK sense of
Definitions 6.3 and 6.10 (`Cattrace.SymmetricMonoidalBicategoryWeak`, `Cattrace.Bicategory.Monoidal.Weak.Symmetric`; Stay's
definitions as the paper recalls them, `literature/stay-compact-closed-bicategories/src/ccb.tex`, no strictness), where every
constraint — the tensorator `χ`, the unit constraint `ι`, the associator and unitor adjoint equivalences `a`, `L`, `R` with their
pseudonaturality 2-cells, the modifications `π`, `λ`, `μ`, `ρ`, the braiding `b` with `b_{(f,g)}`, the hexagon modifications `R`,
`S` and the syllepsis `ν` — is a genuine cell, none a cast. It is the lower half of the conjunction `lem_shadow_either_side_weak`;
the upper half is G3's `lem_shadow_either_side_upper_weak` (`Cattrace.Paper.ShadowEitherSideShadowUpperWeak`).

Source: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(`literature/iterated_traces-src/iterated_traces.tex`), Proposition 6.11 (`prop:shadow`) and its proof, lines 1085-1111, with
Figures `fig:shadow_isomorphism`, `fig:shadow_isomorphism_assoc`, `fig:shadow_isomorphism_unit` (`II-shadow_isomorphism*.tex`;
PDF Figures 6.13-6.15, p. 21), read with the fully weak Definitions 6.3 (line 963) and 6.10 (line 1052); the two-sided form of
the node is the agents' (G1 and G4, 2026-10-25), so that `lem_dual_shadow_weak` does not repeat the proof.

## The statement (the node)

Let a lower one-sided dualizability datum `(A', C'_A, E'_A, △_A, △'_A)` be chosen for every 0-cell `A` of the weak symmetric
monoidal bicategory `B` (`δ A : ShadowDatum .lower A`, `Cattrace.Paper.ShadowEitherSide`; the structure binds
`MonoidalBicategoryStruct B` and is the same notion for the weak class; with the genuine `L⁻¹`, `a`, `R` inside the triangle word
`T_A`). Then the shadow functors `Sh_A : B(A, A) ⥤ B(I, I)` (`ShadowDatum.shadowFunctor`, over
`BraidedMonoidalBicategoryStructWeak B` since the in-place generalization set S14) together with the isomorphisms
`θ_{M,N} : Sh_R(M ⊙ N) ≅ Sh_S(N ⊙ M)` (`ShadowDatum.thetaLower`, over `SymmetricMonoidalBicategoryWeak B` since S14; its cells
`(k1)-(k5)`, `(s1)-(s4)` inside `gammaLower` all genuine) form a shadow on `B` valued in the category `B(I, I)` (Definition 2.12,
`Cattrace.ShadowStructure`): (N) `θ` is natural in `M` and `N`; (H) the hexagon; (U) the two unit triangles
`θ_{M,U} ; Sh(l°_M) = Sh(r°_M)` and `θ_{U,M} ; Sh(r°_M) = Sh(l°_M)`. The category `B(I, I)` is the hom-category of `B` at
`I = unitObj B`, the underlying category of `def_unit_endomorphism_category_weak`.

## Layout

* `ShadowDatum.shadowStructure_weak δ : ShadowStructure (fun A => (δ A).shadowFunctor)`, the shadow, with
  `θ := thetaLower (δ R) (δ S) M N` and the five axiom fields the theorems of the sibling nodes, each over the weak class:
  (N) `thetaLower_naturality_left`, `thetaLower_naturality_right` (`Cattrace.Paper.ShadowEitherSideNatural`,
  `lem_shadow_either_side_natural_lower`: its text is cast-free, so it carries over by the in-place generalization ruling of
  2026-11-12 — the module is re-typed over `SymmetricMonoidalBicategoryWeak B` in the set that follows S14, `PLAN.md` F3; no
  twin, no stand-in); (H) `thetaLower_hexagon_weak` (`Cattrace.Bicategory.Monoidal.Weak.ShadowEitherSideAssoc`, G2's
  `lem_shadow_either_side_assoc_lower_weak`); (U) `thetaLower_leftUnitor_weak` (`Cattrace.Paper.ShadowEitherSideUnitWeak`,
  `lem_shadow_either_side_unit_lower_weak`) and `thetaLower_rightUnitor_weak` (`Cattrace.Paper.ShadowEitherSideUnitLeftWeak`,
  `lem_shadow_either_side_unit_left_lower_weak`), each a named `sorry` with its proof plan in its own module.
* No `sorry` and no theorem of its own: every proof obligation is a cited theorem of a node; `shadowStructure_weak_θ` is the
  `rfl` reading of `θ`. The quasistrict module's `shadowStructure_leftUnitor` (a one-line restatement kept there so that no
  declaration disappeared from the library) is not mirrored: the twin cites the unit theorem directly.

## The node's steps

1. *Data and functors.* For every 0-cell `A` the chosen datum gives the triangle 1-cell `T_A` (genuine `L⁻¹`, `a`, `R` inside)
   and the functor `Sh_A = shadowFunctor (δ A)`, the composite of the hom-functor of `⊗` with the pre- and post-composition
   functors by `C'_A`, `b_{A,A'}`, `E'_A` (`def_shadow_functor_either_side`; no quasistrict field, carries over).
2. *The isomorphisms.* `θ_{M,N} = Sh_R(M ◁ (l°⁻¹ ; △_S ▷ N)) ; γ_{M,N} ; Sh_S(N ◁ (△_R⁻¹ ▷ M ; l°))` (`thetaLower`; Figure 6.13),
   an isomorphism since each factor is one; `γ = κ ; σ ; κ⁻¹` (`gammaLower`), its cells genuine.
3. (N) `lem_shadow_either_side_natural_lower`: naturality of structure cells (`whisker_exchange`, the unitors' naturality, the
   pseudonaturality of `b`, `mapComp_naturality`), valid over the weak class — the proof text is unchanged, only the binder.
4. (H) `lem_shadow_either_side_assoc_lower_weak` (Figure 6.14 over the weak class): the quasistrict text with the cast cocycle
   replaced by the weak cocycle `lem_shadow_rearrangement_cocycle_lower_weak` and its residues `(O)`, `(Σ)`.
5. (U), re-planned 2026-11-12: `lem_shadow_either_side_unit_left_lower_weak` from the hexagon and the naturality alone
   (`lem_shadow_unit_left_of_hexagon`); `lem_shadow_either_side_unit_lower_weak` through the involutivity of `θ`
   (`lem_shadow_unit_right_iff_involutive`, `lem_shadow_isomorphism_involutive_lower_weak`,
   `lem_necklace_swap_involutive_lower_weak`); no cusp on `U_{A'}` and no strictification theorem.
6. *Lower side.* Steps 1-5 are the data and axioms of a shadow on `B` valued in `B(I, I)` (`def_shadow`): the definition below.
7. *Instance.* A 1-dualizability datum `(A^∨, C, E, △_A, △_{A^∨})` for every 0-cell (`def_1_dualizable_weak`,
   `Cattrace.OneDualizableDataWeak`) is literally a lower datum (`OneDualizableData.toShadowDatum`); `Sh`, `θ` are then the paper's
   shadow and shadow isomorphism: `prop_shadow_weak` (`Cattrace.Paper.ShadowOfSymmetricMonoidalWeak`). The upper instance,
   `def_triangle_star`'s data, is `lem_shadow_either_side_upper_weak` (G3).

## Conventions

As in `Cattrace.Paper.ShadowEitherSide` and `Cattrace.Bicategory.Shadow`: composition is diagrammatic (`f ≫ g` is "`f` then `g`");
the node's `l°, r°, a°` are Mathlib's `λ_`, `ρ_`, `α_` of `B`; `Sh_A(α)` is `(shadowFunctor d).map α`; the value category `B(I, I)`
is the hom-category `unitObj B ⟶ unitObj B`.

Imports: the modules of the node's statement dependencies and of the five axiom theorems; `Cattrace.Bicategory.Monoidal.DualizableWeak`
for `def_1_dualizable_weak` (the instance of step 7). The statement dependency `def_unit_endomorphism_category_weak`
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak`, hand W1) is the DAG's formality for the value category `B(I, I)`, which
the Lean statement reaches as the hom-category of `B`; its import line is added last, when that module exists (`PLAN.md` §2.3).

-- used by: `prop_shadow_weak` (instantiates `shadowStructure_weak` at the lower data `OneDualizableData.toShadowDatum`),
`lem_dual_shadow_weak`, `thm_monoidal_to_umbra_weak`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable (δ : ∀ A : B, ShadowDatum .lower A)

/-- **Proposition 6.11 for one-sided data over a weak symmetric monoidal bicategory, lower side** (Campbell–Ponto,
`prop:shadow`, `iterated_traces.tex` lines 1085-1111, with Definitions 6.3 and 6.10 fully weak; DAG node
`lem_shadow_either_side_lower_weak`, steps 1-6): for a lower one-sided dualizability datum `δ A` chosen for every 0-cell `A`
of the weak symmetric monoidal bicategory `B`, the shadow functors `Sh_A = (δ A).shadowFunctor` with the isomorphisms
`θ_{M,N} = thetaLower (δ R) (δ S) M N` form a shadow on `B` valued in the category `B(I, I)` (Definition 2.12,
`Cattrace.ShadowStructure`). The five axiom fields are the theorems of the sibling nodes over the weak class: naturality
`thetaLower_naturality_left/right` (`lem_shadow_either_side_natural_lower`, generalized in place), the hexagon
`thetaLower_hexagon_weak` (`lem_shadow_either_side_assoc_lower_weak`, G2), the unit triangles `thetaLower_leftUnitor_weak`
(`lem_shadow_either_side_unit_lower_weak`) and `thetaLower_rightUnitor_weak` (`lem_shadow_either_side_unit_left_lower_weak`).
No `sorry` of its own. With the data of Definition 6.4 (`OneDualizableData.toShadowDatum`) this is the paper's shadow,
`prop_shadow_weak`; for a quasistrict `B` it specializes to `ShadowDatum.shadowStructure` field by field. -/
def shadowStructure_weak : ShadowStructure (fun A : B => (δ A).shadowFunctor) where
  θ M N := thetaLower (δ _) (δ _) M N
  θ_naturality_left f N := thetaLower_naturality_left (δ _) (δ _) f N
  θ_naturality_right M _ _ g := thetaLower_naturality_right (δ _) (δ _) M g
  θ_hexagon M N P := thetaLower_hexagon_weak (δ _) (δ _) (δ _) M N P
  θ_leftUnitor M := thetaLower_leftUnitor_weak (δ _) M
  θ_rightUnitor M := thetaLower_rightUnitor_weak (δ _) M

/-- The shadow isomorphism of `shadowStructure_weak δ` is `thetaLower`, by definition. -/
@[simp] theorem shadowStructure_weak_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (shadowStructure_weak δ).θ M N = thetaLower (δ R) (δ S) M N :=
  rfl

end Cattrace.ShadowDatum
