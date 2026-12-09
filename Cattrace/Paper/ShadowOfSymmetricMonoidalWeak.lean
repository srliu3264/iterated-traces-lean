import Cattrace.Paper.ShadowEitherSideShadowWeak
import Cattrace.Bicategory.Monoidal.DualizableWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Shadow
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak

/-!
# Proposition 6.11 over a WEAK symmetric monoidal bicategory: the shadow of a symmetric monoidal bicategory with 1-dualizable 0-cells

DAG node `prop_shadow_weak`: the weak twin (`dag/README.md`, the `_weak` rule for the two targets of 2026-11-11; the human's
decision in `SETUP.md`) of `prop_shadow` (`Cattrace.Targets.ShadowOfSymmetricMonoidal` with its data module
`Cattrace.Paper.ShadowOfSymmetricMonoidalData`). Not a target (`GOAL.md`'s weak rows are the Morita bicategory and Theorem 1.1
only), so it lives under `Paper/`: it is the first shadow of the weak umbra of `thm_monoidal_to_umbra_weak`
(`Cattrace.Paper.MonoidalToUmbraWeak`) and, through it, of the target `thm_main_bzn_weak`.

Source: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems* (arXiv:1908.07497;
`literature/iterated_traces-src/iterated_traces.tex`), Proposition 6.11 (`prop:shadow`), Section 6, line 1085; its proof, lines
1090-1111, with the circuit after line 1091 (the shadow functor) and Figures `fig:shadow_isomorphism`,
`fig:shadow_isomorphism_assoc`, `fig:shadow_isomorphism_unit` (PDF 6.13-6.15, p. 21; "All regions in these diagrams commute by
the naturality of the monoidal symmetry map and the unit maps", line 1111), read with the FULLY WEAK Definitions 6.3 (line 963)
and 6.10 (line 1052): Stay's definitions in full (`literature/stay-compact-closed-bicategories/src/ccb.tex`), every constraint
a genuine cell.

The paper's statement, word for word (lines 1086-1088):

> **Proposition 6.11.** If `B` is a symmetric monoidal bicategory and all 0-cells of `B` are 1-dualizable, `B` has a shadow
> that takes values in the category `B(I, I)`.

## The statement in Lean

Hypotheses, exactly the paper's with "symmetric monoidal bicategory" read weakly. `B` is a symmetric monoidal bicategory in the
fully weak sense (`Cattrace.SymmetricMonoidalBicategoryWeak`, DAG node `def_symmetric_monoidal_bicategory_weak`, with
`def_monoidal_bicategory_weak` through its parents). "All 0-cells of `B` are 1-dualizable" is, for every 0-cell `A`, a
1-dualizability datum of Definition 6.4 over the weak class (`Cattrace.OneDualizableDataWeak A`, DAG node `def_1_dualizable_weak`;
`Cattrace.Bicategory.Monoidal.DualizableWeak`): a dual `A*`, 1-cells `C_A : I → A ⊗ A*`, `E_A : A* ⊗ A → I` and the invertible
triangle 2-cells `△_A`, `△_{A*}`, with the genuine `L_A⁻¹`, `a_{A,A*,A}`, `R_A` inside `T_A = L_A⁻¹ ⊙ (C_A ⊗ U_A) ⊙ a ⊙ (U_A ⊗ E_A) ⊙ R_A`
and `a⁻¹_{A*,A,A*}`, `R_{A*}⁻¹`, `L_{A*}` inside `T_{A*}`. The shadow depends on this choice, so the statement quantifies it,
`data : ∀ A : B, OneDualizableDataWeak A`.

Conclusion: the paper's shadow is a shadow. The functors `⟨−⟩_A = ((data A).toShadowDatum).shadowFunctor : B(A, A) ⥤ B(I, I)`,
`⟨M⟩_A = C_A ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E_A` (the circuit after line 1091, `shadowFunctor_lower_obj`; no associator of `⊗` occurs
in this word, so nothing is suppressed in it), with the isomorphisms
`θ_{M,N} = ShadowDatum.thetaLower (data R).toShadowDatum (data S).toShadowDatum M N : ⟨M ⊙ N⟩_R ≅ ⟨N ⊙ M⟩_S` of Figure 6.13
(`thetaLower_hom`: insert the triangle `△_S` after `M`, rearrange by `γ = κ ; σ ; κ⁻¹` — the tensorator `χ`, the unit constraint
`ι`, the pseudonaturality 2-cells of `L`, `R`, `a`, `b`, Stay's `λ`, `ρ`, the braid-unit cells, `υ_I`, `Θ`, all genuine —, remove
the triangle `△_R` before `M`), satisfy the five axioms of a shadow valued in `B(I, I) = (unitObj B ⟶ unitObj B)` (Definition 2.12,
`def_shadow`, `Cattrace.ShadowStructure`): the conjuncts of `shadowOfSymmetricMonoidal_weak` are, in order, the five fields of
`ShadowStructure` for these functors and this `θ` — (1) naturality of `θ` in `M`, (2) naturality in `N`, (3) the hexagon, axiom (i),
(4) the left unit triangle `θ_{M,U} ; ⟨l⟩ = ⟨r⟩`, (5) the right unit triangle `θ_{U,M} ; ⟨r⟩ = ⟨l⟩`. The text is that of the target
`Cattrace.shadowOfSymmetricMonoidal` (`Cattrace.Targets.ShadowOfSymmetricMonoidal`, lines 60-120) with `sh data R` written out as
`((data R).toShadowDatum).shadowFunctor` and `theta data M N` as `thetaLower (data R).toShadowDatum (data S).toShadowDatum M N`:
the quasistrict `abbrev`s `ShadowOfSymmetricMonoidal.sh`, `theta` of `Cattrace.Paper.ShadowOfSymmetricMonoidalData` are bound over the
quasistrict class and their module imports the quasistrict proofs, so the weak module writes the composites they unfold to
(`sh_obj`, `theta_hom` are `rfl` there) and declares no second abbrev for the same notion (`stages/2-statements.md` §3.1).

The construction — the `ShadowStructure` and the bundled `Shadow` — is `ShadowOfSymmetricMonoidal.shadowStructure_weak` and
`shadow_weak` below; the theorem is proved from the five fields of the structure, which is `lem_shadow_either_side_lower_weak`
(`ShadowDatum.shadowStructure_weak`, `Cattrace.Paper.ShadowEitherSideShadowWeak`) at the lower data; the proofs still to be given
are the named theorems of the sibling nodes there (`thetaLower_leftUnitor_weak`, `thetaLower_rightUnitor_weak`, G2's
`thetaLower_hexagon_weak`), and the naturality is `lem_shadow_either_side_natural_lower` generalized in place.

## Translation

As in `Cattrace.Paper.ShadowEitherSide`: `B(A, A)` is `A ⟶ A`, `M ⊙ N` (first `M`, then `N`) is `M ≫ N`, `U_A` is `𝟙 A`, `I` is
`unitObj B`, `X ⊗ Y` the tensor of the monoidal bicategory, `b_{X,Y} = braid X Y` the braiding; `α_`, `λ_`, `ρ_` the associator
and unitors of `B` for `⊙`; `◁`, `▷` its whiskerings; composition is diagrammatic, `f ≫ g` = "`f` then `g`".
`(data A).toShadowDatum` is the datum of `A` read as a lower one-sided datum, field for field (`OneDualizableData.toShadowDatum`,
every field `rfl`; `OneDualizableDataWeak A` is `OneDualizableData A` by definition, the class supplying the 1-cell data).

## Proof (DAG node `prop_shadow_weak`, 4 steps)

1. *Hypotheses* (`def_symmetric_monoidal_bicategory_weak`, `def_monoidal_bicategory_weak`, `def_1_dualizable_weak`,
   `def_shadow_functor_either_side`): `B` weak symmetric monoidal, and for every `A` the datum `data A = (A*, C_A, E_A, △_A, △_{A*})`,
   literally a lower one-sided datum `(data A).toShadowDatum` with `△' = △_{A*}` (the structure `ShadowDatum` binds only
   `MonoidalBicategoryStruct B`, so it carries over).
2. *The shadow functor* (`def_shadow_functor_either_side` read over the weak class): the paper's composite
   `C_A ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E_A` is `ShadowDatum.shadowFunctor (data A).toShadowDatum`, a functor `B(A, A) ⥤ B(I, I)`
   (a composite of Mathlib functors, functorial for every `B`).
3. *The shadow isomorphism* (`def_shadow_isomorphism_either_side_lower`, `def_shadow_rearrangement_either_side_lower`): Figure 6.13's
   `Z2 →△ Z3 ↔γ Y3 →△⁻¹ X5` is `thetaLower (data R).toShadowDatum (data S).toShadowDatum M N`, with `γ` the explicit rearrangement
   `gammaLower`, its cells `(k1)-(k5)`, `(s1)-(s4)` genuine (`lem_braiding_unit_weak`, `lem_unit_equivalences_agree_weak`,
   `lem_cyclic_shift_braiding_compat` inside).
4. *The axioms* (`lem_shadow_either_side_lower_weak`, `def_shadow`): the general theorem for the lower side at the data of step 1,
   `ShadowDatum.shadowStructure_weak (fun A => (data A).toShadowDatum) = shadowStructure_weak data`, whose `θ` is the `θ` of
   step 3 by definition, gives the five axioms: (N) `lem_shadow_either_side_natural_lower` (carries over), (H)
   `lem_shadow_either_side_assoc_lower_weak`, (U) `lem_shadow_either_side_unit_left_lower_weak` from the hexagon and the
   naturality, `lem_shadow_either_side_unit_lower_weak` through the involutivity of `θ` — so they form a shadow on `B` valued in
   `B(I, I)` (the hom-category of `B` at `I`, the underlying category of `def_unit_endomorphism_category_weak`), which is the
   proposition for weak `B`.

Imports: `Cattrace.Paper.ShadowEitherSideShadowWeak` (the general theorem) and the modules of the node's statement dependencies.
The statement dependency `def_unit_endomorphism_category_weak` (`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak`,
hand W1) is the DAG's formality for the value category `B(I, I)`, reached here as the hom-category of `B`; its import line is added
last, when that module exists (`PLAN.md` §2.4). No `sorry` in this module.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, OneDualizableDataWeak A)

/-- The shadow structure of Proposition 6.11 over a weak symmetric monoidal bicategory on the functors
`⟨−⟩_A = ((data A).toShadowDatum).shadowFunctor`, `⟨M⟩_A = C_A ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E_A`, with the isomorphisms
`θ_{M,N} = thetaLower (data R).toShadowDatum (data S).toShadowDatum M N` of Figure 6.13 (Definition 2.12,
`Cattrace.ShadowStructure`): the general theorem of DAG node `lem_shadow_either_side_lower_weak`,
`ShadowDatum.shadowStructure_weak`, at the lower data `fun A => (data A).toShadowDatum` (`prop_shadow_weak`, step 4). Its `θ` is
that `thetaLower` by definition (`shadowStructure_weak_θ`); its five axiom fields are the named theorems of the sibling nodes
(naturality in each variable, the hexagon, the two unit triangles) over the weak class. No `sorry` of its own. This is the
first shadow (`shShadow`) of the weak umbra of `thm_monoidal_to_umbra_weak`. -/
def shadowStructure_weak : ShadowStructure (fun A : B => ((data A).toShadowDatum).shadowFunctor) :=
  ShadowDatum.shadowStructure_weak (fun A => (data A).toShadowDatum)

/-- The isomorphism of the shadow structure is `θ_{M,N} = thetaLower (data R).toShadowDatum (data S).toShadowDatum M N`,
by definition. -/
@[simp]
theorem shadowStructure_weak_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (shadowStructure_weak data).θ M N =
      ShadowDatum.thetaLower (data R).toShadowDatum (data S).toShadowDatum M N :=
  rfl

/-- The shadow of Proposition 6.11 over a weak symmetric monoidal bicategory as a bundled shadow on `B` valued in `B(I, I)`
(`Cattrace.Shadow`): the functors `⟨−⟩_A = ((data A).toShadowDatum).shadowFunctor` with their shadow structure. -/
def shadow_weak : Shadow B (unitObj B ⟶ unitObj B) where
  sh A := ((data A).toShadowDatum).shadowFunctor
  str := shadowStructure_weak data

@[simp] theorem shadow_weak_sh (A : B) :
    (shadow_weak data).sh A = ((data A).toShadowDatum).shadowFunctor := rfl

@[simp] theorem shadow_weak_str : (shadow_weak data).str = shadowStructure_weak data := rfl

end ShadowOfSymmetricMonoidal

open ShadowDatum ShadowOfSymmetricMonoidal MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Proposition 6.11 over a weak symmetric monoidal bicategory** (Campbell–Ponto, `prop:shadow`, `iterated_traces.tex`
line 1085, with Definitions 6.3 and 6.10 fully weak; DAG node `prop_shadow_weak`, the weak twin of the target `prop_shadow`; not
a target): "If `B` is a symmetric monoidal bicategory and all 0-cells of `B` are 1-dualizable, `B` has a shadow that takes values
in the category `B(I, I)`" — namely the paper's: for a 1-dualizability datum `data A = (A*, C_A, E_A, △_A, △_{A*})` (Definition
6.4 over the weak class, `OneDualizableDataWeak`) chosen for every 0-cell `A`, the functors
`⟨−⟩_A = ((data A).toShadowDatum).shadowFunctor : B(A, A) ⥤ B(I, I)`, `⟨M⟩_A = C_A ⊙ (M ⊗ U_{A*}) ⊙ b_{A,A*} ⊙ E_A` (the circuit of
the proof, line 1091), with the isomorphisms `θ_{M,N} = thetaLower (data R).toShadowDatum (data S).toShadowDatum M N :
⟨M ⊙ N⟩_R ≅ ⟨N ⊙ M⟩_S` of Figure 6.13 (insert the triangle `△_S` after `M`, rearrange by `γ`, remove the triangle `△_R` before
`M`; every cell of `γ` genuine), satisfy the five axioms of a shadow (Definition 2.12, the fields of `Cattrace.ShadowStructure`):
(1) `⟨f ▷ N⟩ ; θ_{M',N} = θ_{M,N} ; ⟨N ◁ f⟩` (naturality in `M`), (2) `⟨M ◁ g⟩ ; θ_{M,N'} = θ_{M,N} ; ⟨g ▷ M⟩` (naturality in `N`),
(3) `θ_{M ⊙ N, P} ; ⟨a⁻¹⟩ = ⟨a⟩ ; θ_{M, N ⊙ P} ; ⟨a⟩ ; θ_{N, P ⊙ M}` (the hexagon, axiom (i)), (4) `θ_{M, U} ; ⟨l⟩ = ⟨r⟩` and
(5) `θ_{U, M} ; ⟨r⟩ = ⟨l⟩` (the unit triangles, axiom (ii)). The text of the target `Cattrace.shadowOfSymmetricMonoidal` with the
quasistrict abbrevs `sh`, `theta` written out and the class read weakly.

Proof: the four steps of the DAG node, in the module docstring; in Lean, the five fields of
`ShadowOfSymmetricMonoidal.shadowStructure_weak data`, the general theorem of `lem_shadow_either_side_lower_weak`
(`ShadowDatum.shadowStructure_weak`) at the lower data `fun A => (data A).toShadowDatum`, whose `θ` is this `θ` by definition. -/
theorem shadowOfSymmetricMonoidal_weak (data : ∀ A : B, OneDualizableDataWeak A) :
    (∀ {R S : B} {M M' : R ⟶ S} (f : M ⟶ M') (N : S ⟶ R),
        ((data R).toShadowDatum.shadowFunctor).map (f ▷ N) ≫
            (thetaLower (data R).toShadowDatum (data S).toShadowDatum M' N).hom =
          (thetaLower (data R).toShadowDatum (data S).toShadowDatum M N).hom ≫
            ((data S).toShadowDatum.shadowFunctor).map (N ◁ f)) ∧
    (∀ {R S : B} (M : R ⟶ S) {N N' : S ⟶ R} (g : N ⟶ N'),
        ((data R).toShadowDatum.shadowFunctor).map (M ◁ g) ≫
            (thetaLower (data R).toShadowDatum (data S).toShadowDatum M N').hom =
          (thetaLower (data R).toShadowDatum (data S).toShadowDatum M N).hom ≫
            ((data S).toShadowDatum.shadowFunctor).map (g ▷ M)) ∧
    (∀ {R S T' : B} (M : R ⟶ S) (N : S ⟶ T') (P : T' ⟶ R),
        (thetaLower (data R).toShadowDatum (data T').toShadowDatum (M ≫ N) P).hom ≫
            ((data T').toShadowDatum.shadowFunctor).map (α_ P M N).inv =
          ((data R).toShadowDatum.shadowFunctor).map (α_ M N P).hom ≫
            (thetaLower (data R).toShadowDatum (data S).toShadowDatum M (N ≫ P)).hom ≫
              ((data S).toShadowDatum.shadowFunctor).map (α_ N P M).hom ≫
                (thetaLower (data S).toShadowDatum (data T').toShadowDatum N (P ≫ M)).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (thetaLower (data C).toShadowDatum (data C).toShadowDatum M (𝟙 C)).hom ≫
            ((data C).toShadowDatum.shadowFunctor).map (λ_ M).hom =
          ((data C).toShadowDatum.shadowFunctor).map (ρ_ M).hom) ∧
    (∀ {C : B} (M : C ⟶ C),
        (thetaLower (data C).toShadowDatum (data C).toShadowDatum (𝟙 C) M).hom ≫
            ((data C).toShadowDatum.shadowFunctor).map (ρ_ M).hom =
          ((data C).toShadowDatum.shadowFunctor).map (λ_ M).hom) :=
  ⟨fun {_ _} {_ _} f N => (shadowStructure_weak data).θ_naturality_left f N,
    fun {_ _} M {_ _} g => (shadowStructure_weak data).θ_naturality_right M g,
    fun {_ _ _} M N P => (shadowStructure_weak data).θ_hexagon M N P,
    fun {_} M => (shadowStructure_weak data).θ_leftUnitor M,
    fun {_} M => (shadowStructure_weak data).θ_rightUnitor M⟩

end Cattrace
