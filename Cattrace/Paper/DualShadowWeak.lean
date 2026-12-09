import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.ShadowEitherSideShadowUpperWeak
import Cattrace.Paper.ShadowOfSymmetricMonoidalWeak
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.TriangleStarInvertible
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak

/-!
# The second shadow `⟨⟨−⟩⟩` of Theorem 6.18 is a shadow, over a WEAK symmetric monoidal bicategory

DAG node `lem_dual_shadow_weak` (G4): the weak twin (`dag/README.md`'s `_weak` rule) of `lem_dual_shadow`
(`Cattrace.Paper.DualShadow`), the same statement over a symmetric monoidal bicategory in the FULLY WEAK sense of
Definitions 6.3 and 6.10 (`Cattrace.SymmetricMonoidalBicategoryWeak`, node `def_symmetric_monoidal_bicategory_weak`;
Stay's definitions as the paper recalls them; the human's direction of 2026-11-11, `SETUP.md`), with every 0-cell
2-dualizable in the weak sense (`Cattrace.TwoDualizableDataWeak`, node `def_2_dualizable_weak`, condition (3) with
the right duals `C*`, `E*` and their dual-pair 2-cells as data).

Source: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(`literature/iterated_traces-src/iterated_traces.tex`), proof of Theorem 6.18: lines 1218-1219 (the triangle 2-cells
`△*` for the duals `C*`, `E*`, Figure `fig:dual_triangle_2`, PDF 6.23) and lines 1244-1257 ("Then Proposition 6.11
implies there is a second shadow defined on `B(A, A)` as the bicategorical composition" `E*`, the braiding, `M`, `C*`;
PDF Figure 6.26 (B)), read with the proof of Proposition 6.11 (lines 1090-1111) for the duals, now over the weak
definitions: every associativity and unit 1-cell of `⊗` the paper suppresses (line 1048) and every interchange 2-cell is
a genuine cell of Definitions 6.3 and 6.10 (`literature/stay-compact-closed-bicategories/src/ccb.tex`, lines 690-2126),
inserted where the typing requires, in the places the quasistrict modules fixed.

## The statement (the node's CLAIM)

For `D A : TwoDualizableDataWeak A` chosen for every 0-cell `A` (`A*`, `C_A`, `E_A`, `△_A`, `△_{A*}`, the right duals
`C*_A = (D A).coevDual`, `E*_A = (D A).evDual` with `I_C, P_C, C_E, L_E`), the functors
`⟨⟨−⟩⟩_A : B(A, A) → B(I, I)`, `⟨⟨M⟩⟩ = E*_A ⊙ (b_{A*,A} ⊙ ((M ⊗ U_{A*}) ⊙ C*_A))` on 2-cells by whiskering
(`dshShadow_weak_sh_obj`), together with the isomorphisms `θ'_{M,N} : ⟨⟨M ⊙ N⟩⟩ ≅ ⟨⟨N ⊙ M⟩⟩` built from `△*_A` exactly as
`θ` is built from `△_A` in `prop_shadow_weak` — the upper shadow isomorphism `θ^{up}` of
`def_shadow_isomorphism_either_side_upper` at the upper data `(A*, E*_A, C*_A, △*_A, △*_{A*})` of `def_triangle_star`
(`ShadowDatum.thetaUpper (D R).upperShadowDatum (D S).upperShadowDatum M N`: insert `△*_S` after `M`, the upper
rearrangement `γ^{up}`, remove `△*_R` before `M`) — form a shadow on `B` valued in the category `B(I, I)`
(Definition 2.12, `Cattrace.ShadowStructure`; the hom-category `unitObj B ⟶ unitObj B`, the underlying category of
`def_unit_endomorphism_category_weak`): `dshShadowStructure_weak D`. The lower twin: `⟨−⟩_A` with `θ = thetaLower` at
the 1-dualizability parts `(D A).toOneDualizableData` is a shadow, `shShadowStructure_weak D` (`prop_shadow_weak`).

## The route (the node's steps 1-5; the quasistrict module's route, the genuine cells now inside the words)

The module is an instance, not a construction, exactly as `Cattrace.Paper.DualShadow`:

1. *The datum.* `(D A).upperShadowDatum : ShadowDatum .upper A` (`Cattrace.Paper.ShadowEitherSide`,
   `def_shadow_functor_either_side`) is `def_triangle_star`'s `starOneDualizableData` read as an upper datum for `A`:
   coevaluation `E*_A : I → A* ⊗ A`, evaluation `C*_A : A ⊗ A* → I`, `△ = △*_A : U_A ⇒ T*_A` and `△' = △*_{A*}`
   (`Cattrace.Bicategory.Monoidal.TriangleStar`, over `MonoidalBicategoryStruct` alone; invertible by
   `lem_triangle_star_invertible`, `Cattrace.Bicategory.Monoidal.TriangleStarInvertible`, stated in place for both
   readings). The words `T*_A`, `T*'_{A*}` now carry genuine `a`, `L`, `R` factors with genuine unit/counit cells of the
   adjoint equivalences and the genuine `ι`, `χ` inside the transported units `F_A(I_C)`, `G_A(C_E)` — the node's step 1.
2. *The general weak construction, upper side.* Proposition 6.11 for upper one-sided data over weak `B`:
   `ShadowDatum.shadowStructureUpper_weak δ : ShadowStructure (fun A => (δ A).shadowFunctor)`, with
   `θ = thetaUpper (δ R) (δ S) M N` (G3's `lem_shadow_either_side_upper_weak`,
   `Cattrace.Paper.ShadowEitherSideShadowUpperWeak`), whose five axiom fields are the named theorems of the upper twins:
   (N) `thetaUpper_naturality_left/right` (`Cattrace.Paper.ShadowEitherSideNaturalUpper`, re-bound weakly in S14's set,
   `lem_shadow_either_side_natural_upper(_weak)`), (H) `thetaUpper_hexagon_weak` (G1's
   `lem_shadow_either_side_assoc_upper_weak`; weak content: the cocycle residues (O°), (Σ°)), (U)
   `thetaUpper_leftUnitor_weak` (`lem_shadow_either_side_unit_upper_weak`, via the involutivity of `θ^{up}` and of the
   mirrored necklace swap) and `thetaUpper_rightUnitor_weak` (`lem_shadow_either_side_unit_left_upper_weak`, from the
   hexagon and naturality, the Joyal–Street Prop. 1 pattern).
3. *Identification of the functor with `⟨⟨−⟩⟩`.* `(shadowFunctor (D A).upperShadowDatum).obj M` is the word
   `E*_A ⊙ (b_{A*,A} ⊙ ((M ⊗ U_{A*}) ⊙ C*_A))` bracketed from the right (`dshShadow_weak_sh_obj`, `rfl`): the same
   composite of `M ↦ (M, U_{A*})`, the hom-functor of `⊗` and pre- and post-composition by the fixed 1-cells as
   `def_penumbra_functors_B`'s `(D A).dsh` (`TwoDualizableData.dsh_eq_upper_shadowFunctor`, `rfl`, in
   `Cattrace.Paper.PenumbraFunctorsB`); its 0-cells `I, A* ⊗ A, A ⊗ A*, I` are reached without any associator or
   unitor of `⊗`, so no genuine 1-cell is added. The node's `φ` is the identity.
4. *`θ'`.* `θ' := θ^{up}` at these data (step 4's transport along `φ` is void).
5. *Conclusion.* `dshShadowStructure_weak D := shadowStructureUpper_weak (fun A => (D A).upperShadowDatum)` has the type
   `ShadowStructure (fun A => shadowFunctor (D A).upperShadowDatum)` by `rfl`; that is the node's claim.

## Why the functor is written `shadowFunctor (D A).upperShadowDatum` and not `(D A).dsh` (PLAN.md §1.3, finding F1)

`Cattrace.Paper.PenumbraFunctorsB` (`def_penumbra_functors_B`, `(D A).dsh`) is cast-free in text but bound
`[SymmetricMonoidalBicategory B]` and not in S14's generalization set (its import closure reaches the cast kit only through
the content-free import of `Cattrace.Paper.ShadowOfSymmetricMonoidalData`); under the in-place ruling of 2026-11-12 it gets no
twin and is generalized in place in a NEXT set. Until then `(D A).dsh` does not exist over the weak class, so this module names
the functor as the term it unfolds to, `ShadowDatum.shadowFunctor (D A).upperShadowDatum` (equal to `(D A).dsh` by `rfl`,
`dsh_eq_upper_shadowFunctor`); the type is restated over `dsh` when that set lands (the two types are the same term). The
import line `import Cattrace.Paper.PenumbraFunctorsB` (the DAG's `stages/2-statements.md` §3.7 formality for the statement
dependency `def_penumbra_functors_B`; none of its quasistrict declarations is used here) is added at the landing, against the
rebuilt mirror: in a private root built on S14's frozen set it imports the stale published cast-kit closure of
`ShadowOfSymmetricMonoidalData` and fails on a duplicated auto-generated equation lemma (`ShadowDatum.s2.eq_1`, PLAN.md §5(b)).
Likewise the lower half is typed over `((D A).toOneDualizableData.toShadowDatum).shadowFunctor` (`= (D A).sh` by `rfl`,
`sh_eq_shadowFunctor`).

## Status of `sorry`

This module adds no `sorry` (an instance). The open proofs are the named theorems of the twins its fields cite:
`thetaUpper_hexagon_weak` (G1, `lem_shadow_either_side_assoc_upper_weak`), `thetaUpper_leftUnitor_weak` (G3,
`lem_shadow_either_side_unit_upper_weak`), `thetaUpper_rightUnitor_weak` (G3, `lem_shadow_either_side_unit_left_upper_weak`),
and the lower ones through `ShadowOfSymmetricMonoidal.shadowStructure_weak` (`prop_shadow_weak`,
`lem_shadow_either_side_lower_weak`, G2's `lem_shadow_either_side_assoc_lower_weak`, G4's unit twins). Each carries its
source and proof plan in its own module.

Conventions: composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `X ⊗ Y`, `f ⊗ₘ g` the tensor of the weak
monoidal bicategory, `b_{X,Y} = braid X Y` the braiding, `U_X = 𝟙 X`, `I = unitObj B`; `D A` is the paper's chosen data
`(A*, C_A, E_A, △_A, △_{A*})` with the right duals `(C*_A, I_C, P_C)`, `(E*_A, C_E, L_E)` (Definition 6.16, condition (3)),
`TwoDualizableDataWeak A = TwoDualizableData A` by definition (`Cattrace.Bicategory.Monoidal.TwoDualizableWeak`). The class and `D`
are bound in every declaration's own binder (not a `variable` line), so that each statement text names the weak class (the duplicate-statement
key of `tools/leanindex.statement_key`, the lead's rule of 2026-11-13 20:3xZ).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- **The second shadow of Theorem 6.18, over a WEAK symmetric monoidal bicategory** (DAG node `lem_dual_shadow_weak`;
Campbell–Ponto, proof of Theorem 6.18, lines 1218-1219 and 1244-1257, Figures 6.23 and 6.26 (B); the weak twin of
`TwoDualizableData.dshShadowStructure`, `Cattrace.Paper.DualShadow`): for weak 2-dualizability data `D A` chosen for every
0-cell `A`, the functors `⟨⟨−⟩⟩_A = ShadowDatum.shadowFunctor (D A).upperShadowDatum`,
`⟨⟨M⟩⟩ = E*_A ⊙ (b_{A*,A} ⊙ ((M ⊗ U_{A*}) ⊙ C*_A))` (`= (D A).dsh` of `def_penumbra_functors_B` by `rfl`,
`dsh_eq_upper_shadowFunctor`; written this way until `PenumbraFunctorsB` is generalized in place, PLAN.md F1), with the
shadow isomorphisms `θ'_{M,N} = θ^{up}_{M,N}` of the upper data `(A*, E*_A, C*_A, △*_A, △*_{A*})` of `def_triangle_star`
(`thetaUpper (D R).upperShadowDatum (D S).upperShadowDatum M N`: insert `△*_S` after `M`, rearrange by the upper `γ`,
remove `△*_R` before `M`) form a shadow on `B` valued in `B(I, I)` (Definition 2.12, `Cattrace.ShadowStructure`):
Proposition 6.11 for upper one-sided data over weak `B` (`ShadowDatum.shadowStructureUpper_weak`, G3's
`lem_shadow_either_side_upper_weak`) at the data `(D A).upperShadowDatum`; the identification `φ` of the node's steps 3-4
is the identity. The genuine coherence cells of Definitions 6.3/6.10 sit inside `△*` (the words `T*_A`, `T*'_{A*}`) and
inside `γ^{up}` (the tensorators, unit constraints and pseudonaturality cells of the rearrangement); no `sorry` of its own. -/
def dshShadowStructure_weak [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) :
    ShadowStructure (fun A : B => ShadowDatum.shadowFunctor (D A).upperShadowDatum) :=
  ShadowDatum.shadowStructureUpper_weak (fun A => (D A).upperShadowDatum)

/-- The shadow isomorphism `θ'` of the weak second shadow is `θ^{up}` at the upper data of `def_triangle_star`, by
definition (the node's `θ'_{M,N} := θ_{M,N}`, with `φ` the identity): G3's `shadowStructureUpper_weak_θ` at these data
(a `rfl` against the real module; written through G3's lemma so that it also elaborates against a hollow stub of it). -/
@[simp] theorem dshShadowStructure_weak_θ [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (dshShadowStructure_weak D).θ M N =
      ShadowDatum.thetaUpper (D R).upperShadowDatum (D S).upperShadowDatum M N :=
  ShadowDatum.shadowStructureUpper_weak_θ (fun A => (D A).upperShadowDatum) M N

/-- `dshShadowStructure_weak D` is `shadowStructureUpper_weak` at the upper data, as the same term. -/
theorem dshShadowStructure_weak_eq [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) :
    dshShadowStructure_weak D =
      ShadowDatum.shadowStructureUpper_weak (fun A => (D A).upperShadowDatum) :=
  rfl

/-- The weak second shadow of Theorem 6.18 as a bundled shadow on `B` valued in `B(I, I)` (`Cattrace.Shadow`): the
functors `⟨⟨−⟩⟩_A = shadowFunctor (D A).upperShadowDatum` with `dshShadowStructure_weak D`. -/
def dshShadow_weak [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) :
    Shadow B (unitObj B ⟶ unitObj B) where
  sh A := ShadowDatum.shadowFunctor (D A).upperShadowDatum
  str := dshShadowStructure_weak D

@[simp] theorem dshShadow_weak_sh [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) (A : B) :
    (dshShadow_weak D).sh A = ShadowDatum.shadowFunctor (D A).upperShadowDatum := rfl

@[simp] theorem dshShadow_weak_str [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) :
    (dshShadow_weak D).str = dshShadowStructure_weak D := rfl

/-- The functor of the weak second shadow on objects is the paper's word (proof of Theorem 6.18, line 1244, Figure 6.26 (B);
the node's CLAIM): `⟨⟨M⟩⟩ = E*_A ⊙ (b_{A*,A} ⊙ ((M ⊗ U_{A*}) ⊙ C*_A))`, bracketed from the right — `E*_A = (D A).evDual`
emits `A*` below `A`, the braiding exchanges the strands, `M ⊗ U_{A*}` acts on the strand `A`, `C*_A = (D A).coevDual`
consumes `A` below `A*`. No associator or unitor of `⊗` is suppressed in this word (each factor's target is the next
factor's source), so it is the same word as in the quasistrict `(D A).dsh` (`dsh_obj`). -/
theorem dshShadow_weak_sh_obj [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) (A : B) (M : A ⟶ A) :
    ((dshShadow_weak D).sh A).obj M =
      (D A).evDual ≫ (braid (D A).dual A ≫ ((M ⊗ₘ 𝟙 (D A).dual) ≫ (D A).coevDual)) :=
  rfl

/-- **The first shadow of Theorem 6.18 over weak `B`, at the level of the 2-dualizability data** (the lower twin of
`dshShadowStructure_weak`; Proposition 6.11 in weak form, DAG node `prop_shadow_weak`, for the 1-dualizability parts
`(D A).toOneDualizableData = (A*, C_A, E_A, △_A, △_{A*})`): the functors `⟨−⟩_A = ((D A).toOneDualizableData.toShadowDatum).shadowFunctor`,
`⟨M⟩ = C_A ⊙ ((M ⊗ U_{A*}) ⊙ (b_{A,A*} ⊙ E_A))` (`= (D A).sh` of `def_penumbra_functors_B` by `rfl`, `sh_eq_shadowFunctor`),
with the shadow isomorphisms `θ_{M,N} = thetaLower` of Figure 6.13, form a shadow on `B` valued in `B(I, I)`:
`ShadowOfSymmetricMonoidal.shadowStructure_weak` (`Cattrace.Paper.ShadowOfSymmetricMonoidalWeak`, i.e.
`ShadowDatum.shadowStructure_weak` of `lem_shadow_either_side_lower_weak` at the lower data) at
`fun A => (D A).toOneDualizableData`. The weak twin of `TwoDualizableData.shShadowStructure`. -/
def shShadowStructure_weak [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) :
    ShadowStructure (fun A : B => ((D A).toOneDualizableData.toShadowDatum).shadowFunctor) :=
  ShadowOfSymmetricMonoidal.shadowStructure_weak (fun A => (D A).toOneDualizableData)

/-- The shadow isomorphism of the weak first shadow is `thetaLower` at the lower data, by definition. -/
@[simp] theorem shShadowStructure_weak_θ [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (shShadowStructure_weak D).θ M N =
      ShadowDatum.thetaLower (D R).toOneDualizableData.toShadowDatum
        (D S).toOneDualizableData.toShadowDatum M N :=
  rfl

/-- `shShadowStructure_weak D` is `ShadowOfSymmetricMonoidal.shadowStructure_weak` at the 1-dualizability parts, as the
same term. -/
theorem shShadowStructure_weak_eq [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) :
    shShadowStructure_weak D =
      ShadowOfSymmetricMonoidal.shadowStructure_weak (fun A => (D A).toOneDualizableData) :=
  rfl

/-- The weak first shadow of Theorem 6.18 as a bundled shadow (`Cattrace.Shadow`): the functors `⟨−⟩_A` with
`shShadowStructure_weak D`. -/
def shShadow_weak [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) :
    Shadow B (unitObj B ⟶ unitObj B) where
  sh A := ((D A).toOneDualizableData.toShadowDatum).shadowFunctor
  str := shShadowStructure_weak D

@[simp] theorem shShadow_weak_sh [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) (A : B) :
    (shShadow_weak D).sh A = ((D A).toOneDualizableData.toShadowDatum).shadowFunctor := rfl

@[simp] theorem shShadow_weak_str [SymmetricMonoidalBicategoryWeak B]
    (D : ∀ A : B, TwoDualizableDataWeak A) :
    (shShadow_weak D).str = shShadowStructure_weak D := rfl

end Cattrace.TwoDualizableData
