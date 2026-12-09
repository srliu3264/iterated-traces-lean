import Cattrace.Paper.ShadowEitherSideNaturalUpper
import Cattrace.Paper.ShadowEitherSideAssocUpperWeak
import Cattrace.Paper.ShadowEitherSideUnitLeftUpperWeak
import Cattrace.Paper.ShadowEitherSideUnitUpperWeak
import Cattrace.Bicategory.Shadow
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak

/-!
# The shadow of an upper one-sided dualizability datum over a WEAK symmetric monoidal bicategory (statement)

DAG node `lem_shadow_either_side_upper_weak` (G3's; the weak twin, `dag/README.md`'s `_weak` rule, of
`lem_shadow_either_side_upper` = `shadowStructureUpper` of `Cattrace.Paper.ShadowEitherSideShadowUpper`): the same
statement over a symmetric monoidal bicategory in the FULLY WEAK sense of Definitions 6.3 and 6.10
(`Cattrace.SymmetricMonoidalBicategoryWeak`, `def_symmetric_monoidal_bicategory_weak`; the human's direction of
2026-11-11, `SETUP.md`). Source: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(`literature/iterated_traces-src/iterated_traces.tex`), proof of Theorem 6.18, lines 1244-1257 ("Then Proposition 6.11
implies there is a second shadow defined on `B(A, A)`", PDF Figure 6.26 (B)), read as the mirror of the proof of
Proposition 6.11 (lines 1090-1111, Figures 6.13-6.15) with the braiding before `M`.

## The statement

For an upper one-sided dualizability datum `δ A : ShadowDatum .upper A` chosen for every 0-cell `A`
(`Cattrace.Paper.ShadowEitherSide`, re-bound `[BraidedMonoidalBicategoryStructWeak B]` in S14's generalization set),
the upper shadow functors `Sh_A = (δ A).shadowFunctor : B(A, A) → B(I, I)` with the upper shadow isomorphisms
`θ^{up}_{M,N} = thetaUpper (δ R) (δ S) M N` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`, re-bound
`[SymmetricMonoidalBicategoryWeak B]`) form a shadow on `B` valued in the hom-category `B(I, I)` (Definition 2.12,
`Cattrace.ShadowStructure`, generic). The category `B(I, I)` is the hom-category `unitObj B ⟶ unitObj B` of the
bicategory, a notion of the bicategory alone: the node's `def_unit_endomorphism_category_weak` is nominal here, as in
the quasistrict module. Its module `Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak` (G4's W1, interface
`lean/.sandbox/G4/weak_wave/INTERFACE_unitEnd.md`) is imported as the DAG's stmt_dep formality only — last import line, nothing of
it used, its scope `Cattrace.EndMonoidal` never opened (the `◁`/`▷`/`α_` ambiguity, `dag/README.md` l. 108).

## The fields and where they come from

`θ_naturality_left/right`: `thetaUpper_naturality_left/right` of S14's re-bound `Cattrace.Paper.ShadowEitherSideNaturalUpper`
(`lem_shadow_either_side_natural_upper_weak`, weak-ready). `θ_hexagon`: `thetaUpper_hexagon_weak`, G1's
`lem_shadow_either_side_assoc_upper_weak` (`Cattrace.Paper.ShadowEitherSideAssocUpperWeak`; compiled here against
G3's stub of that unstated statement — the landing waits for G1's module). `θ_leftUnitor`: `thetaUpper_leftUnitor_weak`
(`lem_shadow_either_side_unit_upper_weak`); `θ_rightUnitor`: `thetaUpper_rightUnitor_weak`
(`lem_shadow_either_side_unit_left_upper_weak`). This module itself carries no `sorry`: the open proofs are the named
theorems of the three twins. ALTERNATIVE ASSEMBLY (the node's step 5 re-planned): `ShadowPreStructure.toShadowStructure`
(`Cattrace.Bicategory.ShadowUnitIffInvolutive`) applied to the pre-structure (θ, naturality, hexagon) and the
involutivity `lem_shadow_isomorphism_involutive_upper_weak` gives the same `ShadowStructure` with both unit fields
proved generically; the one-datum unit twins stay theorems of their own either way. Choose at the lift.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

variable (δ : ∀ A : B, ShadowDatum .upper A)

/-- **The second shadow of Theorem 6.18, for upper one-sided data, over a WEAK symmetric monoidal bicategory**
(Campbell–Ponto, proof of Theorem 6.18, lines 1244-1257, Figure 6.26 (B); DAG node `lem_shadow_either_side_upper_weak`,
the weak twin of `shadowStructureUpper`, `Cattrace.Paper.ShadowEitherSideShadowUpper`, same text over
`[SymmetricMonoidalBicategoryWeak B]`): for an upper one-sided dualizability datum `δ A` chosen for every 0-cell `A`,
the upper shadow functors `Sh_A = (δ A).shadowFunctor` with the isomorphisms `θ^{up}_{M,N} = thetaUpper (δ R) (δ S) M N`
form a shadow on `B` valued in `B(I, I)` (Definition 2.12, `Cattrace.ShadowStructure`): naturality in both variables
(`thetaUpper_naturality_left/right`, `lem_shadow_either_side_natural_upper_weak`), the hexagon (`thetaUpper_hexagon_weak`,
G1's `lem_shadow_either_side_assoc_upper_weak`, whose weak content is G2's `lem_shadow_rearrangement_cocycle_upper_weak`
with the residue twins (O°) `lem_shadow_three_block_openings_agree_upper_weak`, (Σ°)
`lem_shadow_three_block_swaps_compose_upper_weak`, CANONICAL_FORMS.md v3.2 md5 ebec281a94dac1f533371d6a85d28a6b), the
first unit triangle (`thetaUpper_leftUnitor_weak`, `lem_shadow_either_side_unit_upper_weak`, via the involutivity
`lem_shadow_isomorphism_involutive_upper_weak`) and the second (`thetaUpper_rightUnitor_weak`,
`lem_shadow_either_side_unit_left_upper_weak`, from the hexagon alone). Instance: with the upper data of
`def_triangle_star` for 2-dualizable 0-cells in the weak sense the functors are `⟨⟨−⟩⟩` and `θ^{up}` the `θ'` of
`lem_dual_shadow_weak`. Estimate for the assembly: 0.1 hd once the four twins are landed (route (ii); route (i),
strictification, is not used anywhere above). Edge case: one 0-cell `A` with `δ A = d` recovers the two unit twins at `d`
as the fields at `C := A`; `shadowStructureUpper_weak_θ` is `rfl`. -/
def shadowStructureUpper_weak : ShadowStructure (fun A : B => (δ A).shadowFunctor) where
  θ M N := thetaUpper (δ _) (δ _) M N
  θ_naturality_left f N := thetaUpper_naturality_left (δ _) (δ _) f N
  θ_naturality_right M _ _ g := thetaUpper_naturality_right (δ _) (δ _) M g
  θ_hexagon M N P := thetaUpper_hexagon_weak (δ _) (δ _) (δ _) M N P
  θ_leftUnitor M := thetaUpper_leftUnitor_weak (δ _) M
  θ_rightUnitor M := thetaUpper_rightUnitor_weak (δ _) M

/-- The shadow isomorphism of `shadowStructureUpper_weak δ` is `thetaUpper`, by definition. -/
@[simp] theorem shadowStructureUpper_weak_θ {R S : B} (M : R ⟶ S) (N : S ⟶ R) :
    (shadowStructureUpper_weak δ).θ M N = thetaUpper (δ R) (δ S) M N :=
  rfl

end Cattrace.ShadowDatum
