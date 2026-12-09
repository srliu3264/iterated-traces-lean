import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.ShadowRearrangementNatural
import Cattrace.Bicategory.Monoidal.Weak.ShadowRearrangementCocycle

/-!
# The hexagon axiom for the shadow isomorphism `θ` of Proposition 6.11 (lower side) — WEAK TWIN

DAG node `lem_shadow_either_side_assoc_lower_weak` (the `_weak` rule of `dag/README.md`; the human's decision of 2026-11-11 in
`SETUP.md`): the statement of `Cattrace.Paper.ShadowEitherSideAssoc` (`thetaLower_hexagon`, DAG node
`lem_shadow_either_side_assoc_lower`) over a symmetric monoidal bicategory in the FULLY WEAK sense of Definitions 6.3 and 6.10
(`Cattrace.SymmetricMonoidalBicategoryWeak`, `Cattrace.Bicategory.Monoidal.Weak.Symmetric`; Stay's definitions as the paper recalls
them, no strictness), where every constraint of the structure is a genuine cell. The statement is byte-for-byte the original's with the
binder `[SymmetricMonoidalBicategory B]` replaced by `[SymmetricMonoidalBicategoryWeak B]`; the proof is the original's text, which uses
no quasistrict field and no cast (interchange, naturality of `a°`, `l°`, functoriality; `gammaLower_natural_left/right` and the weak
lower cocycle `gammaLower_cocycle_weak`, DAG node `lem_shadow_rearrangement_cocycle_lower_weak`, in place of the quasistrict
`gammaLower_cocycle`, whose proof is a cast computation). PROOF VERSION (re-landed proofs-only, 2026-11-14): the statement-only variant of 05:12Z (landing 20261114T051156-G2-780739) with the
import of the weak lower cocycle `Cattrace.Bicategory.Monoidal.Weak.ShadowRearrangementCocycle` added and the `sorry` replaced by the original's tactic
script with `gammaLower_cocycle_weak` for `gammaLower_cocycle`; the statement is byte-identical. Design: `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md`
v3.4 (md5 aab8048ce7f141db0ef645c1451a1a36).
Below, the original's documentation, which holds verbatim over the weak class.

DAG node `lem_shadow_either_side_assoc` (the G1 split of Proposition 6.11, `prop_shadow`, through
`lem_shadow_either_side`): axiom (i) of a shadow (Definition 2.12, `Cattrace.ShadowStructure.θ_hexagon`) for
the shadow functors `Sh_A` and the shadow isomorphism `θ` built from one-sided dualizability data.
Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*, proof of Proposition 6.11,
`literature/iterated_traces-src/iterated_traces.tex` lines 1109-1111 ("See Figure
`fig:shadow_isomorphism_assoc` for the associativity condition … All regions in these diagram commute by the
naturality of the monoidal symmetry map and the unit maps") and Figure `fig:shadow_isomorphism_assoc`
(`II-shadow_isomorphism_assoc.tex`; PDF Figure 6.14, p. 21).

## Statement

For lower data `dR`, `dS`, `dP` at three 0-cells `R`, `S`, `P` (`Cattrace.Paper.ShadowEitherSide`; duals,
coevaluations `C'`, evaluations `E'`, triangle 1-cells `T_R = dR.T`, …, triangle 2-cells `△_R = dR.triangle`, …,
shadow functors `Sh_R = shadowFunctor dR`, …) and 1-cells `M : R → S`, `N : S → P`, `Q : P → R`, with
`θ_{X,Y} = thetaLower d_X d_Y X Y : Sh_X(X ⊙ Y) ≅ Sh_Y(Y ⊙ X)` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`,
`θ = Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M))`, with `γ` the rearrangement
`gammaLower` of `Cattrace.Bicategory.Monoidal.ShadowRearrangement`):

`θ_{M⊙N,Q} ; Sh_P(a°⁻¹_{Q,M,N}) = Sh_R(a°_{M,N,Q}) ; θ_{M,N⊙Q} ; Sh_S(a°_{N,Q,M}) ; θ_{N,Q⊙M}`

as 2-cells `Sh_R((M ⊙ N) ⊙ Q) ⇒ Sh_P((Q ⊙ M) ⊙ N)` (`thetaLower_hexagon`). This is exactly the shape of the field
`θ_hexagon` of `Cattrace.ShadowStructure` (`Cattrace.Bicategory.Shadow`, with its 0-cells `R, S, T'` and 1-cells
`M, N, P` renamed to the node's `R, S, P` and `M, N, Q`), so that `lem_shadow_either_side` can use it as that field
for `sh X := shadowFunctor (d X)`, `θ X Y := thetaLower (d _) (d _) X Y`.

## The figure and the proof (the node's six steps)

Nodes of Figure 6.14 (lower side; 1-cells inside `Sh` written without `⊙`-brackets, each right-bracketed, the
inserted triangle `T_X` grouped with the 1-cell that follows it on the strand; `Sh(a°)` rebrackets to the form the
next arrow expects): `Z2 = Sh_R(M N Q)`, `Z3 = Sh_R(M T_S N Q)`, `Y3 = Sh_S(N Q T_R M)`, `X5 = Sh_S(N Q M)`,
`A1 = Sh_S(N T_P Q M)`, `A2 = Sh_P(Q M T_S N)`, `A3 = Sh_P(Q M N)`, `B1 = Sh_S(N T_P Q T_R M)`,
`B2 = Sh_P(Q T_R M T_S N)`, `B3 = Sh_P(Q T_R M N)`, `C1 = Sh_R(M T_S N T_P Q)`, `C2 = Sh_R(M N T_P Q)`. An arrow
`△_X` inserts `T_X` on the strand of `X` at the place shown (`Sh` of `X`-strand `◁ (l°⁻¹ ; △_X ▷ −)`,
`insertTriangle`), `△_X⁻¹` removes it (`removeTriangle`), `γ` is the rearrangement of the pair named by the
node's outer loop. The left column `Z2 → Z3 → Y3 → X5` is `θ_{M,N⊙Q}`; the bottom row `X5 → A1 → A2 → A3` is
`θ_{N,Q⊙M}`; the top row and right column `Z2 → C2 → B3 → A3` is `θ_{M⊙N,Q}`. The figure is tiled by seven
regions:

1. **Three interchange squares.** `Z2-Z3-C1-C2` (insert `T_S` after `M`, insert `T_P` after `N`, in either
   order): the two 2-cells act on disjoint factors of `M ⊙ N ⊙ Q`, so they commute by the interchange law of `B`
   (`whisker_exchange`, `mathlib_whisker_exchange`); apply `Sh_R` (`Functor.map_comp`). Likewise `Y3-X5-A1-B1`
   (remove `T_R` before `M`, insert `T_P` after `N`, in `Sh_S`) and `B2-B3-A3-A2` (remove `T_S` after `M`, remove
   `T_R` before `M`, in `Sh_P`).
2. **`Z3-Y3-B1-C1`**: `γ_{M,N⊙Q} ; Sh_S(insert T_P after N) = Sh_R(insert T_P after N) ; γ_{M,N⊙(T_P⊙Q)}`, the
   naturality of `γ` in its second variable at the 2-cell `N ◁ (l°⁻¹ ; (△_P ▷ Q)) : N ⊙ Q ⇒ N ⊙ (T_P ⊙ Q)`
   (`gammaLower_natural_right`, `Cattrace.Bicategory.Monoidal.ShadowRearrangementNatural`, DAG node
   `lem_shadow_rearrangement_natural`), after rebracketing by `Sh(a°)` (`mathlib_bicategory_coherence`).
3. **`C2-C1-B2-B3`**: `γ_{M⊙N,Q} ; Sh_P(Q ◁ T_R ◁ insert T_S after M) = Sh_R(insert T_S after M) ; γ_{M⊙(T_S⊙N),Q}`,
   the naturality of `γ` in its first variable at `M ◁ (l°⁻¹ ; (△_S ▷ N)) : M ⊙ N ⇒ M ⊙ (T_S ⊙ N)`
   (`gammaLower_natural_left`); the figure's arrow `B2 → B3` is the inverse of the insertion on the right side.
4. **`B1-B2-A2-A1`**: `γ_{N,Q⊙(T_R⊙M)} ; Sh_P(remove T_R) = Sh_S(remove T_R) ; γ_{N,Q⊙M}`, the naturality of `γ`
   in its second variable at `Q ◁ ((△_R⁻¹ ▷ M) ; l°_M) : Q ⊙ (T_R ⊙ M) ⇒ Q ⊙ M` (`gammaLower_natural_right`).
5. **`C1-B1-B2`, the triangle of three `γ`'s**: `γ_{M⊙(T_S⊙N),Q} = Sh(a°) ; γ_{M,N⊙(T_P⊙Q)} ; Sh(a°) ;
   γ_{N,Q⊙(T_R⊙M)} ; Sh(a°)`, the cocycle identity of the rearrangement (DAG node
   `lem_shadow_rearrangement_cocycle`).
6. **Assembly.** The boundary of the figure, `Z2 → Z3 → Y3 → X5 → A1 → A2 → A3` against `Z2 → C2 → B3 → A3`, is
   the claim; it commutes because the seven regions tile the figure and composition in `B(I, I)` is associative.
   The associator 2-cells `Sh(a°)` that the figure suppresses are inserted at each node as a fixed rebracketing;
   the resulting 2-cells agree with those of the statement by the coherence of `B` for `⊙` (any two composites of
   `a°`, `l°`, `r°` between the same bracketings are equal, `mathlib_bicategory_coherence`) and the naturality of
   `a°` with respect to the inserted and removed triangles (`mathlib_associator_unitor_naturality`).

## The Lean proof

Write `i_X Y := l°_Y⁻¹ ; (△_X ▷ Y) : Y ⇒ T_X ⊙ Y` for the insertion of the triangle of `X` before `Y` and
`r_X Y := (△_X⁻¹ ▷ Y) ; l°_Y : T_X ⊙ Y ⇒ Y` for its removal, so that `θ_{X,Y} = Sh_X(X ◁ i_Y Y) ; γ_{X,Y} ;
Sh_Y(Y ◁ r_X X)` (`thetaLower_hom`). The proof of `thetaLower_hexagon` has four parts.

1. *Cancellations and rebracketings in the hom-categories of `B`*: `i ; r = 1`, `r ; i = 1`
   (`hom_inv_whiskerRight`, `Iso.inv_hom_id`), and `(i_X N ▷ Q) ; a°_{T_X,N,Q} = i_X (N ⊙ Q)`,
   `a°_{T_X,M,N} ; r_X (M ⊙ N) = r_X M ▷ N` (naturality of `a°` in its first variable and
   `l°_{f ⊙ g} = a°⁻¹ ; (l°_f ▷ g)`, Mathlib `associator_naturality_left`, `leftUnitor_comp`).
2. *The three naturality regions*, each as `γ_{old} = Sh(insertion) ; γ_{new} ; Sh(removal)`:
   `γ_{M⊙N,Q}` through `γ_{M⊙(T_S⊙N),Q}` by `gammaLower_natural_left` at `M ◁ i_S N` (`C2-C1-B2-B3`),
   `γ_{M,N⊙Q}` through `γ_{M,N⊙(T_P⊙Q)}` by `gammaLower_natural_right` at `N ◁ i_P Q` (`Z3-Y3-B1-C1`), and
   `γ_{N,Q⊙M}` through `γ_{N,Q⊙(T_R⊙M)}` by `gammaLower_natural_right` at `Q ◁ i_R M` (`B1-B2-A2-A1`); the
   removal is moved to the right side by `i ; r = 1`.
3. *The three interchange regions* as equalities of 2-cells of `B(R, R)`, `B(S, S)`, `B(P, P)`, each one
   `whisker_exchange` and then associator naturality (`associator_naturality_right/middle`) with the
   rebracketings of part 1: `Z2-Z3-C1-C2` compares the 2-cell inside `Sh_R` on both sides of the claim,
   `Y3-X5-A1-B1` the one inside `Sh_S`, `B2-B3-A3-A2` the one inside `Sh_P` (here the two cancellations
   `r_P ; i_P = 1`, `r_R ; i_R = 1` remove the triangles that `θ_{M,N⊙Q}` takes out and `θ_{N,Q⊙M}` puts back).
4. *Assembly*: unfold the three `θ`, rewrite the three `γ` by part 2, the middle one then by the cocycle
   `gammaLower_cocycle` (`C1-B1-B2`, whose `Sh(a°)` are the `closedAssoc` of
   `Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace`), collect the consecutive `Sh`-images
   (`Functor.map_comp`), and compare the three collected 2-cells by part 3.

This module has no `sorry`; `#print axioms` shows `sorryAx` through `gammaLower_cocycle_weak` only (`lem_shadow_rearrangement_cocycle_lower_weak`,
the weak lower cocycle, open until its proof re-lands), besides `propext`, `Classical.choice`, `Quot.sound`.

## Sides and classes

This is the lower side (`thetaLower`); the upper hexagon is the mirror. The quasistrict original keeps its binder, name and proof in
`Cattrace.Paper.ShadowEitherSideAssoc`; this twin lives under `Weak/` with the suffix `_weak` (BRIEF_TWINPREP_1113 rule 3).

Conventions as in `ShadowIsomorphism`: composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β`
is `α ; β`); `α_` is the associator `a°` of `B` for `⊙`; all composites of 1-cells are right-bracketed.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- **The hexagon axiom for `θ` over the weak class** (DAG node `lem_shadow_either_side_assoc_lower_weak`, the weak twin of
`lem_shadow_either_side_assoc_lower`; Campbell–Ponto, proof of
Proposition 6.11, lines 1109-1111, Figure `fig:shadow_isomorphism_assoc`, PDF 6.14): for `M : R → S`,
`N : S → P`, `Q : P → R`,
`θ_{M⊙N,Q} ; Sh_P(a°⁻¹_{Q,M,N}) = Sh_R(a°_{M,N,Q}) ; θ_{M,N⊙Q} ; Sh_S(a°_{N,Q,M}) ; θ_{N,Q⊙M}`
as 2-cells `Sh_R((M ⊙ N) ⊙ Q) ⇒ Sh_P((Q ⊙ M) ⊙ N)`: axiom (i) of Definition 2.12 in the shape of the field
`Cattrace.ShadowStructure.θ_hexagon`.

**Proof** (the node's six steps, Figure 6.14; details in the module docstring). Both sides are the boundary of
the figure, whose twelve nodes `Z2, Z3, Y3, X5, A1, A2, A3, B1, B2, B3, C1, C2` are the shadows of `M N Q` with
the triangles `T_S`, `T_P`, `T_R` inserted at the places shown; the left column `Z2 → Z3 → Y3 → X5` is
`θ_{M,N⊙Q}`, the bottom row `X5 → A1 → A2 → A3` is `θ_{N,Q⊙M}`, and `Z2 → C2 → B3 → A3` is `θ_{M⊙N,Q}`. The figure
is tiled by: three interchange squares `Z2-Z3-C1-C2`, `Y3-X5-A1-B1`, `B2-B3-A3-A2` (two insertions or removals of
triangles on disjoint factors commute, `whisker_exchange`, under `Sh`); three naturality squares of `γ`,
`Z3-Y3-B1-C1` (naturality in the second variable at `N ◁ (l°⁻¹ ; (△_P ▷ Q))`, `gammaLower_natural_right`),
`C2-C1-B2-B3` (in the first variable at `M ◁ (l°⁻¹ ; (△_S ▷ N))`, `gammaLower_natural_left`), `B1-B2-A2-A1` (in the
second variable at `Q ◁ ((△_R⁻¹ ▷ M) ; l°_M)`, `gammaLower_natural_right`); and the triangle of three `γ`'s
`C1-B1-B2`, the cocycle identity `γ_{M⊙(T_S⊙N),Q} = Sh(a°) ; γ_{M,N⊙(T_P⊙Q)} ; Sh(a°) ; γ_{N,Q⊙(T_R⊙M)} ; Sh(a°)`
(`lem_shadow_rearrangement_cocycle_lower_weak`, `gammaLower_cocycle_weak`). Composing the seven regions gives the boundary; the associators `Sh(a°)`
suppressed by the figure are fixed rebracketings, equal to those of the statement by the coherence of `B` and
the naturality of `a°` in the inserted and removed triangles. ∎

**Source.** Campbell–Ponto, proof of Proposition 6.11, `iterated_traces.tex` line 1111, Figure 6.14; DAG node
`lem_shadow_either_side_assoc_lower_weak`, the weak twin of `lem_shadow_either_side_assoc_lower` (`Cattrace.Paper.ShadowEitherSideAssoc`,
`thetaLower_hexagon`, PROVED). **Proof.** The original's proof carries over VERBATIM: its only inputs are Mathlib's
bicategory lemmas, `thetaLower_hom`, `gammaLower_natural_left/right` (`ShadowRearrangementNatural`, generalized in S14's set) and the cocycle,
here `gammaLower_cocycle_weak` (node `lem_shadow_rearrangement_cocycle_lower_weak`, module `Cattrace.Bicategory.Monoidal.Weak.ShadowRearrangementCocycle`,
G2 hand s410; `sorryAx` through it until its proof re-lands). Re-landed proofs-only 2026-11-14 over the statement-only variant (landing
20261114T051156-G2-780739; design CANONICAL_FORMS.md v3.4, md5 aab8048ce7f141db0ef645c1451a1a36). -/
theorem thetaLower_hexagon_weak (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R) :
    (thetaLower dR dP (M ≫ N) Q).hom ≫ (shadowFunctor dP).map (α_ Q M N).inv =
      (shadowFunctor dR).map (α_ M N Q).hom ≫ (thetaLower dR dS M (N ≫ Q)).hom ≫
        (shadowFunctor dS).map (α_ N Q M).hom ≫ (thetaLower dS dP N (Q ≫ M)).hom := by
  -- Inserting a triangle and removing it again is the identity, and conversely.
  have cS : ((λ_ N).inv ≫ dS.triangle.hom ▷ N) ≫ (dS.triangle.inv ▷ N ≫ (λ_ N).hom) = 𝟙 N := by
    rw [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]
  have cP : ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q) ≫ (dP.triangle.inv ▷ Q ≫ (λ_ Q).hom) = 𝟙 Q := by
    rw [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]
  have cR : ((λ_ M).inv ≫ dR.triangle.hom ▷ M) ≫ (dR.triangle.inv ▷ M ≫ (λ_ M).hom) = 𝟙 M := by
    rw [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]
  have cP' : (dP.triangle.inv ▷ Q ≫ (λ_ Q).hom) ≫ ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q) =
      𝟙 (dP.T ≫ Q) := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight]
  have cR' : (dR.triangle.inv ▷ M ≫ (λ_ M).hom) ≫ ((λ_ M).inv ≫ dR.triangle.hom ▷ M) =
      𝟙 (dR.T ≫ M) := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight]
  -- A triangle inserted before a composite `N ⊙ Q` is one inserted before `N`, then `a°`; a triangle
  -- removed before `M ⊙ N` is `a°⁻¹`, then one removed before `M` (naturality of `a°`, `l°_{f ⊙ g}`).
  have insS : ((λ_ N).inv ≫ dS.triangle.hom ▷ N) ▷ Q ≫ (α_ dS.T N Q).hom =
      (λ_ (N ≫ Q)).inv ≫ dS.triangle.hom ▷ (N ≫ Q) := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left, leftUnitor_comp_inv,
      Category.assoc]
  have insP : ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q) ▷ M ≫ (α_ dP.T Q M).hom =
      (λ_ (Q ≫ M)).inv ≫ dP.triangle.hom ▷ (Q ≫ M) := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left, leftUnitor_comp_inv,
      Category.assoc]
  have remR : (α_ dR.T M N).hom ≫ (dR.triangle.inv ▷ (M ≫ N) ≫ (λ_ (M ≫ N)).hom) =
      (dR.triangle.inv ▷ M ≫ (λ_ M).hom) ▷ N := by
    rw [leftUnitor_comp, ← Category.assoc, ← associator_naturality_left, Category.assoc,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight]
  -- Region `C2-C1-B2-B3`: `γ_{M⊙N,Q}` through `γ_{M⊙(T_S⊙N),Q}` (naturality in the first variable at the
  -- insertion of `T_S` after `M`; the removal on the right is the figure's arrow `B2 → B3`).
  have nL : (gammaLower dR dP (M ≫ N) Q).hom =
      (shadowFunctor dR).map ((M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ▷ (dP.T ≫ Q)) ≫
        (gammaLower dR dP (M ≫ (dS.T ≫ N)) Q).hom ≫
        (shadowFunctor dP).map (Q ◁ (dR.T ◁ (M ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom)))) := by
    rw [← Category.assoc, gammaLower_natural_left, Category.assoc, ← Functor.map_comp,
      ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, cS, whiskerLeft_id, whiskerLeft_id,
      whiskerLeft_id, Functor.map_id, Category.comp_id]
  -- Region `Z3-Y3-B1-C1`: `γ_{M,N⊙Q}` through `γ_{M,N⊙(T_P⊙Q)}` (naturality in the second variable at the
  -- insertion of `T_P` after `N`).
  have nR₁ : (gammaLower dR dS M (N ≫ Q)).hom =
      (shadowFunctor dR).map (M ◁ (dS.T ◁ (N ◁ ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q)))) ≫
        (gammaLower dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
        (shadowFunctor dS).map ((N ◁ (dP.triangle.inv ▷ Q ≫ (λ_ Q).hom)) ▷ (dR.T ≫ M)) := by
    rw [← Category.assoc, gammaLower_natural_right, Category.assoc, ← Functor.map_comp,
      ← comp_whiskerRight, ← whiskerLeft_comp, cP, whiskerLeft_id, id_whiskerRight, Functor.map_id,
      Category.comp_id]
  -- Region `B1-B2-A2-A1`: `γ_{N,Q⊙M}` through `γ_{N,Q⊙(T_R⊙M)}` (naturality in the second variable at the
  -- insertion of `T_R` after `Q`).
  have nR₂ : (gammaLower dS dP N (Q ≫ M)).hom =
      (shadowFunctor dS).map (N ◁ (dP.T ◁ (Q ◁ ((λ_ M).inv ≫ dR.triangle.hom ▷ M)))) ≫
        (gammaLower dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
        (shadowFunctor dP).map ((Q ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) ▷ (dS.T ≫ N)) := by
    rw [← Category.assoc, gammaLower_natural_right, Category.assoc, ← Functor.map_comp,
      ← comp_whiskerRight, ← whiskerLeft_comp, cR, whiskerLeft_id, id_whiskerRight, Functor.map_id,
      Category.comp_id]
  -- Region `Z2-Z3-C1-C2` (interchange of the insertions of `T_P` after `N` and of `T_S` after `M`), with
  -- the rebracketings of `Sh_R`: the 2-cell inside `Sh_R` on both sides.
  have eR : (M ≫ N) ◁ ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q) ≫
      (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ▷ (dP.T ≫ Q) ≫
      (α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom ≫ M ◁ (α_ dS.T N (dP.T ≫ Q)).hom =
    (α_ M N Q).hom ≫ M ◁ ((λ_ (N ≫ Q)).inv ≫ dS.triangle.hom ▷ (N ≫ Q)) ≫
      M ◁ (dS.T ◁ (N ◁ ((λ_ Q).inv ≫ dP.triangle.hom ▷ Q))) := by
    rw [whisker_exchange_assoc, associator_naturality_right_assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, associator_naturality_right,
      ← Category.assoc, insS]
  -- Region `Y3-X5-A1-B1` (interchange of the removal of `T_R` before `M` and the removal of `T_P` before
  -- `Q`), with the rebracketings of `Sh_S`: the 2-cell inside `Sh_S` on both sides.
  have eS : (α_ N (dP.T ≫ Q) (dR.T ≫ M)).hom ≫ N ◁ (α_ dP.T Q (dR.T ≫ M)).hom =
    (N ◁ (dP.triangle.inv ▷ Q ≫ (λ_ Q).hom)) ▷ (dR.T ≫ M) ≫
      (N ≫ Q) ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom) ≫ (α_ N Q M).hom ≫
      N ◁ ((λ_ (Q ≫ M)).inv ≫ dP.triangle.hom ▷ (Q ≫ M)) ≫
      N ◁ (dP.T ◁ (Q ◁ ((λ_ M).inv ≫ dR.triangle.hom ▷ M))) := by
    rw [← whisker_exchange_assoc, associator_naturality_middle_assoc, associator_naturality_right_assoc,
      ← insP, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, cP', id_whiskerRight, Category.id_comp,
      associator_naturality_right_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, cR', whiskerLeft_id,
      whiskerLeft_id, Category.comp_id]
  -- Region `B2-B3-A3-A2` (interchange of the removals of `T_S` after `M` and of `T_R` before `M`), with
  -- the rebracketings of `Sh_P`: the 2-cell inside `Sh_P` on both sides.
  have eP : (α_ Q (dR.T ≫ M) (dS.T ≫ N)).hom ≫ Q ◁ (α_ dR.T M (dS.T ≫ N)).hom ≫
      Q ◁ (dR.T ◁ (M ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom))) ≫
      Q ◁ (dR.triangle.inv ▷ (M ≫ N) ≫ (λ_ (M ≫ N)).hom) ≫ (α_ Q M N).inv =
    (Q ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) ▷ (dS.T ≫ N) ≫
      (Q ≫ M) ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom) := by
    rw [← whisker_exchange, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      ← associator_naturality_right, Category.assoc, remR, whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc, ← associator_naturality_middle_assoc, Iso.hom_inv_id,
      Category.comp_id]
  -- Assembly: unfold the three `θ`, move the three `γ` to the arguments of the cocycle (regions
  -- `C2-C1-B2-B3`, `Z3-Y3-B1-C1`, `B1-B2-A2-A1`), apply the cocycle (region `C1-B1-B2`), collect the 2-cells
  -- inside each `Sh`, and compare them by the three interchange regions.
  simp only [thetaLower_hom]
  rw [nL, gammaLower_cocycle_weak, nR₁, nR₂]
  simp only [closedAssoc, Functor.mapIso_hom, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp]
  rw [eR, eS, eP]

end ShadowDatum

end Cattrace
