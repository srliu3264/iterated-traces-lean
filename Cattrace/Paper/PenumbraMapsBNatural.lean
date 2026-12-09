import Cattrace.Paper.Penumbra
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# Naturality of the six structure maps of the penumbra of Theorem 6.18

DAG node `lem_penumbra_maps_B_natural`. Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, Definition 5.1 (`literature/iterated_traces-src/iterated_traces.tex` line 780: the structure maps
of a penumbra are "natural maps") and the proof of Theorem 6.18 (lines 1262-1264, "The maps are defined in
Figure `fig:penumbra_maps_B`", PDF Figure 6.26 (E)-(J), p. 26), which asserts without proof that the maps of
that figure make the four functors of `Cattrace.Paper.PenumbraFunctorsB` a penumbra; naturality is part of
that claim. For a symmetric monoidal bicategory `B` with 2-dualizability data `data A : TwoDualizableData A`
for every 0-cell `A`, the six binary maps `λ_dsh, κ_dsh, λ_esh, κ_csh, λ_sh, κ_sh` of
`Cattrace.Paper.PenumbraMapsB` (`PenumbraMapsB.lambda_dsh data`, ...) between the functors `⟨−⟩ = sh`,
`⟨⟨−⟩⟩ = dsh`, `⟨⟨−⟩ = csh`, `⟨−⟩⟩ = esh : B(A, A) ⥤ B(I, I)` are natural in both arguments.

## The statements

The node states naturality in the pair `(M, N)`: for 2-cells `f : M ⇒ M'`, `g : N ⇒ N'` of `B(A, A)`,
`(⟨⟨f⟩⟩ ⊙ ⟨⟨g⟩) ; λ_dsh(M', N') = λ_dsh(M, N) ; ⟨⟨f ⊙ g⟩⟩`, and likewise for the other five maps. Here they are
stated one variable at a time, in exactly the shape of the twelve naturality fields of `Cattrace.Penumbra`
(`lambda_dsh_natural_left`, `lambda_dsh_natural_right`, ..., `kappa_sh_natural_right`) for
`T := (unitObj B ⟶ unitObj B)` with its monoidal structure by horizontal composition (the scoped instance
`Cattrace.EndMonoidal.endMonoidalCategory`, `⊗ := ≫`, whiskerings those of `B`), the functors
`PenumbraFunctorsB.sh data`, ... and the maps `PenumbraMapsB.lambda_dsh data`, ...; they are named after
the fields, so that the `Penumbra` structure of Theorem 6.18 (`thm_monoidal_to_umbra`) takes each as a
field in one application. The node's joint form follows from the two one-variable forms by functoriality:
`⟨⟨f⟩⟩ ⊙ ⟨⟨g⟩ = (⟨⟨f⟩⟩ ▷ ⟨⟨N⟩) ; (⟨⟨M'⟩⟩ ◁ ⟨⟨g⟩)` and `f ⊙ g = (f ▷ N) ; (M' ◁ g)` (the node's step 1 and Lemma B),
so the joint square is the left square at `(f, N)` followed by the right square at `(M', g)`; conversely
the one-variable forms are the joint form at `g = 𝟙 N`, resp. `f = 𝟙 M`. The twelve proofs are given
below: each is the lemma for one 0-cell `d : TwoDualizableData A` of the section `TwoDualizableData`, applied to
`data A` (the two statements agree by definition of the monoidal structure on `B(I, I)`); each docstring carries
the node's proof of its map, specialized to one variable.

## Typing

The whiskerings of `T` are written by name, `MonoidalCategoryStruct.whiskerRight`,
`MonoidalCategoryStruct.whiskerLeft`, which is how the abstract fields of `Cattrace.Penumbra` elaborate, and
the whiskerings of `B` inside the functor arguments as `Bicategory.whiskerRight f N`,
`Bicategory.whiskerLeft M g`: with the scoped instance active on every `X ⟶ X`, the notations `◁`, `▷`
would be ambiguous on 2-cells of `B` (`Cattrace.Paper.Penumbra`, Design). Under that instance
`MonoidalCategoryStruct.whiskerRight η h` is `Bicategory.whiskerRight η h` and `tensorObj f g` is `f ≫ g`
by definition (`Cattrace.EndMonoidal.whiskerRight_def`, `tensorObj_def`), so each statement reads, as a
statement about 2-cells of `B(I, I)`, exactly as the node writes it.

## The proofs (the node's steps 2-17)

Every 1-cell is a word `X_1 ⊙ ... ⊙ X_n` of 1-cells of `B`, bracketed from the right as in `PenumbraMapsB`;
a 2-cell on a block of consecutive factors acts by whiskering with the identities of the other factors (the
node's `α̂`), and any two bracketings differ by associators, natural in every argument, so equations
between composites of such 2-cells may be proved for one bracketing (step 2; in Lean `⊗≫` and the
`bicategory` tactic). Three lemmas: (A) 2-cells on disjoint blocks commute (the interchange law
`whisker_exchange`, step 3); (B) 2-cells on one block compose, and `(α ⊙ β)^ = α̂ ; β̂` (functoriality of
whiskering, step 4); (C) a family natural in `M` stays natural when acting on a block (step 5), with the
inverse of a natural isomorphism natural. The natural families: (a) the unitors of `B` (step 6); (b) the
merging `φ_{M,N} = χ⁻¹ ; (1 ⊗ l_U) : X_M ⊙ X_N ⇒ X_{M ⊙ N}` along the unit strand, natural in `(M, N)` by
`lem_tensorator_natural` and the functoriality of `⊗` on 2-cells (steps 7-8); (d) the pseudonaturality
2-cells of the braiding, `β_M = b_{(U,M)}⁻¹ : b' ⊙ X_M ⇒ Y_M ⊙ b'` natural in `M` and `b_{(N,U)} : X_N ⊙ b ⇒ b ⊙ Y_N`
natural in `N` (`lem_braiding_naturality_2cell_natural`, step 9); (e) `P_C`, `C_E`, the syllepsis `ν` and
its inverse, and the unitors of the fixed 1-cells `b, b', E` are fixed 2-cells on blocks disjoint from
those carrying `f` and `g` (step 10). Each map's proof moves the 2-cell carrying `f` (or `g`) to the right
through the map's composite, one 2-cell at a time, by (A) for the fixed 2-cells and by (C) for the natural
families, and reads off the target functor's action (steps 11-16). The one-variable statements take `g = 𝟙 N`
(left) or `f = 𝟙 M` (right), so only one 2-cell moves.

Notation of `PenumbraMapsB`: `U := 𝟙 A*`, `X_M := M ⊗ₘ 𝟙 A*`, `Y_M := 𝟙 A* ⊗ₘ M`, `b := braid A A*`,
`b' := braid A* A`, `1 := 𝟙 (A ⊗ A*)`, `1' := 𝟙 (A* ⊗ A)`; `P_C = coevCounit`, `C_E = evUnit`;
`φ = tensorRightMerge`. Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section MergeNaturality

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- Naturality of the merging `φ_{x,y} = tensorRightMerge x y Z : X_x ⊙ X_y ⇒ X_{x ⊙ y}` in its first
argument (the node's family (b), direct form, first variable): `((η ⊗ 1) ▷ X_y) ; φ_{x',y} = φ_{x,y} ; ((η ▷ y) ⊗ 1)`.
**Proof.** Unfold `φ = χ⁻¹ ; ⊗(1, l_U)`; the inverse tensorator is natural in its first argument
(`Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`, the landed form of `lem_tensorator_natural`); then both
sides are `χ⁻¹` followed by `⊗` of one 2-cell of `B × B` (`map₂_comp`), and the two 2-cells agree
componentwise: `(η ▷ y) ; 𝟙 = 𝟙 ; (η ▷ y)` and `(𝟙 ▷ 𝟙 Z) ; l_U = l_U ; 𝟙` (`Prod.ext`, `simp`). -/
theorem tensorRightMerge_natural_left {X Y W : B} {x x' : X ⟶ Y} (η : x ⟶ x') (y : Y ⟶ W) (Z : B) :
    (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z)) ▷ (y ⊗ₘ 𝟙 Z) ≫ tensorRightMerge x' y Z =
      tensorRightMerge x y Z ≫ (tensorFun B).map₂ ((η ▷ y) ×ₘ 𝟙 (𝟙 Z)) := by
  unfold tensorRightMerge
  rw [← Category.assoc, Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv, Category.assoc,
    Category.assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  congr 1
  apply Prod.ext <;> simp

/-- Naturality of the merging `φ` in its second argument: `(X_x ◁ (η ⊗ 1)) ; φ_{x,y'} = φ_{x,y} ; ((x ◁ η) ⊗ 1)`.
**Proof.** As `tensorRightMerge_natural_left`, with the naturality of the inverse tensorator in its second
argument (`Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv`) and `(𝟙 Z ◁ 𝟙) ; l_U = l_U ; 𝟙`. -/
theorem tensorRightMerge_natural_right {X Y W : B} (x : X ⟶ Y) {y y' : Y ⟶ W} (η : y ⟶ y') (Z : B) :
    (x ⊗ₘ 𝟙 Z) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z)) ≫ tensorRightMerge x y' Z =
      tensorRightMerge x y Z ≫ (tensorFun B).map₂ ((x ◁ η) ×ₘ 𝟙 (𝟙 Z)) := by
  unfold tensorRightMerge
  rw [← Category.assoc, Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv, Category.assoc,
    Category.assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  congr 1
  apply Prod.ext <;> simp

/-- Naturality of the splitting `φ⁻¹_{x,y} = (tensorRightComp x y Z).inv` in its first argument (the node's
family (b), inverse form): `((η ▷ y) ⊗ 1) ; φ⁻¹_{x',y} = φ⁻¹_{x,y} ; ((η ⊗ 1) ▷ X_y)`.
**Proof.** `tensorRightMerge_natural_left` composed with `φ⁻¹` on both sides (`Iso.comp_inv_eq`,
`Iso.inv_hom_id_assoc`; `tensorRightMerge = (tensorRightComp _ _ _).hom` by `rfl`). -/
theorem tensorRightComp_inv_natural_left {X Y W : B} {x x' : X ⟶ Y} (η : x ⟶ x') (y : Y ⟶ W) (Z : B) :
    (tensorFun B).map₂ ((η ▷ y) ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorRightComp x' y Z).inv =
      (tensorRightComp x y Z).inv ≫ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z)) ▷ (y ⊗ₘ 𝟙 Z) := by
  rw [Iso.comp_inv_eq, Category.assoc, ← tensorRightMerge_eq_tensorRightComp_hom,
    tensorRightMerge_natural_left, tensorRightMerge_eq_tensorRightComp_hom, Iso.inv_hom_id_assoc]

/-- Naturality of the splitting `φ⁻¹` in its second argument:
`((x ◁ η) ⊗ 1) ; φ⁻¹_{x,y'} = φ⁻¹_{x,y} ; (X_x ◁ (η ⊗ 1))`. **Proof.** As the left version, from
`tensorRightMerge_natural_right`. -/
theorem tensorRightComp_inv_natural_right {X Y W : B} (x : X ⟶ Y) {y y' : Y ⟶ W} (η : y ⟶ y') (Z : B) :
    (tensorFun B).map₂ ((x ◁ η) ×ₘ 𝟙 (𝟙 Z)) ≫ (tensorRightComp x y' Z).inv =
      (tensorRightComp x y Z).inv ≫ (x ⊗ₘ 𝟙 Z) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z)) := by
  rw [Iso.comp_inv_eq, Category.assoc, ← tensorRightMerge_eq_tensorRightComp_hom,
    tensorRightMerge_natural_right, tensorRightMerge_eq_tensorRightComp_hom, Iso.inv_hom_id_assoc]

end MergeNaturality

/-! ### The twelve naturalities for one 0-cell

For `d : TwoDualizableData A`, with the whiskerings of `B(I, I)` written as the bicategory's (no monoidal
instance in scope here, so `◁`, `▷` are unambiguous). Each proof unfolds the map and the functors to explicit
words (`dsimp only` with the `rfl` lemmas of `PenumbraFunctorsB` and `PenumbraMapsB`) and then moves the 2-cell
carrying `f` (or `g`) through the composite: `whisker_exchange` with its 1-cells pinned for Lemma A, the
naturality lemmas above for `φ`, `braidNat_natural`/`braidNat_natural_inv` for the braiding's 2-cells; the
`bicategory` tactic supplies the structural isomorphisms between the forms (the node's step 2). -/

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- Naturality of `λ_dsh` in its first argument (node step 11 with `g = 𝟙 N`): `F = f ⊗ 1` on `X_M` passes `P_C` (Lemma A, `whisker_exchange`), then the merge `φ` (`tensorRightMerge_natural_left`), and lands as `⟨⟨f ▷ N⟩⟩`. -/
theorem lambdaDsh_natural_left {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    d.dsh.map f ▷ d.csh.obj N ≫ d.lambdaDsh M' N = d.lambdaDsh M N ≫ d.dsh.map (f ▷ N) := by
  dsimp only [lambdaDsh, dsh_map, dsh_obj, csh_obj]
  calc _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ ((d.coevDual ≫ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ ((M' ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M' N d.dual) ▷ d.coevDual)) := by
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ (((((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ (N ⊗ₘ 𝟙 d.dual)) ≫ (tensorRightMerge M' N d.dual)) ▷ d.coevDual)) := by
        rw [← whisker_exchange (f := (M ⊗ₘ 𝟙 d.dual)) (g := (M' ⊗ₘ 𝟙 d.dual)) ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))]
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N d.dual ≫ (tensorFun B).map₂ ((f ▷ N) ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual)) := by
        rw [tensorRightMerge_natural_left]
    _ = _ := by
        bicategory


/-- Naturality of `λ_dsh` in its second argument (node step 11 with `f = 𝟙 M`): `G = g ⊗ 1` on `X_N` passes `P_C` (Lemma A), then the merge `φ` (`tensorRightMerge_natural_right`), and lands as `⟨⟨M ◁ g⟩⟩`. -/
theorem lambdaDsh_natural_right (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    d.dsh.obj M ◁ d.csh.map g ≫ d.lambdaDsh M N' = d.lambdaDsh M N ≫ d.dsh.map (M ◁ g) := by
  dsimp only [lambdaDsh, dsh_obj, csh_map, dsh_map]
  calc _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((d.coevDual ≫ d.coev) ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual)) ≫ ((d.coevCounit) ▷ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N' d.dual) ▷ d.coevDual)) := by
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((((M ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual)))) ≫ (tensorRightMerge M N' d.dual)) ▷ d.coevDual)) := by
        rw [whisker_exchange (f := (d.coevDual ≫ d.coev)) (g := 𝟙 (A ⊗ d.dual)) (d.coevCounit) (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual)]
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N d.dual ≫ (tensorFun B).map₂ ((M ◁ g) ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual)) := by
        rw [tensorRightMerge_natural_right]
    _ = _ := by
        bicategory


/-- Naturality of `λ_sh` in its first argument (node step 12 with `g = 𝟙 N`): as for `λ_dsh`, with the prefix `C` and the suffix `b ⊙ E`. -/
theorem lambdaSh_natural_left {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    d.csh.map f ▷ d.sh.obj N ≫ d.lambdaSh M' N = d.lambdaSh M N ≫ d.sh.map (f ▷ N) := by
  dsimp only [lambdaSh, csh_map, sh_obj, sh_map]
  calc _ = 𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.coev ◁ ((((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ ((d.coevDual ≫ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ≫ ((M' ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.coev ◁ ((tensorRightMerge M' N d.dual) ▷ (braid A d.dual ≫ d.ev)) := by
        bicategory
    _ = 𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.coev ◁ (((((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ (N ⊗ₘ 𝟙 d.dual)) ≫ (tensorRightMerge M' N d.dual)) ▷ (braid A d.dual ≫ d.ev)) := by
        rw [← whisker_exchange (f := (M ⊗ₘ 𝟙 d.dual)) (g := (M' ⊗ₘ 𝟙 d.dual)) ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))]
        bicategory
    _ = 𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.coev ◁ ((tensorRightMerge M N d.dual ≫ (tensorFun B).map₂ ((f ▷ N) ×ₘ 𝟙 (𝟙 d.dual))) ▷ (braid A d.dual ≫ d.ev)) := by
        rw [tensorRightMerge_natural_left]
    _ = _ := by
        bicategory


/-- Naturality of `λ_sh` in its second argument (node step 12 with `f = 𝟙 M`). -/
theorem lambdaSh_natural_right (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    d.csh.obj M ◁ d.sh.map g ≫ d.lambdaSh M N' = d.lambdaSh M N ≫ d.sh.map (M ◁ g) := by
  dsimp only [lambdaSh, csh_obj, sh_map]
  calc _ = 𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((d.coevDual ≫ d.coev) ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ (braid A d.dual ≫ d.ev))) ≫ ((d.coevCounit) ▷ ((N' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.coev ◁ ((tensorRightMerge M N' d.dual) ▷ (braid A d.dual ≫ d.ev)) := by
        bicategory
    _ = 𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.coev ◁ ((((M ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual)))) ≫ (tensorRightMerge M N' d.dual)) ▷ (braid A d.dual ≫ d.ev)) := by
        rw [whisker_exchange (f := (d.coevDual ≫ d.coev)) (g := 𝟙 (A ⊗ d.dual)) (d.coevCounit) (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ (braid A d.dual ≫ d.ev))]
        bicategory
    _ = 𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.coev ◁ ((tensorRightMerge M N d.dual ≫ (tensorFun B).map₂ ((M ◁ g) ×ₘ 𝟙 (𝟙 d.dual))) ▷ (braid A d.dual ≫ d.ev)) := by
        rw [tensorRightMerge_natural_right]
    _ = _ := by
        bicategory


/-- Naturality of `λ_esh` in its first argument (node step 13 with `g = 𝟙 N`): `F` passes `P_C` (Lemma A), the merge (`tensorRightMerge_natural_left`), the braiding 2-cell `β` (`braidNat_natural_inv`, becoming `1 ⊗ (f ▷ N)` on `Y_{M ⊙ N}`) and the syllepsis (Lemma A), landing as `⟨f ▷ N⟩⟩`. -/
theorem lambdaEsh_natural_left {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    d.dsh.map f ▷ d.sh.obj N ≫ d.lambdaEsh M' N = d.lambdaEsh M N ≫ d.esh.map (f ▷ N) := by
  dsimp only [lambdaEsh, dsh_map, sh_obj, esh_map]
  calc _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ ((d.coevDual ≫ d.coev) ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ≫ ((M' ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M' N d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) (M' ≫ N)).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (M' ≫ N)) ◁ (((syllepsis d.dual A).hom) ▷ d.ev)) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (M' ≫ N)) ≫ d.ev)) := by
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ (((((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ (N ⊗ₘ 𝟙 d.dual)) ≫ (tensorRightMerge M' N d.dual)) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) (M' ≫ N)).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (M' ≫ N)) ◁ (((syllepsis d.dual A).hom) ▷ d.ev)) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (M' ≫ N)) ≫ d.ev)) := by
        rw [← whisker_exchange (f := (M ⊗ₘ 𝟙 d.dual)) (g := (M' ⊗ₘ 𝟙 d.dual)) ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))]
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braid d.dual A ◁ ((tensorFun B).map₂ ((f ▷ N) ×ₘ 𝟙 (𝟙 d.dual)))) ≫ ((braidNat (𝟙 d.dual) (M' ≫ N)).inv)) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (M' ≫ N)) ◁ (((syllepsis d.dual A).hom) ▷ d.ev)) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (M' ≫ N)) ≫ d.ev)) := by
        rw [tensorRightMerge_natural_left]
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) (M ≫ N)).inv ≫ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (f ▷ N))) ▷ braid d.dual A) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (M' ≫ N)) ◁ (((syllepsis d.dual A).hom) ▷ d.ev)) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (M' ≫ N)) ≫ d.ev)) := by
        rw [braidNat_natural_inv]
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) (M ≫ N)).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (f ▷ N))) ▷ ((braid d.dual A ≫ braid A d.dual) ≫ d.ev)) ≫ ((𝟙 d.dual ⊗ₘ (M' ≫ N)) ◁ (((syllepsis d.dual A).hom) ▷ d.ev))) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (M' ≫ N)) ≫ d.ev)) := by
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) (M ≫ N)).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (M ≫ N)) ◁ (((syllepsis d.dual A).hom) ▷ d.ev)) ⊗≫
        d.evDual ◁ (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (f ▷ N))) ▷ d.ev) := by
        rw [← whisker_exchange (f := (𝟙 d.dual ⊗ₘ (M ≫ N))) (g := (𝟙 d.dual ⊗ₘ (M' ≫ N))) ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (f ▷ N))) (((syllepsis d.dual A).hom) ▷ d.ev)]
        bicategory
    _ = _ := by
        bicategory


/-- Naturality of `λ_esh` in its second argument (node step 13 with `f = 𝟙 M`): `G` passes `P_C`, the merge, `β` (becoming `1 ⊗ (M ◁ g)`) and the syllepsis, landing as `⟨M ◁ g⟩⟩`. -/
theorem lambdaEsh_natural_right (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    d.dsh.obj M ◁ d.sh.map g ≫ d.lambdaEsh M N' = d.lambdaEsh M N ≫ d.esh.map (M ◁ g) := by
  dsimp only [lambdaEsh, dsh_obj, sh_map, esh_map]
  calc _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((d.coevDual ≫ d.coev) ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ (braid A d.dual ≫ d.ev))) ≫ ((d.coevCounit) ▷ ((N' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N' d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) (M ≫ N')).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (M ≫ N')) ◁ (((syllepsis d.dual A).hom) ▷ d.ev)) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (M ≫ N')) ≫ d.ev)) := by
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((((M ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual)))) ≫ (tensorRightMerge M N' d.dual)) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) (M ≫ N')).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (M ≫ N')) ◁ (((syllepsis d.dual A).hom) ▷ d.ev)) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (M ≫ N')) ≫ d.ev)) := by
        rw [whisker_exchange (f := (d.coevDual ≫ d.coev)) (g := 𝟙 (A ⊗ d.dual)) (d.coevCounit) (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ (braid A d.dual ≫ d.ev))]
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braid d.dual A ◁ ((tensorFun B).map₂ ((M ◁ g) ×ₘ 𝟙 (𝟙 d.dual)))) ≫ ((braidNat (𝟙 d.dual) (M ≫ N')).inv)) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (M ≫ N')) ◁ (((syllepsis d.dual A).hom) ▷ d.ev)) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (M ≫ N')) ≫ d.ev)) := by
        rw [tensorRightMerge_natural_right]
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) (M ≫ N)).inv ≫ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (M ◁ g))) ▷ braid d.dual A) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (M ≫ N')) ◁ (((syllepsis d.dual A).hom) ▷ d.ev)) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (M ≫ N')) ≫ d.ev)) := by
        rw [braidNat_natural_inv]
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) (M ≫ N)).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (M ◁ g))) ▷ ((braid d.dual A ≫ braid A d.dual) ≫ d.ev)) ≫ ((𝟙 d.dual ⊗ₘ (M ≫ N')) ◁ (((syllepsis d.dual A).hom) ▷ d.ev))) ⊗≫
        𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (M ≫ N')) ≫ d.ev)) := by
        bicategory
    _ = 𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ (d.coev ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((d.coevCounit) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ((tensorRightMerge M N d.dual) ▷ (braid A d.dual ≫ d.ev))) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) (M ≫ N)).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ (M ≫ N)) ◁ (((syllepsis d.dual A).hom) ▷ d.ev)) ⊗≫
        d.evDual ◁ (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (M ◁ g))) ▷ d.ev) := by
        rw [← whisker_exchange (f := (𝟙 d.dual ⊗ₘ (M ≫ N))) (g := (𝟙 d.dual ⊗ₘ (M ≫ N'))) ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (M ◁ g))) (((syllepsis d.dual A).hom) ▷ d.ev)]
        bicategory
    _ = _ := by
        bicategory


/-- Naturality of `κ_dsh` in its first argument (node step 14 with `g = 𝟙 N`), from the right-hand side: `⟨⟨f ▷ N⟩⟩` passes the splitting `φ⁻¹` (`tensorRightComp_inv_natural_left`, becoming `F` on `X_M`), the braiding 2-cell `β` (`braidNat_natural_inv`, becoming `1 ⊗ f` on `Y_M`) and `C_E` (Lemma A), landing as `⟨f⟩⟩ ▷ ⟨⟨N⟩⟩`. -/
theorem kappaDsh_natural_left {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    d.kappaDsh M N ≫ d.esh.map f ▷ d.dsh.obj N = d.dsh.map (f ▷ N) ≫ d.kappaDsh M' N := by
  dsimp only [kappaDsh, esh_map, dsh_obj, dsh_map, esh_obj]
  symm
  calc _ = d.evDual ◁ (braid d.dual A ◁ (((tensorFun B).map₂ ((f ▷ N) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M' N d.dual).inv) ▷ d.coevDual)) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) M').inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ M') ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        𝟙 ((d.evDual ≫ ((𝟙 d.dual ⊗ₘ M') ≫ d.ev)) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        bicategory
    _ = d.evDual ◁ (braid d.dual A ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual)) ⊗≫
        d.evDual ◁ (((braid d.dual A ◁ ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual)))) ≫ ((braidNat (𝟙 d.dual) M').inv)) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ M') ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        𝟙 ((d.evDual ≫ ((𝟙 d.dual ⊗ₘ M') ≫ d.ev)) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [tensorRightComp_inv_natural_left]
        bicategory
    _ = d.evDual ◁ (braid d.dual A ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual)) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) M).inv ≫ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ f)) ▷ braid d.dual A) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ M') ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        𝟙 ((d.evDual ≫ ((𝟙 d.dual ⊗ₘ M') ≫ d.ev)) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [braidNat_natural_inv]
    _ = d.evDual ◁ (braid d.dual A ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual)) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) M).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
        d.evDual ◁ ((((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ f)) ▷ (𝟙 (d.dual ⊗ A) ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ≫ ((𝟙 d.dual ⊗ₘ M') ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        𝟙 ((d.evDual ≫ ((𝟙 d.dual ⊗ₘ M') ≫ d.ev)) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        bicategory
    _ = d.evDual ◁ (braid d.dual A ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual)) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) M).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ M) ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        d.evDual ◁ (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ f)) ▷ ((d.ev ≫ d.evDual) ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        𝟙 ((d.evDual ≫ ((𝟙 d.dual ⊗ₘ M') ≫ d.ev)) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [← whisker_exchange (f := (𝟙 d.dual ⊗ₘ M)) (g := (𝟙 d.dual ⊗ₘ M')) ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ f)) ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))]
        bicategory
    _ = _ := by
        bicategory


/-- Naturality of `κ_dsh` in its second argument (node step 14 with `f = 𝟙 M`), from the right-hand side: `⟨⟨M ◁ g⟩⟩` passes `φ⁻¹` (becoming `G` on `X_N`), then `β` and `C_E`, which act on disjoint factors (Lemma A twice), landing as `⟨M⟩⟩ ◁ ⟨⟨g⟩⟩`. -/
theorem kappaDsh_natural_right (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    d.kappaDsh M N ≫ d.esh.obj M ◁ d.dsh.map g = d.dsh.map (M ◁ g) ≫ d.kappaDsh M N' := by
  dsimp only [kappaDsh, esh_obj, dsh_map, dsh_obj]
  symm
  calc _ = d.evDual ◁ (braid d.dual A ◁ (((tensorFun B).map₂ ((M ◁ g) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M N' d.dual).inv) ▷ d.coevDual)) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) M).inv) ▷ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ M) ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        𝟙 ((d.evDual ≫ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        bicategory
    _ = d.evDual ◁ (braid d.dual A ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual)) ⊗≫
        d.evDual ◁ (((braid d.dual A ≫ (M ⊗ₘ 𝟙 d.dual)) ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual)) ≫ (((braidNat (𝟙 d.dual) M).inv) ▷ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ M) ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        𝟙 ((d.evDual ≫ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [tensorRightComp_inv_natural_right]
        bicategory
    _ = d.evDual ◁ (braid d.dual A ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual)) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) M).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ M) ◁ ((𝟙 (d.dual ⊗ A) ◁ (braid d.dual A ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual))) ≫ ((d.evUnit) ▷ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        𝟙 ((d.evDual ≫ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [whisker_exchange (f := (braid d.dual A ≫ (M ⊗ₘ 𝟙 d.dual))) (g := ((𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A)) ((braidNat (𝟙 d.dual) M).inv) (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual)]
        bicategory
    _ = d.evDual ◁ (braid d.dual A ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual)) ⊗≫
        d.evDual ◁ (((braidNat (𝟙 d.dual) M).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ M) ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ M) ◁ ((d.ev ≫ d.evDual) ◁ (braid d.dual A ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual)))) ⊗≫
        𝟙 ((d.evDual ≫ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [whisker_exchange (f := 𝟙 (d.dual ⊗ A)) (g := (d.ev ≫ d.evDual)) (d.evUnit) (braid d.dual A ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual))]
        bicategory
    _ = _ := by
        bicategory


/-- Naturality of `κ_csh` in its first argument (node step 16 with `g = 𝟙 N`), from the right-hand side: `⟨⟨f ▷ N⟩` passes `φ⁻¹` (becoming `F` on `X_M`), then the inverse syllepsis and `C_E` on disjoint factors (Lemma A twice), landing as `⟨f⟩ ▷ ⟨⟨N⟩⟩`. -/
theorem kappaCsh_natural_left {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    d.kappaCsh M N ≫ d.sh.map f ▷ d.dsh.obj N = d.csh.map (f ▷ N) ≫ d.kappaCsh M' N := by
  dsimp only [kappaCsh, sh_map, dsh_obj, csh_map, sh_obj]
  symm
  calc _ = d.coev ◁ (((tensorFun B).map₂ ((f ▷ N) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M' N d.dual).inv) ▷ d.coevDual) ⊗≫
        d.coev ◁ ((M' ⊗ₘ 𝟙 d.dual) ◁ (((syllepsis A d.dual).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.coev ◁ ((M' ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        𝟙 ((d.coev ≫ ((M' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual) ⊗≫
        d.coev ◁ ((((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ (𝟙 (A ⊗ d.dual) ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ ((M' ⊗ₘ 𝟙 d.dual) ◁ (((syllepsis A d.dual).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        d.coev ◁ ((M' ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        𝟙 ((d.coev ≫ ((M' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [tensorRightComp_inv_natural_left]
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((syllepsis A d.dual).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.coev ◁ ((((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ (braid A d.dual ≫ (𝟙 (d.dual ⊗ A) ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ≫ ((M' ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))))) ⊗≫
        𝟙 ((d.coev ≫ ((M' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [← whisker_exchange (f := (M ⊗ₘ 𝟙 d.dual)) (g := (M' ⊗ₘ 𝟙 d.dual)) ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) (((syllepsis A d.dual).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))]
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((syllepsis A d.dual).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        d.coev ◁ (((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ (braid A d.dual ≫ ((d.ev ≫ d.evDual) ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        𝟙 ((d.coev ≫ ((M' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [← whisker_exchange (f := (M ⊗ₘ 𝟙 d.dual)) (g := (M' ⊗ₘ 𝟙 d.dual)) ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) (braid A d.dual ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))]
        bicategory
    _ = _ := by
        bicategory


/-- Naturality of `κ_csh` in its second argument (node step 16 with `f = 𝟙 M`), from the right-hand side: `⟨⟨M ◁ g⟩` passes `φ⁻¹` (becoming `G` on `X_N`), then the inverse syllepsis and `C_E` (Lemma A twice), landing as `⟨M⟩ ◁ ⟨⟨g⟩⟩`. -/
theorem kappaCsh_natural_right (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    d.kappaCsh M N ≫ d.sh.obj M ◁ d.dsh.map g = d.csh.map (M ◁ g) ≫ d.kappaCsh M N' := by
  dsimp only [kappaCsh, sh_obj, dsh_map, csh_map, dsh_obj]
  symm
  calc _ = d.coev ◁ (((tensorFun B).map₂ ((M ◁ g) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M N' d.dual).inv) ▷ d.coevDual) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((syllepsis A d.dual).inv) ▷ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 (A ⊗ d.dual) ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual)) ≫ (((syllepsis A d.dual).inv) ▷ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [tensorRightComp_inv_natural_right]
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((syllepsis A d.dual).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((𝟙 (d.dual ⊗ A) ◁ (braid d.dual A ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual))) ≫ ((d.evUnit) ▷ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))))) ⊗≫
        𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [whisker_exchange (f := 𝟙 (A ⊗ d.dual)) (g := (braid A d.dual ≫ braid d.dual A)) ((syllepsis A d.dual).inv) (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual)]
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ d.coevDual) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((syllepsis A d.dual).inv) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ (braid d.dual A ≫ ((N ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.ev ≫ d.evDual) ◁ (braid d.dual A ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual))))) ⊗≫
        𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ (braid d.dual A ≫ ((N' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) := by
        rw [whisker_exchange (f := 𝟙 (d.dual ⊗ A)) (g := (d.ev ≫ d.evDual)) (d.evUnit) (braid d.dual A ◁ (((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ d.coevDual))]
        bicategory
    _ = _ := by
        bicategory


/-- Naturality of `κ_sh` in its first argument (node step 15 with `g = 𝟙 N`): `F` on `X_M` passes `C_E` and the braiding 2-cell `b_{(N,U)}`, both on disjoint factors (Lemma A, `whisker_exchange`), and meets the splitting `φ⁻¹` (`tensorRightComp_inv_natural_left`), where it becomes `⟨f ▷ N⟩`. -/
theorem kappaSh_natural_left {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    d.kappaSh M N ≫ d.sh.map f ▷ d.esh.obj N = d.sh.map (f ▷ N) ≫ d.kappaSh M' N := by
  dsimp only [kappaSh, sh_map, esh_obj, sh_obj]
  calc _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((braidNat N (𝟙 d.dual)).hom) ▷ d.ev)) ⊗≫
        d.coev ◁ (((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ ((𝟙 d.dual ⊗ₘ N) ≫ d.ev)))) ≫ (((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ (braid A d.dual ≫ ((d.ev ≫ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ≫ d.ev))))) ⊗≫
        𝟙 ((d.coev ≫ ((M' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ ((𝟙 d.dual ⊗ₘ N) ≫ d.ev))) := by
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ (((M ⊗ₘ 𝟙 d.dual) ◁ (((braidNat N (𝟙 d.dual)).hom) ▷ d.ev)) ≫ (((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ ((braid A d.dual ≫ (𝟙 d.dual ⊗ₘ N)) ≫ d.ev))) ⊗≫
        d.coev ◁ ((M' ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ ((𝟙 d.dual ⊗ₘ N) ≫ d.ev)))) ⊗≫
        𝟙 ((d.coev ≫ ((M' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ ((𝟙 d.dual ⊗ₘ N) ≫ d.ev))) := by
        rw [whisker_exchange (f := (M ⊗ₘ 𝟙 d.dual)) (g := (M' ⊗ₘ 𝟙 d.dual)) ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) (braid A d.dual ◁ ((d.evUnit) ▷ ((𝟙 d.dual ⊗ₘ N) ≫ d.ev)))]
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv ≫ ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) ▷ (N ⊗ₘ 𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M' ⊗ₘ 𝟙 d.dual) ◁ (((braidNat N (𝟙 d.dual)).hom) ▷ d.ev)) ⊗≫
        d.coev ◁ ((M' ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ ((𝟙 d.dual ⊗ₘ N) ≫ d.ev)))) ⊗≫
        𝟙 ((d.coev ≫ ((M' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ ((𝟙 d.dual ⊗ₘ N) ≫ d.ev))) := by
        rw [whisker_exchange (f := (M ⊗ₘ 𝟙 d.dual)) (g := (M' ⊗ₘ 𝟙 d.dual)) ((tensorFun B).map₂ (f ×ₘ 𝟙 (𝟙 d.dual))) (((braidNat N (𝟙 d.dual)).hom) ▷ d.ev)]
        bicategory
    _ = _ := by
        rw [← tensorRightComp_inv_natural_left]
        bicategory


/-- Naturality of `κ_sh` in its second argument (node step 15 with `f = 𝟙 M`), from the right-hand side: `⟨M ◁ g⟩` passes `φ⁻¹` (becoming `G` on `X_N`), the braiding 2-cell `b_{(N,U)}` (`braidNat_natural`, becoming `1 ⊗ g` on `Y_N`) and `C_E` (Lemma A), landing as `⟨M⟩ ◁ ⟨g⟩⟩`. -/
theorem kappaSh_natural_right (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    d.kappaSh M N ≫ d.sh.obj M ◁ d.esh.map g = d.sh.map (M ◁ g) ≫ d.kappaSh M N' := by
  dsimp only [kappaSh, sh_obj, esh_map, sh_map, esh_obj]
  symm
  calc _ = d.coev ◁ (((tensorFun B).map₂ ((M ◁ g) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M N' d.dual).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((braidNat N' (𝟙 d.dual)).hom) ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ ((𝟙 d.dual ⊗ₘ N') ≫ d.ev)))) ⊗≫
        𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ ((𝟙 d.dual ⊗ₘ N') ≫ d.ev))) := by
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((((tensorFun B).map₂ (g ×ₘ 𝟙 (𝟙 d.dual))) ▷ braid A d.dual) ≫ ((braidNat N' (𝟙 d.dual)).hom)) ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ ((𝟙 d.dual ⊗ₘ N') ≫ d.ev)))) ⊗≫
        𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ ((𝟙 d.dual ⊗ₘ N') ≫ d.ev))) := by
        rw [tensorRightComp_inv_natural_right]
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((braidNat N (𝟙 d.dual)).hom ≫ braid A d.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ g))) ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ ((𝟙 d.dual ⊗ₘ N') ≫ d.ev)))) ⊗≫
        𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ ((𝟙 d.dual ⊗ₘ N') ≫ d.ev))) := by
        rw [braidNat_natural]
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((braidNat N (𝟙 d.dual)).hom) ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((𝟙 (d.dual ⊗ A) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ g)) ▷ d.ev)) ≫ ((d.evUnit) ▷ ((𝟙 d.dual ⊗ₘ N') ≫ d.ev))))) ⊗≫
        𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ ((𝟙 d.dual ⊗ₘ N') ≫ d.ev))) := by
        bicategory
    _ = d.coev ◁ (((tensorRightComp M N d.dual).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((braidNat N (𝟙 d.dual)).hom) ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.evUnit) ▷ ((𝟙 d.dual ⊗ₘ N) ≫ d.ev)))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((d.ev ≫ d.evDual) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ g)) ▷ d.ev)))) ⊗≫
        𝟙 ((d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (d.evDual ≫ ((𝟙 d.dual ⊗ₘ N') ≫ d.ev))) := by
        rw [whisker_exchange (f := 𝟙 (d.dual ⊗ A)) (g := (d.ev ≫ d.evDual)) (d.evUnit) (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ g)) ▷ d.ev)]
        bicategory
    _ = _ := by
        bicategory


end TwoDualizableData

end Cattrace


namespace Cattrace

namespace PenumbraFunctorsB

open scoped Cattrace.EndMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A)

/-! ### `λ_dsh` (node step 11): `⟨⟨M⟩⟩ ⊙ ⟨⟨N⟩ ⟶ ⟨⟨M ⊙ N⟩⟩`, the composite `[E1] P̂_C ; [E2] l̂ ; [E3] φ̂_{M,N}` on
`E* ⊙ b' ⊙ X_M ⊙ C* ⊙ C ⊙ X_N ⊙ C*`. -/

/-- Naturality of `λ_dsh` in its first argument (the field `lambda_dsh_natural_left`): for `f : M ⇒ M'`,
`(⟨⟨f⟩⟩ ▷ ⟨⟨N⟩) ; λ_dsh(M', N) = λ_dsh(M, N) ; ⟨⟨f ▷ N⟩⟩`.

**Proof** (node step 11 with `g = 𝟙 N`). `⟨⟨f⟩⟩ ▷ ⟨⟨N⟩` is `F̂ := f ⊗ 1_U` on factor 3 of
`W = E* ⊙ b' ⊙ X_M ⊙ C* ⊙ C ⊙ X_N ⊙ C*`. (i) `F̂` and `[E1] P̂_C` (factors 4-5) are disjoint: Lemma A.
(ii) `F̂` and `[E2] l̂_{X_N ⊙ C*}` (factors 4-6) are disjoint: Lemma A. (iii) `F̂` and `[E3] φ̂_{M',N}`
(factors 3-4): naturality of `φ` in its first argument (6(b), Lemma C),
`((f ⊗ 1_U) ⊙ 1_{X_N})^ ; φ̂_{M',N} = φ̂_{M,N} ; ((f ⊙ 1_N) ⊗ 1_U)^`. (iv) `E* ◁ b' ◁ ((f ▷ N) ⊗ 1_U) ▷ C* = ⟨⟨f ▷ N⟩⟩`
(`dsh_map`). -/
theorem lambda_dsh_natural_left {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    MonoidalCategoryStruct.whiskerRight ((PenumbraFunctorsB.dsh data A).map f)
        ((PenumbraFunctorsB.csh data A).obj N) ≫ PenumbraMapsB.lambda_dsh data M' N =
      PenumbraMapsB.lambda_dsh data M N ≫
        (PenumbraFunctorsB.dsh data A).map (Bicategory.whiskerRight f N) :=
  (data A).lambdaDsh_natural_left f N

/-- Naturality of `λ_dsh` in its second argument (the field `lambda_dsh_natural_right`): for `g : N ⇒ N'`,
`(⟨⟨M⟩⟩ ◁ ⟨⟨g⟩) ; λ_dsh(M, N') = λ_dsh(M, N) ; ⟨⟨M ◁ g⟩⟩`.

**Proof** (node step 11 with `f = 𝟙 M`). `⟨⟨M⟩⟩ ◁ ⟨⟨g⟩` is `Ĝ := g ⊗ 1_U` on factor 6 of `W`. (i) `Ĝ` and
`[E1] P̂_C` (factors 4-5) are disjoint: Lemma A; `Ĝ` becomes `g ⊗ 1_U` on factor 5 of
`E* ⊙ b' ⊙ X_M ⊙ 1 ⊙ X_N ⊙ C*`. (ii) `[E2] l̂_{X_N ⊙ C*}` acts on the block `X_N ⊙ C*` that carries `g`:
naturality of the left unitor (6(a), Lemma C with `Z(N) := X_N ⊙ C*`, `Z(g) = (g ⊗ 1_U) ▷ C*`),
`(1 ◁ Z(g))^ ; l̂_{X_{N'} ⊙ C*} = l̂_{X_N ⊙ C*} ; Z(g)^`. (iii) naturality of `φ` in its second argument (6(b),
Lemma C): `(1_{X_M} ⊙ (g ⊗ 1_U))^ ; φ̂_{M,N'} = φ̂_{M,N} ; ((1_M ⊙ g) ⊗ 1_U)^`. (iv) `E* ◁ b' ◁ ((M ◁ g) ⊗ 1_U) ▷ C* = ⟨⟨M ◁ g⟩⟩`. -/
theorem lambda_dsh_natural_right {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.dsh data A).obj M)
        ((PenumbraFunctorsB.csh data A).map g) ≫ PenumbraMapsB.lambda_dsh data M N' =
      PenumbraMapsB.lambda_dsh data M N ≫
        (PenumbraFunctorsB.dsh data A).map (Bicategory.whiskerLeft M g) :=
  (data A).lambdaDsh_natural_right M g

/-! ### `κ_dsh` (node step 14): `⟨⟨M ⊙ N⟩⟩ ⟶ ⟨M⟩⟩ ⊙ ⟨⟨N⟩⟩`, the composite `[F1] φ̂⁻¹_{M,N} ; [F2] β̂_M ; [F3] (l_{b'}⁻¹)^ ;
[F4] Ĉ_E` on `E* ⊙ b' ⊙ X_{M ⊙ N} ⊙ C*`. -/

/-- Naturality of `κ_dsh` in its first argument (the field `kappa_dsh_natural_left`): for `f : M ⇒ M'`,
`κ_dsh(M, N) ; (⟨f⟩⟩ ▷ ⟨⟨N⟩⟩) = ⟨⟨f ▷ N⟩⟩ ; κ_dsh(M', N)`.

**Proof** (node step 14 with `g = 𝟙 N`). `⟨⟨f ▷ N⟩⟩ = ((f ⊙ 1_N) ⊗ 1_U)^` on factor 3 of `E* ⊙ b' ⊙ X_{M ⊙ N} ⊙ C*`.
(i) naturality of `φ⁻¹` (6(b), inverse form, Lemma C): `((f ⊙ 1_N) ⊗ 1_U)^ ; φ̂⁻¹_{M',N} = φ̂⁻¹_{M,N} ; F̂`, `F̂ = f ⊗ 1_U`
on factor 3 of `E* ⊙ b' ⊙ X_M ⊙ X_N ⊙ C*` (Lemma B). (ii) `[F2] β̂_{M'}` (factors 2-3) carries `M`: naturality of
`β` (6(d), inverse form, Lemma C), `F̂ ; β̂_{M'} = β̂_M ; (1_U ⊗ f)^`, the last on factor 2 of `E* ⊙ Y_M ⊙ b' ⊙ X_N ⊙ C*`.
(iii) `[F3] (l_{b'}⁻¹)^` on factor 3 and `[F4] Ĉ_E` on factor 3 are fixed 2-cells disjoint from factor 2:
Lemma A twice. (iv) `E* ◁ (1_U ⊗ f) ▷ (E ⊙ E* ⊙ b' ⊙ X_N ⊙ C*) = ⟨f⟩⟩ ▷ ⟨⟨N⟩⟩` (`esh_map`, Lemma B). -/
theorem kappa_dsh_natural_left {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    PenumbraMapsB.kappa_dsh data M N ≫
        MonoidalCategoryStruct.whiskerRight ((PenumbraFunctorsB.esh data A).map f)
          ((PenumbraFunctorsB.dsh data A).obj N) =
      (PenumbraFunctorsB.dsh data A).map (Bicategory.whiskerRight f N) ≫
        PenumbraMapsB.kappa_dsh data M' N :=
  (data A).kappaDsh_natural_left f N

/-- Naturality of `κ_dsh` in its second argument (the field `kappa_dsh_natural_right`): for `g : N ⇒ N'`,
`κ_dsh(M, N) ; (⟨M⟩⟩ ◁ ⟨⟨g⟩⟩) = ⟨⟨M ◁ g⟩⟩ ; κ_dsh(M, N')`.

**Proof** (node step 14 with `f = 𝟙 M`). (i) naturality of `φ⁻¹` (6(b), inverse form):
`((1_M ⊙ g) ⊗ 1_U)^ ; φ̂⁻¹_{M,N'} = φ̂⁻¹_{M,N} ; Ĝ`, `Ĝ = g ⊗ 1_U` on factor 4 of `E* ⊙ b' ⊙ X_M ⊙ X_N ⊙ C*`. (ii) `[F2] β̂_M`
(factors 2-3), (iii) `[F3] (l_{b'}⁻¹)^` (factor 3) and (iv) `[F4] Ĉ_E` (factor 3) are disjoint from the factor
carrying `g`: Lemma A three times; `Ĝ` ends on factor 6 of `E* ⊙ Y_M ⊙ E ⊙ E* ⊙ b' ⊙ X_N ⊙ C*`, which is
`⟨M⟩⟩ ◁ ⟨⟨g⟩⟩` (`dsh_map`, Lemma B). -/
theorem kappa_dsh_natural_right {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    PenumbraMapsB.kappa_dsh data M N ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.esh data A).obj M)
          ((PenumbraFunctorsB.dsh data A).map g) =
      (PenumbraFunctorsB.dsh data A).map (Bicategory.whiskerLeft M g) ≫
        PenumbraMapsB.kappa_dsh data M N' :=
  (data A).kappaDsh_natural_right M g

/-! ### `λ_esh` (node step 13): `⟨⟨M⟩⟩ ⊙ ⟨N⟩ ⟶ ⟨M ⊙ N⟩⟩`, the composite `[G1] P̂_C ; [G2] l̂ ; [G3] φ̂_{M,N} ;
[G4] β̂_{M ⊙ N} ; [G5] ν̂_{A*,A} ; [G6] l̂_E` on `E* ⊙ b' ⊙ X_M ⊙ C* ⊙ C ⊙ X_N ⊙ b ⊙ E`. -/

/-- Naturality of `λ_esh` in its first argument (the field `lambda_esh_natural_left`): for `f : M ⇒ M'`,
`(⟨⟨f⟩⟩ ▷ ⟨N⟩) ; λ_esh(M', N) = λ_esh(M, N) ; ⟨f ▷ N⟩⟩`.

**Proof** (node step 13 with `g = 𝟙 N`). `F̂ = f ⊗ 1_U` on factor 3. (i)-(iii) as for `λ_dsh`: Lemma A against
`[G1] P̂_C` and `[G2] l̂_{X_N ⊙ b ⊙ E}`, naturality of `φ` at `[G3]`, giving `((f ⊙ 1_N) ⊗ 1_U)^` on factor 3 of
`E* ⊙ b' ⊙ X_{M ⊙ N} ⊙ b ⊙ E`. (iv) `[G4] β̂_{M' ⊙ N}` carries `M ⊙ N`: naturality of `β` (6(d), inverse form,
Lemma C, `h := f ⊙ 1_N`), `((f ⊙ 1_N) ⊗ 1_U)^ ; β̂_{M' ⊙ N} = β̂_{M ⊙ N} ; (1_U ⊗ (f ⊙ 1_N))^` on factor 2 of
`E* ⊙ Y_{M ⊙ N} ⊙ b' ⊙ b ⊙ E`. (v) `[G5] ν̂_{A*,A}` (factors 3-4) and `[G6] l̂_E` (factors 3-4) are fixed 2-cells
disjoint from factor 2: Lemma A twice. (vi) `E* ◁ (1_U ⊗ (f ▷ N)) ▷ E = ⟨f ▷ N⟩⟩` (`esh_map`). -/
theorem lambda_esh_natural_left {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    MonoidalCategoryStruct.whiskerRight ((PenumbraFunctorsB.dsh data A).map f)
        ((PenumbraFunctorsB.sh data A).obj N) ≫ PenumbraMapsB.lambda_esh data M' N =
      PenumbraMapsB.lambda_esh data M N ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.whiskerRight f N) :=
  (data A).lambdaEsh_natural_left f N

/-- Naturality of `λ_esh` in its second argument (the field `lambda_esh_natural_right`): for `g : N ⇒ N'`,
`(⟨⟨M⟩⟩ ◁ ⟨g⟩) ; λ_esh(M, N') = λ_esh(M, N) ; ⟨M ◁ g⟩⟩`.

**Proof** (node step 13 with `f = 𝟙 M`). `Ĝ = g ⊗ 1_U` on factor 6. (i) Lemma A against `[G1] P̂_C`;
(ii) naturality of the left unitor at `[G2]`, whose block `X_N ⊙ b ⊙ E` carries `g` (6(a), Lemma C);
(iii) naturality of `φ` in its second argument at `[G3]`, giving `((1_M ⊙ g) ⊗ 1_U)^` on factor 3 of
`E* ⊙ b' ⊙ X_{M ⊙ N} ⊙ b ⊙ E`; (iv) naturality of `β` at `[G4]` (`h := 1_M ⊙ g`), giving `(1_U ⊗ (1_M ⊙ g))^` on
factor 2; (v) Lemma A against `[G5]`, `[G6]`; (vi) `E* ◁ (1_U ⊗ (M ◁ g)) ▷ E = ⟨M ◁ g⟩⟩`. -/
theorem lambda_esh_natural_right {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.dsh data A).obj M)
        ((PenumbraFunctorsB.sh data A).map g) ≫ PenumbraMapsB.lambda_esh data M N' =
      PenumbraMapsB.lambda_esh data M N ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.whiskerLeft M g) :=
  (data A).lambdaEsh_natural_right M g

/-! ### `κ_csh` (node step 16): `⟨⟨M ⊙ N⟩ ⟶ ⟨M⟩ ⊙ ⟨⟨N⟩⟩`, the composite `[H1] φ̂⁻¹_{M,N} ; [H2] (l_{X_N}⁻¹)^ ;
[H3] (ν_{A,A*}⁻¹)^ ; [H4] (r_b⁻¹)^ ; [H5] Ĉ_E` on `C ⊙ X_{M ⊙ N} ⊙ C*`. -/

/-- Naturality of `κ_csh` in its first argument (the field `kappa_csh_natural_left`): for `f : M ⇒ M'`,
`κ_csh(M, N) ; (⟨f⟩ ▷ ⟨⟨N⟩⟩) = ⟨⟨f ▷ N⟩ ; κ_csh(M', N)`.

**Proof** (node step 16 with `g = 𝟙 N`). (i) naturality of `φ⁻¹` (6(b), inverse form) through `[H1]`, giving
`F̂ = f ⊗ 1_U` on factor 2 of `C ⊙ X_M ⊙ X_N ⊙ C*`. (ii)-(v) `[H2] (l_{X_N}⁻¹)^` (factor 3), `[H3] (ν⁻¹)^` (factor 3),
`[H4] (r_b⁻¹)^` (factor 3) and `[H5] Ĉ_E` (factor 4) are disjoint from factor 2: Lemma A four times.
(vi) `C ◁ (f ⊗ 1_U) ▷ (b ⊙ E ⊙ E* ⊙ b' ⊙ X_N ⊙ C*) = ⟨f⟩ ▷ ⟨⟨N⟩⟩` (`sh_map`, Lemma B). -/
theorem kappa_csh_natural_left {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    PenumbraMapsB.kappa_csh data M N ≫
        MonoidalCategoryStruct.whiskerRight ((PenumbraFunctorsB.sh data A).map f)
          ((PenumbraFunctorsB.dsh data A).obj N) =
      (PenumbraFunctorsB.csh data A).map (Bicategory.whiskerRight f N) ≫
        PenumbraMapsB.kappa_csh data M' N :=
  (data A).kappaCsh_natural_left f N

/-- Naturality of `κ_csh` in its second argument (the field `kappa_csh_natural_right`): for `g : N ⇒ N'`,
`κ_csh(M, N) ; (⟨M⟩ ◁ ⟨⟨g⟩⟩) = ⟨⟨M ◁ g⟩ ; κ_csh(M, N')`.

**Proof** (node step 16 with `f = 𝟙 M`). (i) naturality of `φ⁻¹` through `[H1]`, giving `Ĝ = g ⊗ 1_U` on factor 3
of `C ⊙ X_M ⊙ X_N ⊙ C*`. (ii) `[H2] (l_{X_{N'}}⁻¹)^` acts on the factor carrying `g`: naturality of `l⁻¹` (6(a),
inverse form, Lemma C with `Z(N) := X_N`), `Ĝ ; (l_{X_{N'}}⁻¹)^ = (l_{X_N}⁻¹)^ ; Ĝ`, `Ĝ` now on factor 4 of
`C ⊙ X_M ⊙ 1 ⊙ X_N ⊙ C*`. (iii)-(v) `[H3] (ν⁻¹)^` (factor 3), `[H4] (r_b⁻¹)^` (factor 3), `[H5] Ĉ_E` (factor 4) are
disjoint from the factor carrying `g`: Lemma A three times; `Ĝ` ends on factor 7 of
`C ⊙ X_M ⊙ b ⊙ E ⊙ E* ⊙ b' ⊙ X_N ⊙ C*`, which is `⟨M⟩ ◁ ⟨⟨g⟩⟩` (`dsh_map`, Lemma B). -/
theorem kappa_csh_natural_right {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    PenumbraMapsB.kappa_csh data M N ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M)
          ((PenumbraFunctorsB.dsh data A).map g) =
      (PenumbraFunctorsB.csh data A).map (Bicategory.whiskerLeft M g) ≫
        PenumbraMapsB.kappa_csh data M N' :=
  (data A).kappaCsh_natural_right M g

/-! ### `λ_sh` (node step 12): `⟨⟨M⟩ ⊙ ⟨N⟩ ⟶ ⟨M ⊙ N⟩`, the composite `[I1] P̂_C ; [I2] l̂ ; [I3] φ̂_{M,N}` on
`C ⊙ X_M ⊙ C* ⊙ C ⊙ X_N ⊙ b ⊙ E`. -/

/-- Naturality of `λ_sh` in its first argument (the field `lambda_sh_natural_left`): for `f : M ⇒ M'`,
`(⟨⟨f⟩ ▷ ⟨N⟩) ; λ_sh(M', N) = λ_sh(M, N) ; ⟨f ▷ N⟩`.

**Proof** (node step 12 with `g = 𝟙 N`; the `λ_dsh` argument with the prefix `E* ⊙ b'` replaced by `C` and
the suffix `C*` by `b ⊙ E`). `F̂ = f ⊗ 1_U` on factor 2. (i) Lemma A against `[I1] P̂_C` (factors 3-4);
(ii) Lemma A against `[I2] l̂_{X_N ⊙ b ⊙ E}` (factors 3-6); (iii) naturality of `φ` in its first argument at
`[I3]`, giving `((f ⊙ 1_N) ⊗ 1_U)^` on factor 2 of `C ⊙ X_{M ⊙ N} ⊙ b ⊙ E`; (iv) `C ◁ ((f ▷ N) ⊗ 1_U) ▷ (b ⊙ E) = ⟨f ▷ N⟩`
(`sh_map`). -/
theorem lambda_sh_natural_left {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    MonoidalCategoryStruct.whiskerRight ((PenumbraFunctorsB.csh data A).map f)
        ((PenumbraFunctorsB.sh data A).obj N) ≫ PenumbraMapsB.lambda_sh data M' N =
      PenumbraMapsB.lambda_sh data M N ≫
        (PenumbraFunctorsB.sh data A).map (Bicategory.whiskerRight f N) :=
  (data A).lambdaSh_natural_left f N

/-- Naturality of `λ_sh` in its second argument (the field `lambda_sh_natural_right`): for `g : N ⇒ N'`,
`(⟨⟨M⟩ ◁ ⟨g⟩) ; λ_sh(M, N') = λ_sh(M, N) ; ⟨M ◁ g⟩`.

**Proof** (node step 12 with `f = 𝟙 M`). `Ĝ = g ⊗ 1_U` on factor 5. (i) Lemma A against `[I1] P̂_C`;
(ii) naturality of the left unitor at `[I2]`, whose block `X_N ⊙ b ⊙ E` carries `g` (6(a), Lemma C);
(iii) naturality of `φ` in its second argument at `[I3]`, giving `((1_M ⊙ g) ⊗ 1_U)^` on factor 2;
(iv) `C ◁ ((M ◁ g) ⊗ 1_U) ▷ (b ⊙ E) = ⟨M ◁ g⟩`. -/
theorem lambda_sh_natural_right {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.csh data A).obj M)
        ((PenumbraFunctorsB.sh data A).map g) ≫ PenumbraMapsB.lambda_sh data M N' =
      PenumbraMapsB.lambda_sh data M N ≫
        (PenumbraFunctorsB.sh data A).map (Bicategory.whiskerLeft M g) :=
  (data A).lambdaSh_natural_right M g

/-! ### `κ_sh` (node step 15): `⟨M ⊙ N⟩ ⟶ ⟨M⟩ ⊙ ⟨N⟩⟩`, the composite `[J1] φ̂⁻¹_{M,N} ; [J2] (b_{(N,U)})^ ; [J3] (r_b⁻¹)^ ;
[J4] Ĉ_E` on `C ⊙ X_{M ⊙ N} ⊙ b ⊙ E`. -/

/-- Naturality of `κ_sh` in its first argument (the field `kappa_sh_natural_left`): for `f : M ⇒ M'`,
`κ_sh(M, N) ; (⟨f⟩ ▷ ⟨N⟩⟩) = ⟨f ▷ N⟩ ; κ_sh(M', N)`.

**Proof** (node step 15 with `g = 𝟙 N`). (i) naturality of `φ⁻¹` through `[J1]`, giving `F̂ = f ⊗ 1_U` on factor 2 of
`C ⊙ X_M ⊙ X_N ⊙ b ⊙ E`. (ii)-(iv) `[J2] (b_{(N,U)})^` (factors 3-4), `[J3] (r_b⁻¹)^` (factor 3), `[J4] Ĉ_E` (factor 4)
are disjoint from factor 2: Lemma A three times. (v) `C ◁ (f ⊗ 1_U) ▷ (b ⊙ E ⊙ E* ⊙ Y_N ⊙ E) = ⟨f⟩ ▷ ⟨N⟩⟩`
(`sh_map`, Lemma B). -/
theorem kappa_sh_natural_left {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A) :
    PenumbraMapsB.kappa_sh data M N ≫
        MonoidalCategoryStruct.whiskerRight ((PenumbraFunctorsB.sh data A).map f)
          ((PenumbraFunctorsB.esh data A).obj N) =
      (PenumbraFunctorsB.sh data A).map (Bicategory.whiskerRight f N) ≫
        PenumbraMapsB.kappa_sh data M' N :=
  (data A).kappaSh_natural_left f N

/-- Naturality of `κ_sh` in its second argument (the field `kappa_sh_natural_right`): for `g : N ⇒ N'`,
`κ_sh(M, N) ; (⟨M⟩ ◁ ⟨g⟩⟩) = ⟨M ◁ g⟩ ; κ_sh(M, N')`.

**Proof** (node step 15 with `f = 𝟙 M`). (i) naturality of `φ⁻¹` through `[J1]`, giving `Ĝ = g ⊗ 1_U` on factor 3 of
`C ⊙ X_M ⊙ X_N ⊙ b ⊙ E`. (ii) `[J2] (b_{(N',U)})^` (factors 3-4) carries `N`: naturality of `b_{(−,U)}` (6(d), direct
form, Lemma C), `Ĝ ; (b_{(N',U)})^ = (b_{(N,U)})^ ; (1_U ⊗ g)^`, the last on factor 4 of `C ⊙ X_M ⊙ b ⊙ Y_N ⊙ E`.
(iii) `[J3] (r_b⁻¹)^` (factor 3) and (iv) `[J4] Ĉ_E` (factor 4) are fixed 2-cells disjoint from the factor
carrying `g`: Lemma A twice; `(1_U ⊗ g)^` ends on factor 6 of `C ⊙ X_M ⊙ b ⊙ E ⊙ E* ⊙ Y_N ⊙ E`, which is
`⟨M⟩ ◁ ⟨g⟩⟩` (`esh_map`, Lemma B). -/
theorem kappa_sh_natural_right {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N') :
    PenumbraMapsB.kappa_sh data M N ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M)
          ((PenumbraFunctorsB.esh data A).map g) =
      (PenumbraFunctorsB.sh data A).map (Bicategory.whiskerLeft M g) ≫
        PenumbraMapsB.kappa_sh data M N' :=
  (data A).kappaSh_natural_right M g

end PenumbraFunctorsB

end Cattrace
