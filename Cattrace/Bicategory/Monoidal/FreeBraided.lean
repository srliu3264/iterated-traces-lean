import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.StrictBraidedFunctor

/-!
# The free braided monoidal bicategory on a set

DAG node `gurski_defn_free_braided_monoidal_bicategory`: Gurski, *Loop spaces, and coherence for
monoidal and braided monoidal bicategories* (`literature/gurski-loop-spaces-coherence/src/advbmb2rev.tex`),
Section 4.1 "Free structures", lines 1303-1316: the free braided monoidal bicategory `F_br(X)` on a
bicategory `X` is "constructed analogously to the free monoidal bicategory but with extra generating
1- and 2-cells and new axioms" (the free monoidal bicategory at lines 1266-1300, Proposition 19), and
its universal property is Proposition 20 (line 1315): "The free braided monoidal bicategory functor
`F_br : Bicat_s → BrMonBicat_s` is left adjoint to the forgetful functor", `Bicat_s` the category of
bicategories and strict functors, `BrMonBicat_s` that of braided monoidal bicategories and strict
braided monoidal functors (line 1312, `Cattrace.StrictBraidedMonoidalFunctor`). The case used is
`X = *`, one generating object (lines 1350-1352: "strict functors from it to a given monoidal
bicategory correspond to objects of that monoidal bicategory"; lines 1367-1370: the functor
`T : F_br(*) → Π₂(∐_k B(k, ℝ²))` "induced by sending the generating object `x` to the point
`(0,0)`"), and more generally `X = S` a set of labels (Theorem 25, Corollary 26, lines 1521-1540).
Published: Adv. Math. 226 (2011), Section 4.1, Proposition 20.

## Role in the paper

Campbell–Ponto do not use the notion. It is the device of `lem_braiding_unit_2cells_agree`
(`Cattrace.Bicategory.Monoidal.BraidingUnitAgree`) and of the coherence statement
`gurski_cor_unique_iso_free_braided`: for a braided monoidal bicategory `B` and a 0-cell `A`, the
unique strict braided monoidal functor `E_A : F_br(*) → B` with `E_A(*) = A` carries every formal
constraint cell of `F_br(*)` to the corresponding constraint cell of `B` at objects built from `A` and
`I` (`Cattrace.StrictBraidedMonoidalFunctor`, every field), so an equation between two parallel
invertible composites of constraint cells of `B` follows from the same equation in `F_br(*)`, where
Gurski's Corollary 24 gives it for free.

## Design

* **By the universal property, not by generators and relations.** A free braided monoidal bicategory
  on `S` is any braided monoidal bicategory `F` with a map `ι : S → F` such that for every braided
  monoidal bicategory `B` and every `f : S → B` there is exactly one strict braided monoidal functor
  `E : F → B` with `E (ι x) = f x` (`FreeBraidedMonoidalBicategory.existsUnique_extend`). Gurski's
  construction (lines 1303-1310) is one such `F`; its existence is the claim (i) of
  `gurski_cor_unique_iso_free_braided` and is not part of this definition, so this module has no
  `sorry` and asserts nothing. Everything a user knows about `F` is the universal property.
* **`S` a type, not a bicategory.** Gurski's `X` is a bicategory and `ι_X : X → F_br(X)` a strict
  functor. Every use in this project has `X = S` a set regarded as a discrete bicategory (only
  identity 1- and 2-cells), in particular `S = *`; a strict functor out of a discrete bicategory is
  determined by its map on 0-cells (it carries identities to identities), so `ι` is a function
  `S → F` and the condition `E ∘ ι_S = F` is `∀ x, E.obj (ι x) = f x`. The general `X` is not stated.
* **Uniqueness is equality of structures.** `∃!` is read with equality of
  `Cattrace.StrictBraidedMonoidalFunctor` structures, which is equality of the underlying strict
  pseudofunctors (the maps on 0-, 1- and 2-cells; every further field is a proposition), the
  equality of morphisms in Gurski's category `BrMonBicat_s`.
* **Universes.** `F.obj : Type u` with `Bicategory.{w, v}`, and the universal property quantifies
  over targets `B : Type u'` with `Bicategory.{w', v'} B`. A structure field cannot quantify over
  universes, so the target universes `w' v' u'` are parameters of the structure, as in Mathlib's
  `HasLimitsOfSize.{v, u}`: `FreeBraidedMonoidalBicategory.{s, w, v, u, w', v', u'} S` is a braided
  monoidal bicategory in universes `(w, v, u)` that is free with respect to the braided monoidal
  bicategories in universes `(w', v', u')`. A user with a fixed `B` instantiates the last three at
  `B`'s universes and leaves the first four to the existence theorem (Gurski's `F_br(S)` is small,
  and lifts to any universe). The order is `S`, the carrier (2-cells, 1-cells, 0-cells, as
  `Bicategory.{w, v} B` with `B : Type u` in `Cattrace.Bicategory.Monoidal.Basic`), the target.
* **The extension as data.** `extend B f` is the `E` of the universal property, chosen by
  `Classical.choose`; `extend_obj_ι` and `extend_unique` are all that is known of it. `extendAt B A`
  is Gurski's `E_A : F_br(*) → B` for `S = Unit`.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Basic`, `Braided` and `StrictBraidedFunctor`: composition
diagrammatic, the braided monoidal structure of a bicategory `B` is the instance
`Cattrace.BraidedMonoidalBicategory B`, and a strict braided monoidal functor is
`Cattrace.StrictBraidedMonoidalFunctor B B'`.
-/

universe s w v u w' v' u'

open CategoryTheory Bicategory

namespace Cattrace

/-- A free braided monoidal bicategory on the set `S` (Gurski, `advbmb2rev.tex` lines 1303-1316 and
Proposition 20, line 1315; node `gurski_defn_free_braided_monoidal_bicategory`): a braided monoidal
bicategory `obj` (`Cattrace.BraidedMonoidalBicategory`) with a map `ι : S → obj` such that for every
braided monoidal bicategory `B` and every map `f : S → B` there is exactly one strict braided monoidal
functor `E : obj → B` (`Cattrace.StrictBraidedMonoidalFunctor`) with `E (ι x) = f x` for all `x`. For
`S = Unit` and a 0-cell `A` of `B`, that `E` is Gurski's `E_A : F_br(*) → B` with `E_A(*) = A`
(`FreeBraidedMonoidalBicategory.extendAt`). `S` is a set regarded as a discrete bicategory, the case
the project uses; Gurski's `F_br(X)` on a bicategory `X` is not stated.

Existence (Gurski's Proposition 20) is not part of the definition: it is claim (i) of
`gurski_cor_unique_iso_free_braided`. The universal property is stated for targets `B : Type u'` with
`Bicategory.{w', v'} B`; these three universes are parameters of the structure (see the module
docstring). -/
structure FreeBraidedMonoidalBicategory (S : Type s) where
  /-- The 0-cells of `F_br(S)`. -/
  obj : Type u
  /-- The bicategory `F_br(S)`. -/
  [bicategory : Bicategory.{w, v} obj]
  /-- The braided monoidal structure of `F_br(S)`. -/
  [braided : BraidedMonoidalBicategory obj]
  /-- The generators: `ι_S : S → F_br(S)`, the strict functor from the discrete bicategory `S` on
  0-cells. -/
  ι : S → obj
  /-- The universal property (Gurski's Proposition 20, line 1315, for `X = S` discrete): for every
  braided monoidal bicategory `B` and every map `f : S → B` there is exactly one strict braided
  monoidal functor `E : F_br(S) → B` with `E ∘ ι_S = f`. -/
  existsUnique_extend :
    ∀ (B : Type u') [Bicategory.{w', v'} B] [BraidedMonoidalBicategory B] (f : S → B),
      ∃! E : StrictBraidedMonoidalFunctor obj B, ∀ x : S, E.obj (ι x) = f x

namespace FreeBraidedMonoidalBicategory

attribute [instance] bicategory braided

variable {S : Type s}

/-- A free braided monoidal bicategory is a type of 0-cells: `X : F` is `X : F.obj`. -/
instance : CoeSort (FreeBraidedMonoidalBicategory.{s, w, v, u, w', v', u'} S) (Type u) :=
  ⟨obj⟩

variable (F : FreeBraidedMonoidalBicategory.{s, w, v, u, w', v', u'} S)
variable (B : Type u') [Bicategory.{w', v'} B] [BraidedMonoidalBicategory B]

/-- The strict braided monoidal functor `E_f : F_br(S) → B` with `E_f (ι x) = f x`, "induced by the
universal property" (Gurski lines 1350-1352, 1367-1370), chosen from `existsUnique_extend`; what is
known of it is `extend_obj_ι` and `extend_unique`. -/
noncomputable def extend (f : S → B) : StrictBraidedMonoidalFunctor F B :=
  Classical.choose (F.existsUnique_extend B f).exists

/-- `E_f (ι x) = f x`. -/
theorem extend_obj_ι (f : S → B) (x : S) : (F.extend B f).obj (F.ι x) = f x :=
  Classical.choose_spec (F.existsUnique_extend B f).exists x

/-- `E_f` is the only strict braided monoidal functor `F_br(S) → B` with `E (ι x) = f x`. -/
theorem extend_unique (f : S → B) (E : StrictBraidedMonoidalFunctor F B)
    (h : ∀ x : S, E.obj (F.ι x) = f x) : E = F.extend B f :=
  (F.existsUnique_extend B f).unique h (F.extend_obj_ι B f)

/-- Two strict braided monoidal functors `F_br(S) → B` that agree on the generators are equal. -/
theorem eq_of_obj_ι {E E' : StrictBraidedMonoidalFunctor F B}
    (h : ∀ x : S, E.obj (F.ι x) = E'.obj (F.ι x)) : E = E' :=
  (F.existsUnique_extend B fun x => E'.obj (F.ι x)).unique h fun _ => rfl

/-- The extension of `ι` itself is the identity (the unit of Gurski's adjunction is sent to the
identity by the counit): the identity functor satisfies `E (ι x) = ι x`, so it is `E_ι`. Stated when
the target universes are those of `F`. -/
theorem extend_ι (F : FreeBraidedMonoidalBicategory.{s, w, v, u, w, v, u} S) :
    F.extend F F.ι = StrictBraidedMonoidalFunctor.id F :=
  (F.extend_unique F F.ι (StrictBraidedMonoidalFunctor.id F) fun _ => rfl).symm

/-- Gurski's `E_A : F_br(*) → B`: the unique strict braided monoidal functor out of the free braided
monoidal bicategory on one generator `*` sending `*` to the 0-cell `A` (lines 1367-1370, "induced by
sending the generating object `x` to ..."; the `E_A` of `lem_braiding_unit_2cells_agree` step 2, at
`A = I`). -/
noncomputable abbrev extendAt (F : FreeBraidedMonoidalBicategory.{0, w, v, u, w', v', u'} Unit)
    (A : B) : StrictBraidedMonoidalFunctor F B :=
  F.extend B fun _ => A

/-- `E_A(*) = A`. -/
theorem extendAt_obj_ι (F : FreeBraidedMonoidalBicategory.{0, w, v, u, w', v', u'} Unit) (A : B) :
    (F.extendAt B A).obj (F.ι ()) = A :=
  F.extend_obj_ι B _ ()

end FreeBraidedMonoidalBicategory

end Cattrace
