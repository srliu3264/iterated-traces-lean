import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# Monoidal bicategories

DAG node `def_monoidal_bicategory`: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, Definition 6.3 (`literature/iterated_traces-src/iterated_traces.tex` lines 961-983), which
lists the structure "following Stay" and names the axioms; the complete definition, with the pasting
diagrams of the axioms, is Stay, *Compact closed bicategories*
(`literature/stay-compact-closed-bicategories/src/ccb.tex`): conventions lines 617-631 and 690-702,
pentagonator lines 703-720, associahedron lines 721-836, unit and unitors lines 837-840, 2-unitors
lines 841-875, the four unit equations lines 876-1103. Cross-checked against Johnson–Yau,
*2-Dimensional Categories* (`literature/johnson-yau-2-dimensional-categories/src/monoidal_bicat.tex`
lines 44-190 and `tricat.tex` lines 421-870), whose `μ`, `ρ` are the mates of Stay's and whose two
unit axioms are replaced here by Stay's four, as the paper says. Since the ruling of 2026-10-30 the
structure is **quasistrict**: Stay's data and axioms all stay, and the class `MonoidalBicategory` adds the
Gray-monoid normalizations of Schommer-Pries (see "Quasistrict normalizations" below).

## The structure

* `Cattrace.MonoidalBicategoryStruct B` (D1-D6 of the node): the tensor product pseudofunctor
  `tensor : (B × B) ⥤ᵖ B` (its `mapComp` is the tensorator, its `mapId` the unit constraint), the unit
  0-cell `unit`, and the associator and the two unitors as pseudonatural adjoint equivalences
  (`Cattrace.Pseudofunctor.AdjEquiv`) between the pseudofunctors the node names:
  `⊗ ∘ (⊗ × 1) ⇒ ⊗ ∘ (1 × ⊗)` on `B × B × B`, `⊗ ∘ (I, 1) ⇒ 1` and `⊗ ∘ (1, I) ⇒ 1` on `B`.
* `Cattrace.MonoidalBicategory B` (D7, D8, A1, U1-U4): the pentagonator `π` and the 2-unitors
  `λ`, `μ`, `ρ` as invertible 2-cells per tuple of 0-cells together with their modification axiom
  (naturality in 1-cells, written out), the associahedron and the four unit equations.

## Design

* The endpoint pseudofunctors of the associator are built from Mathlib's `Pseudofunctor.comp` and
  the landed `Pseudofunctor.prod` (`Cattrace.Bicategory.Functor.Prod`); since `⊗ × 1` has domain
  `(B × B) × B` and `1 × ⊗` has domain `B × (B × B)`, the left endpoint is precomposed with the strict
  rebracketing pseudofunctor `Cattrace.prodAssocInv`. The unitors' sources are `Prod.sectR unitObj B`
  and `Prod.sectL B unit` composed with `tensor`, as the node says.
* The pentagonator and the 2-unitors are *modifications* between composites of whiskered
  pseudonatural transformations (the node's D7, D8). Those composites cannot be formed with
  `StrongTrans.vcomp` of the landed whiskerings and products, because the endpoint pseudofunctors of
  successive factors are only propositionally equal (`Pseudofunctor.comp` is associative up to
  `map₂_comp`, not definitionally). So each modification is given by its component 2-isomorphisms,
  and its modification axiom is stated with the naturality 2-isomorphisms of the source and target
  transformations written out: `compNat` is the naturality of a vertical composite
  (Mathlib's `StrongTrans.vcomp`), `whiskerNatRight`/`whiskerNatLeft` the naturality of the
  post-whiskering by `⊗` of `σ × 1` / `1 × σ` (`Cattrace.Pseudofunctor.StrongTrans.postcomp` of
  `StrongTrans.prod σ (StrongTrans.id _)`, whose identity factor contributes `ρ_ ≪≫ λ_.symm`), and the
  pre-whiskerings `a ∘ K` contribute `assocNat` at the image 1-cells.
* Composites of 2-cells are glued with `⊗≫` (`bicategoricalComp`), which inserts the associators and
  unitors of `B` between two bracketings of a composite of 1-cells; by the coherence theorem for
  bicategories this is the unique such 2-cell, as Stay's convention (line 616) and Johnson–Yau's
  `conv:boundary-bracketing` assume. The constraint cells of `⊗` are never inserted by `⊗≫`; every
  one of them is written explicitly (`tensorLeftComp`, `tensorRightComp`, `tensorIdLeft`,
  `tensorIdRight` and their uses), and each field's docstring names them.

## General cells of a monoidal bicategory

Besides the structure, this module holds the braiding-free general cells every monoidal module uses
(`coord/changes/monoidal_basic_cells.md`): the components `assocInv`, `lunitInv`, `runitInv` of the adjoint
inverses `a^•`, `L^•`, `R^•` and the unit, counit and naturality cells of `a^•` (`assocUnit`, `assocCounit`,
`assocInvNat`); the mate operators (V1)-(V4) of the node `def_braided_monoidal_bicategory`
(`varSrcFirst`, `varTgtFirst`, `varSrcLast`, `varTgtLast`), the full reversal `fullMate` and the composite
units and counits `compUnit₂`, `compCounit₂` (`section Variations`, for any bicategory); the units and
counits of whiskered adjoint equivalences `whiskerLeftEquivUnit`, `whiskerLeftEquivCounit`,
`whiskerRightEquivUnit`, `whiskerRightEquivCounit` and the whiskerings `tensorLeftIso₃₃`,
`tensorRightIso₃₃`; the variations `pentRev` (`π^•`), `pentVar₁`-`pentVar₄` of the pentagonator; and the
inverse 2-unitors and pentagonator cells `runitInvTensorIso`, `runitInvOfTensor`, `lunitInvTensorIso`,
`lunitInvOfTensor`, `pentagonCell`, `pentagonCell'`, `pentagonCellMirror`, `pentagonCellMirror'`
(`section Cells`, adopted from G3's `DualPairHomEquiv`).

## Quasistrict normalizations (the ruling of 2026-10-30; `coord/changes/quasistrict.md`)

By the human's decision on `coord/HUMAN.md` question 1 (recorded in `SETUP.md` and in the notation paragraph of
`GOAL.md`), the monoidal bicategories of this project are *quasistrict* in the sense of Schommer-Pries, *The
classification of two-dimensional extended topological field theories*
(`literature/schommer-pries-classification-2d-etfts/src/chap2-SymBicat.tex`, Section "Stricter versions of Symmetric
Monoidal Bicategories"): the underlying monoidal bicategory is a *Gray monoid*, his Definition 2.26 (`def:graymonoid`,
lines 2352-2366; PDF p. 144): (1) `B` is a strict 2-category; (2) `a`, `L`, `R`, `π`, `λ`, `μ`, `ρ` are identities, and
the adjoint inverses `a^•`, `L^•`, `R^•` are identities with trivial adjunction data; (3) `⊗` is cubical: the
tensorator `φ^⊗_{(f,f'),(g,g')} : (f ⊗ f') ∘ (g ⊗ g') → (f ∘ g) ⊗ (f' ∘ g')` is an identity when `f` or `g'` is an
identity (hence `U_X ⊗ U_Y = U_{X ⊗ Y}` and the unit constraint is an identity). The class `MonoidalBicategory` states
these as `Prop` fields after Stay's axioms, in the style of Mathlib's `Bicategory.Strict` and of the library's
`Cattrace.IsGrayMonoid` (`Cattrace.Bicategory.Monoidal.Gray`, whose fields they are): "identity" is an equality of
pseudofunctors (`assocSource_eq`, ...), the identity adjoint equivalence transported along it
(`Cattrace.Pseudofunctor.AdjEquiv.castId`, defined below), or `eqToIso` of an equality of 1-cells. The data fields
and Stay's axioms are unchanged (the axioms are now consequences, kept as the node states them); nothing is
definitional. The strictness of `B` is the *field* `strict`, not a parent: the instances `Bicategory.Strict B` and
`IsGrayMonoid B` are provided on demand by `Cattrace.Bicategory.Monoidal.Quasistrict` (`open scoped
Cattrace.Quasistrict`, or `attribute [local instance] Cattrace.MonoidalBicategory.strict`), never globally, so that no
module's `simp` set changes (`coord/changes/quasistrict.md` §5.3). The braided, sylleptic and symmetric
normalizations (Schommer-Pries's Definitions 2.27, 2.28) are in `Braided` and `Sylleptic`.

## Conventions

Composition is diagrammatic: `f ≫ g` is "`f` then `g`" (Stay's `g ∘ f`). `X ⊗ Y` is `tensor.obj (X, Y)`
and `f ⊗ₘ g` is `tensor.map (f ×ₘ g)`; Stay's `A f` and `f D` are `𝟙 A ⊗ₘ f` and `f ⊗ₘ 𝟙 D`. The
tensorator of the node, `χ : (f ⊙ f') ⊗ (g ⊙ g') ≅ (f ⊗ g) ⊙ (f' ⊗ g')`, is `tensor.mapComp`, and the unit
constraint `U_X ⊗ U_Y ≅ U_{X ⊗ Y}` is `tensor.mapId (X, Y)`. Naturality 2-isomorphisms are in Mathlib's
direction `F f ≫ σ_Y ≅ σ_X ≫ G f`, the inverse of Stay's. The node's 0-cells `A, B, C, D, E` are

**Layout since 2026-11-12** (`coord/changes/weak_classes.md`, option (P), the fully weak classes as parents): the 1-cell data
`MonoidalBicategoryStruct` and every Struct-level helper of this module (its former lines 1-727) are in
`Cattrace.Bicategory.Monoidal.Struct`; Stay's thirteen weak fields are the class `Cattrace.MonoidalBicategoryWeak` of
`Cattrace.Bicategory.Monoidal.Weak.Basic`, which also holds the pentagonator variations and the coherence cells (re-typed over the weak
class); this module imports both and keeps its name, so that no importer changes. `Cattrace.MonoidalBicategory` now `extends
MonoidalBicategoryWeak B` and carries exactly the seventeen `Prop` normalizations below; its parents' fields keep their names under
`MonoidalBicategory.` through `export` (in `Weak/Basic.lean`). The text that follows is the header of the landed module.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u
open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory in
/-- A quasistrict monoidal bicategory (the ruling of 2026-10-30 on `coord/HUMAN.md` question 1; `coord/changes/quasistrict.md`; DAG
node `def_monoidal_bicategory`): a fully weak monoidal bicategory `Cattrace.MonoidalBicategoryWeak` (Stay's data and axioms, the
parent) together with the seventeen `Prop` normalizations of a Gray monoid (Schommer-Pries, Definition 2.26): a strict 2-category, `⊗`
strictly unitary and cubical, the associator and unitors casts, the pentagonator and 2-unitors identities. Every field of the parent is
reachable under this class's name (`MonoidalBicategory.pentagonator`, …; `export` in `Cattrace.Bicategory.Monoidal.Weak.Basic`). -/
class MonoidalBicategory (B : Type u) [Bicategory.{w, v} B] extends MonoidalBicategoryWeak B where
  /- ### The quasistrict normalizations: a Gray monoid (Schommer-Pries, Definition 2.26; the human's ruling of
  2026-10-30 on `coord/HUMAN.md` question 1; `coord/changes/quasistrict.md` §3, §6.1). Every field below is a `Prop`
  about the data above; none is an instance or a simp lemma (the instances on demand are in
  `Cattrace.Bicategory.Monoidal.Quasistrict`). The field names are those of `Cattrace.IsGrayMonoid` where the
  statement is the same. -/
  /-- (SP 2.26 (1)) The underlying bicategory is a strict 2-category (Schommer-Pries, Definition 2.26 (1), "`M` is a strict
  2-category"; Gurski: a Gray monoid is a monoid in the category `Gray` of 2-categories). A field, not a parent:
  the instance is the scoped `Cattrace.Quasistrict.toStrict` of the tool module, or
  `attribute [local instance] Cattrace.MonoidalBicategory.strict`. -/
  strict : Bicategory.Strict B
  /-- (SP 2.26 (3)) `⊗` is strictly unitary: `U_X ⊗ U_Y = U_{X ⊗ Y}` (Schommer-Pries, Definition 2.26 (3) and the sentence
  after it, "the normalization axioms imply that `φ^⊗_{(a,a')}` is also an identity"; Gurski's cubical functor
  condition `⊗(1, 1) = 1`). -/
  tensor_map_id (P : B × B) : (tensorFun B).map (𝟙 P) = 𝟙 ((tensorFun B).obj P)
  /-- (SP 2.26 (3)) The unit constraint `ι = tensor.mapId` is the corresponding cast. -/
  tensor_mapId_eqToIso (P : B × B) : (tensorFun B).mapId P = eqToIso (tensor_map_id P)
  /-- (SP 2.26 (3)) `⊗` is cubical, first half (Schommer-Pries, Definition 2.26 (3): the tensorator
  `φ^⊗_{(f,f'),(g,g')} : (f ⊗ f') ∘ (g ⊗ g') → (f ∘ g) ⊗ (f' ∘ g')` is an identity when `f` is an identity; in
  diagrammatic order the later map's left component): the 1-cell equation
  `(g ⊗ g') ⊙ (U_{X'} ⊗ f') = (g ⊙ U_{X'}) ⊗ (g' ⊙ f')` ... -/
  tensorHom_cubical_fst {X X' Y Y' Y'' : B} (g : X ⟶ X') (g' : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    (tensorFun B).map ((g ×ₘ g') ≫ (𝟙 X' ×ₘ f')) = (g ⊗ₘ g') ≫ (𝟙 X' ⊗ₘ f')
  /-- (SP 2.26 (3)) ... and the tensorator at `(g, g'), (U_{X'}, f')` is the cast. -/
  tensor_mapComp_cubical_fst {X X' Y Y' Y'' : B} (g : X ⟶ X') (g' : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    (tensorFun B).mapComp (g ×ₘ g') (𝟙 X' ×ₘ f') = eqToIso (tensorHom_cubical_fst g g' f')
  /-- (SP 2.26 (3)) `⊗` is cubical, second half (Schommer-Pries: `g'` an identity, the earlier map's right component):
  `(g ⊗ U_Y) ⊙ (f ⊗ f') = (g ⊙ f) ⊗ (U_Y ⊙ f')` ... Together with the first half, in the strict 2-category `B`,
  `h ⊗ₘ k = (h ⊗ₘ 𝟙) ≫ (𝟙 ⊗ₘ k)`: Pstrągowski's "first the maps on the left" convention (line 207); the special
  cases with both right (left) components identities are `IsGrayMonoid.tensorHom_id_comp` (`tensorHom_comp_id`). -/
  tensorHom_cubical_snd {X X' X'' Y Y' : B} (g : X ⟶ X') (f : X' ⟶ X'') (f' : Y ⟶ Y') :
    (tensorFun B).map ((g ×ₘ 𝟙 Y) ≫ (f ×ₘ f')) = (g ⊗ₘ 𝟙 Y) ≫ (f ⊗ₘ f')
  /-- (SP 2.26 (3)) ... and the tensorator at `(g, U_Y), (f, f')` is the cast. -/
  tensor_mapComp_cubical_snd {X X' X'' Y Y' : B} (g : X ⟶ X') (f : X' ⟶ X'') (f' : Y ⟶ Y') :
    (tensorFun B).mapComp (g ×ₘ 𝟙 Y) (f ×ₘ f') = eqToIso (tensorHom_cubical_snd g f f')
  /-- (SP 2.26 (2)) Strict associativity of `⊗`: the pseudofunctors `⊗ ∘ (⊗ × 1)` and `⊗ ∘ (1 × ⊗)` on `B × B × B` are equal
  (on 0-cells, 1-cells, 2-cells and constraint cells; Schommer-Pries, Definition 2.26 (2), "`α` is an identity": an
  identity pseudonatural transformation exists only between equal pseudofunctors). -/
  assocSource_eq : assocSource B (tensorFun B) = assocTarget B (tensorFun B)
  /-- (SP 2.26 (2)) Strict left unitality of `⊗`: the pseudofunctor `X ↦ I ⊗ X` is the identity ("`ℓ` is an identity"). -/
  leftUnitSource_eq : leftUnitSource B (tensorFun B) (unitObj B) = CategoryTheory.Pseudofunctor.id B
  /-- (SP 2.26 (2)) Strict right unitality of `⊗`: the pseudofunctor `X ↦ X ⊗ I` is the identity ("`r` is an identity"). -/
  rightUnitSource_eq : rightUnitSource B (tensorFun B) (unitObj B) = CategoryTheory.Pseudofunctor.id B
  /-- (SP 2.26 (2)) The associator `a` is the identity adjoint equivalence transported along `assocSource_eq`
  (Schommer-Pries, Definition 2.26 (2): "`α` ... identities. Moreover the inverse adjoint equivalences `α^*` ... are
  also identities with trivial adjunction data"): its components, its naturality 2-cells, its unit and its counit
  are casts (`Cattrace.Pseudofunctor.AdjEquiv.castId_homApp`, ...). -/
  assocEquiv_eq : assocEquiv B = Pseudofunctor.AdjEquiv.castId assocSource_eq
  /-- (SP 2.26 (2)) The left unitor `L` is the identity adjoint equivalence transported along `leftUnitSource_eq`. -/
  lunitEquiv_eq : lunitEquiv B = Pseudofunctor.AdjEquiv.castId leftUnitSource_eq
  /-- (SP 2.26 (2)) The right unitor `R` is the identity adjoint equivalence transported along `rightUnitSource_eq`. -/
  runitEquiv_eq : runitEquiv B = Pseudofunctor.AdjEquiv.castId rightUnitSource_eq
  /-- (SP 2.26 (2)) The pentagonator `π` is the identity modification: its components are the casts between the (equal)
  1-cells `pentSrc` and `pentTgt` (Schommer-Pries, Definition 2.26 (2), "`π` ... identities"; Mathlib's `Strict`
  pattern `λ_ f = eqToIso (id_comp f)`). The equation `pentSrc = pentTgt` is derivable from `assocEquiv_eq` and
  `tensor_map_id`, hence the `∃` form; the closed form `pentagonator_eqToIso : π = eqToIso (pentSrc_eq_pentTgt ..)` is
  Gray.lean's derived lemma, whence the field's name. -/
  pentagonator_exists_eqToIso (X Y Z W : B) :
    ∃ h : pentSrc X Y Z W = pentTgt X Y Z W, pentagonator X Y Z W = eqToIso h
  /-- (SP 2.26 (2)) The left 2-unitor `λ` is the identity modification. -/
  leftTwoUnitor_exists_eqToIso (X Y : B) :
    ∃ h : leftTwoUnitorSrc X Y = leftTwoUnitorTgt X Y, leftTwoUnitor X Y = eqToIso h
  /-- (SP 2.26 (2)) The middle 2-unitor `μ` is the identity modification. -/
  middleTwoUnitor_exists_eqToIso (X Y : B) :
    ∃ h : middleTwoUnitorSrc X Y = middleTwoUnitorTgt X Y, middleTwoUnitor X Y = eqToIso h
  /-- (SP 2.26 (2)) The right 2-unitor `ρ` is the identity modification. -/
  rightTwoUnitor_exists_eqToIso (X Y : B) :
    ∃ h : rightTwoUnitorSrc X Y = rightTwoUnitorTgt X Y, rightTwoUnitor X Y = eqToIso h

/-! #### Instance paths (G1, 2026-11-12, measured on the smoke of the set). Each quasistrict class extends the quasistrict level
below as its subobject (the chain of projections every landed module elaborates with stays as it was) and its weak twin as a copied
parent; the projection to the weak twin is given priority 1100 so that a weak-level instance is always resolved by descending the
quasistrict chain to the goal's level and stepping to the twin there — the path a lemma stated at a lower quasistrict level carries
internally. With the default order Lean descends the weak chain instead, the two spellings of one instance meet in `rw`/`simp`, and
`whnf` paid for it (two heartbeat timeouts in ThreeBlockBraiding and Quasistrict before the attribute). -/

attribute [instance 1100] MonoidalBicategory.toMonoidalBicategoryWeak

namespace MonoidalBicategory

section StrictObjects

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-! ### Strictness on 0-cells (the four equations the braided fields are stated with; moved from `Gray`, names
unchanged; no simp attribute) -/

/-- `(X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)` (quasistrict: `assocSource_eq`, `leftUnitSource_eq`, `rightUnitSource_eq`). -/
theorem tensorObj_assoc (X Y Z : B) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
  Pseudofunctor.obj_congr MonoidalBicategory.assocSource_eq (X, Y, Z)

/-- `I ⊗ X = X` (quasistrict: `assocSource_eq`, `leftUnitSource_eq`, `rightUnitSource_eq`). -/
theorem unit_tensorObj (X : B) : unitObj B ⊗ X = X :=
  Pseudofunctor.obj_congr MonoidalBicategory.leftUnitSource_eq X

/-- `X ⊗ I = X` (quasistrict: `assocSource_eq`, `leftUnitSource_eq`, `rightUnitSource_eq`). -/
theorem tensorObj_unit (X : B) : X ⊗ unitObj B = X :=
  Pseudofunctor.obj_congr MonoidalBicategory.rightUnitSource_eq X

/-- `((X ⊗ Y) ⊗ Z) ⊗ W = X ⊗ (Y ⊗ (Z ⊗ W))` (quasistrict: `assocSource_eq`, `leftUnitSource_eq`, `rightUnitSource_eq`). -/
theorem tensorObj_assoc₄ (X Y Z W : B) : ((X ⊗ Y) ⊗ Z) ⊗ W = X ⊗ (Y ⊗ (Z ⊗ W)) := by
  rw [tensorObj_assoc, tensorObj_assoc]

end StrictObjects

end MonoidalBicategory

end Cattrace
