import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.ComponentModification

/-!
# The modification axioms of the structure cells of a (braided) monoidal bicategory, at one 1-cell

DAG node `lem_monoidal_bicategory_modification_axioms`. The 2-cell data of a monoidal bicategory
(`Cattrace.MonoidalBicategory`, `def_monoidal_bicategory`: the units and counits of the pseudonatural
adjoint equivalences `a`, `L`, `R`, the pentagonator `π` and the 2-unitors `λ`, `μ`, `ρ`) and of a
braided one (`Cattrace.BraidedMonoidalBicategoryHexStruct`, `def_braided_monoidal_bicategory`: the unit
and counit of `b`, the hexagon modifications `R`, `S`) are modifications, and the library states their
modification axioms by components, with the naturality squares of the source and target
transformations written out by `compNat`, `whiskerNatLeft`, `whiskerNatRight`. This module restates
every one of them in the `IsModif` form of `Cattrace.Bicategory.ComponentModification`
(`lem_component_modification_calculus`), so that the calculus there assembles them, and adds the three
kinds of derived facts that the composites of `lem_braiding_unit` and `lem_braiding_unit_modifications`
need:

* **Bridging** (`whiskerNatLeft_eq_postNat`, `whiskerNatRight_eq_postNat`, `postNat_tensorLeft`,
  `postNat_tensorRight`, `postNat_leftUnitSource`, `postNat_rightUnitSource`, `postNat_braidTarget`):
  the naturality squares `whiskerNatLeft f n`, `whiskerNatRight n k` of `Cattrace.Bicategory.Monoidal.Basic`
  are `postNat` of `⊗` at the product square (as the same term), the squares carried through the
  pseudofunctors `I ⊗ −`, `− ⊗ I` (`def_tensor_with_0_cell`; the sources of `L`, `R`) are
  `whiskerNatLeft (𝟙 I)`, `whiskerNatRight _ (𝟙 I)` (by `λ_ (𝟙 I) = ρ_ (𝟙 I)`), and a square carried
  through `⊗ ∘ swap` (the target of `b`) is the swapped square carried through `⊗`.
* **Units and counits** (`assocUnit_isModif`, `assocCounit_isModif`, `lunitUnit_isModif`,
  `lunitCounit_isModif`, `runitUnit_isModif`, `runitCounit_isModif`, `braidUnit_isModif`,
  `braidCounit_isModif`): instances of `AdjEquiv.unitApp_isModif`, `counitApp_isModif`, with the
  naturality squares of `a`, `a^•`, `L`, `R`, `b`, `b^•` and the 1-cells `f ⊗ (g ⊗ h)`, `𝟙 I ⊗ g`, ...
* **The 2-cells of the definitions** (`pentagonator_isModif`, `leftTwoUnitor_isModif`,
  `middleTwoUnitor_isModif`, `rightTwoUnitor_isModif`, `hexR_isModif`, `hexS_isModif`): the axioms
  `pentagonator_naturality`, ..., `hexagonS_naturality` as `IsModif` between the `*SrcNat` and `*TgtNat`
  squares of the definitions.
* **Interchangers** (`lunitNat_interchange`, `runitNat_interchange`, `braidNat_interchange`): the
  pseudonaturality 2-cells of `L`, `R`, `b` at the two sides of any square, `IsModif.interchange` with
  the bridging applied.
* **Whiskered units** (`whiskerLeftEquivUnit_hom_eq`, `whiskerLeftEquivUnit_isModif`,
  `whiskerRightEquivUnit_hom_eq`, `whiskerRightEquivUnit_isModif`): the unit of the whiskered adjoint
  equivalence `𝟙 W ⊗ₘ s`, `s ⊗ₘ 𝟙 W` of `Cattrace.Bicategory.Monoidal.Basic` is the pseudofunctor `W ⊗ −`,
  `− ⊗ W` applied to the unit of `s`, conjugated by its unit and composition constraints, so it satisfies
  the axiom (`IsModif.mapId`, `IsModif.map₂`, `IsModif.mapComp`) as soon as the unit of `s` does.
* **Whiskered counits** (`whiskerLeftEquivCounit_isModif`, `whiskerRightEquivCounit_isModif`, namespace
  `Cattrace.BraidedMonoidalBicategory`, under `[MonoidalBicategoryWeak B]`): the counit twins, with the 1-cell of the
  whiskering factor allowed to vary (`w : W ⟶ W'` in `whiskerNatLeft w n`); moved here from `ThreeBlockBraiding`.

Conventions are those of `Cattrace.Bicategory.Monoidal.Basic`: composition is diagrammatic, `f ≫ g` =
"`f` then `g`"; in `IsModif n n' θ θ'`, `θ` is the component at the target of the 1-cell and `θ'` at its
source. Sources: Stay, `ccb.tex` lines 690-1180 (the data and their axioms; the adjoint equivalences
`a`, `L`, `R`, `b` at lines 700-702, 838-840, 1119, the 2-unitors 843-873, the hexagons 1142-1180);
Johnson–Yau, `tricat.tex`, section `sec:whiskering` (whiskering a transformation with a pseudofunctor);
Mathlib's `Bicategory.unitors_equal`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

section Bridging

variable [MonoidalBicategoryStruct B]

/-- `whiskerNatLeft g n` is `⊗` applied to the product square `(ρ_ g ≪≫ (λ_ g).symm, n)`, as the same
term (`def_pseudonatural_transformation_whisker` (ii) for `H = ⊗`). -/
theorem whiskerNatLeft_eq_postNat {A A' : B} (g : A ⟶ A') {Y Y' Z Z' : B} {x : Y ⟶ Y'} {s' : Y' ⟶ Z'}
    {s : Y ⟶ Z} {y : Z ⟶ Z'} (n : x ≫ s' ≅ s ≫ y) :
    whiskerNatLeft g n = postNat (tensorFun B) (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) n) := rfl

/-- `whiskerNatRight n k` is `⊗` applied to the product square `(n, ρ_ k ≪≫ (λ_ k).symm)`, as the same
term. -/
theorem whiskerNatRight_eq_postNat {Y Y' Z Z' : B} {x : Y ⟶ Y'} {s' : Y' ⟶ Z'} {s : Y ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) {D D' : B} (k : D ⟶ D') :
    whiskerNatRight n k = postNat (tensorFun B) (Iso.prod n (ρ_ k ≪≫ (λ_ k).symm)) := rfl

/-- A square carried through `Y ⊗ − = tensorLeft Y` (`def_tensor_with_0_cell`) is `whiskerNatLeft (𝟙 Y)`
of it: the composition constraint of `Y ⊗ −` is written with `ρ_ (𝟙 Y)` (`tensorLeft_mapComp`) where
`whiskerNatLeft` has `ρ_ (𝟙 Y) ≪≫ (λ_ (𝟙 Y)).symm`, and `(λ_ (𝟙 Y)).inv = (ρ_ (𝟙 Y)).inv`
(`unitors_inv_equal`). -/
theorem postNat_tensorLeft (Y : B) {A A' Z Z' : B} {x : A ⟶ A'} {s' : A' ⟶ Z'} {s : A ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) : postNat (tensorLeft Y) n = whiskerNatLeft (𝟙 Y) n := by
  ext
  show (((tensorFun B).mapComp (𝟙 Y ×ₘ x) (𝟙 Y ×ₘ s')).inv ≫
        (tensorFun B).map₂ ((ρ_ (𝟙 Y)).hom ×ₘ 𝟙 (x ≫ s'))) ≫
      ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ n.hom) ≫
        ((tensorFun B).map₂ ((ρ_ (𝟙 Y)).inv ×ₘ 𝟙 (s ≫ y)) ≫
          ((tensorFun B).mapComp (𝟙 Y ×ₘ s) (𝟙 Y ×ₘ y)).hom)) =
    ((tensorFun B).mapComp (𝟙 Y ×ₘ x) (𝟙 Y ×ₘ s')).inv ≫
      ((tensorFun B).map₂ (((ρ_ (𝟙 Y)).hom ≫ (λ_ (𝟙 Y)).inv) ×ₘ n.hom) ≫
        ((tensorFun B).mapComp (𝟙 Y ×ₘ s) (𝟙 Y ×ₘ y)).hom)
  have e : ((ρ_ (𝟙 Y)).hom ×ₘ 𝟙 (x ≫ s')) ≫ (𝟙 (𝟙 Y) ×ₘ n.hom) ≫ ((ρ_ (𝟙 Y)).inv ×ₘ 𝟙 (s ≫ y)) =
      ((ρ_ (𝟙 Y)).hom ≫ (λ_ (𝟙 Y)).inv) ×ₘ n.hom := by
    rw [unitors_inv_equal]
    refine Prod.ext ?_ ?_
    · show (ρ_ (𝟙 Y)).hom ≫ 𝟙 (𝟙 Y) ≫ (ρ_ (𝟙 Y)).inv = (ρ_ (𝟙 Y)).hom ≫ (ρ_ (𝟙 Y)).inv
      simp
    · show 𝟙 (x ≫ s') ≫ n.hom ≫ 𝟙 (s ≫ y) = n.hom
      simp
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc]
  rw [e]

/-- A square carried through `− ⊗ Y = tensorRight Y` is `whiskerNatRight _ (𝟙 Y)` of it (the
composition constraint of `− ⊗ Y` is written with `λ_ (𝟙 Y)`, `tensorRight_mapComp`; `unitors_equal`,
`unitors_inv_equal`). -/
theorem postNat_tensorRight (Y : B) {A A' Z Z' : B} {x : A ⟶ A'} {s' : A' ⟶ Z'} {s : A ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) : postNat (tensorRight Y) n = whiskerNatRight n (𝟙 Y) := by
  ext
  show (((tensorFun B).mapComp (x ×ₘ 𝟙 Y) (s' ×ₘ 𝟙 Y)).inv ≫
        (tensorFun B).map₂ (𝟙 (x ≫ s') ×ₘ (λ_ (𝟙 Y)).hom)) ≫
      ((tensorFun B).map₂ (n.hom ×ₘ 𝟙 (𝟙 Y)) ≫
        ((tensorFun B).map₂ (𝟙 (s ≫ y) ×ₘ (λ_ (𝟙 Y)).inv) ≫
          ((tensorFun B).mapComp (s ×ₘ 𝟙 Y) (y ×ₘ 𝟙 Y)).hom)) =
    ((tensorFun B).mapComp (x ×ₘ 𝟙 Y) (s' ×ₘ 𝟙 Y)).inv ≫
      ((tensorFun B).map₂ (n.hom ×ₘ ((ρ_ (𝟙 Y)).hom ≫ (λ_ (𝟙 Y)).inv)) ≫
        ((tensorFun B).mapComp (s ×ₘ 𝟙 Y) (y ×ₘ 𝟙 Y)).hom)
  have e : (𝟙 (x ≫ s') ×ₘ (λ_ (𝟙 Y)).hom) ≫ (n.hom ×ₘ 𝟙 (𝟙 Y)) ≫ (𝟙 (s ≫ y) ×ₘ (λ_ (𝟙 Y)).inv) =
      n.hom ×ₘ ((ρ_ (𝟙 Y)).hom ≫ (λ_ (𝟙 Y)).inv) := by
    simp only [unitors_equal, unitors_inv_equal]
    refine Prod.ext ?_ ?_
    · show 𝟙 (x ≫ s') ≫ n.hom ≫ 𝟙 (s ≫ y) = n.hom
      simp
    · show (ρ_ (𝟙 Y)).hom ≫ 𝟙 (𝟙 Y) ≫ (ρ_ (𝟙 Y)).inv = (ρ_ (𝟙 Y)).hom ≫ (ρ_ (𝟙 Y)).inv
      simp
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc]
  rw [e]

/-- `postNat_tensorLeft` for the source `leftUnitSource B ⊗ I = I ⊗ −` of the left unitor, as it appears
in the naturality squares of `L`. -/
theorem postNat_leftUnitSource {A A' Z Z' : B} {x : A ⟶ A'} {s' : A' ⟶ Z'} {s : A ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    postNat (leftUnitSource B (tensorFun B) (unitObj B)) n = whiskerNatLeft (𝟙 (unitObj B)) n :=
  postNat_tensorLeft (unitObj B) n

/-- `postNat_tensorRight` for the source `rightUnitSource B ⊗ I = − ⊗ I` of the right unitor. -/
theorem postNat_rightUnitSource {A A' Z Z' : B} {x : A ⟶ A'} {s' : A' ⟶ Z'} {s : A ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    postNat (rightUnitSource B (tensorFun B) (unitObj B)) n = whiskerNatRight n (𝟙 (unitObj B)) :=
  postNat_tensorRight (unitObj B) n

end Bridging

section Equivalences

variable [MonoidalBicategoryStruct B]

/-- The unit `η^a : 𝟙 ≅ a ⊙ a^•` of the associator at the 1-cell `(f, g, h)` satisfies the axiom from
`idNat ((f ⊗ g) ⊗ h)` to `compNat (assocNat f g h) (assocInvNat f g h)`. -/
theorem assocUnit_isModif {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    IsModif (idNat ((f ⊗ₘ g) ⊗ₘ h)) (compNat (assocNat f g h) (assocInvNat f g h))
      (assocUnit X' Y' Z').hom (assocUnit X Y Z).hom :=
  Pseudofunctor.AdjEquiv.unitApp_isModif (assocEquiv B) (f ×ₘ (g ×ₘ h))

/-- The counit `ε^a : a^• ⊙ a ≅ 𝟙` of the associator at `(f, g, h)` satisfies the axiom from
`compNat (assocInvNat f g h) (assocNat f g h)` to `idNat (f ⊗ (g ⊗ h))`. -/
theorem assocCounit_isModif {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    IsModif (compNat (assocInvNat f g h) (assocNat f g h)) (idNat (f ⊗ₘ (g ⊗ₘ h)))
      (assocCounit X' Y' Z').hom (assocCounit X Y Z).hom :=
  Pseudofunctor.AdjEquiv.counitApp_isModif (assocEquiv B) (f ×ₘ (g ×ₘ h))

/-- The unit `η^L : 𝟙 ≅ L ⊙ L^•` of the left unitor at `g` satisfies the axiom from `idNat (𝟙 I ⊗ g)` to
`compNat (lunitNat g) (L^•)_g`. -/
theorem lunitUnit_isModif {A A' : B} (g : A ⟶ A') :
    IsModif (idNat (𝟙 (unitObj B) ⊗ₘ g)) (compNat (lunitNat g) ((lunitEquiv B).inv.naturality g))
      (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) A').hom
      (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) A).hom :=
  Pseudofunctor.AdjEquiv.unitApp_isModif (lunitEquiv B) g

/-- The counit `ε^L : L^• ⊙ L ≅ 𝟙` of the left unitor at `g` satisfies the axiom from
`compNat (L^•)_g (lunitNat g)` to `idNat g`. -/
theorem lunitCounit_isModif {A A' : B} (g : A ⟶ A') :
    IsModif (compNat ((lunitEquiv B).inv.naturality g) (lunitNat g)) (idNat g)
      (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) A').hom
      (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) A).hom :=
  Pseudofunctor.AdjEquiv.counitApp_isModif (lunitEquiv B) g

/-- The unit `η^R : 𝟙 ≅ R ⊙ R^•` of the right unitor at `g` satisfies the axiom from `idNat (g ⊗ 𝟙 I)` to
`compNat (runitNat g) (R^•)_g`. -/
theorem runitUnit_isModif {A A' : B} (g : A ⟶ A') :
    IsModif (idNat (g ⊗ₘ 𝟙 (unitObj B))) (compNat (runitNat g) ((runitEquiv B).inv.naturality g))
      (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) A').hom
      (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) A).hom :=
  Pseudofunctor.AdjEquiv.unitApp_isModif (runitEquiv B) g

/-- The counit `ε^R : R^• ⊙ R ≅ 𝟙` of the right unitor at `g` satisfies the axiom from
`compNat (R^•)_g (runitNat g)` to `idNat g`. -/
theorem runitCounit_isModif {A A' : B} (g : A ⟶ A') :
    IsModif (compNat ((runitEquiv B).inv.naturality g) (runitNat g)) (idNat g)
      (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) A').hom
      (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) A).hom :=
  Pseudofunctor.AdjEquiv.counitApp_isModif (runitEquiv B) g

/-- The interchanger of `L` with a square `m : a ≫ g' ≅ g ≫ b`: `L_{g'}` and `L_g` satisfy the axiom from
`compNat (whiskerNatLeft (𝟙 I) m) (lunitNat b)` to `compNat (lunitNat a) m`
(`IsModif.interchange` for `L`, with `postNat_leftUnitSource` and `postNat_id`). -/
theorem lunitNat_interchange {A A' Z Z' : B} {a : A ⟶ A'} {g' : A' ⟶ Z'} {g : A ⟶ Z} {b : Z ⟶ Z'}
    (m : a ≫ g' ≅ g ≫ b) :
    IsModif (compNat (whiskerNatLeft (𝟙 (unitObj B)) m) (lunitNat b)) (compNat (lunitNat a) m)
      (lunitNat g').hom (lunitNat g).hom := by
  have h := IsModif.interchange (lunitEquiv B).hom m
  rw [postNat_id, postNat_leftUnitSource] at h
  exact h

/-- The interchanger of `R` with a square `m`: `R_{g'}` and `R_g` satisfy the axiom from
`compNat (whiskerNatRight m (𝟙 I)) (runitNat b)` to `compNat (runitNat a) m`. -/
theorem runitNat_interchange {A A' Z Z' : B} {a : A ⟶ A'} {g' : A' ⟶ Z'} {g : A ⟶ Z} {b : Z ⟶ Z'}
    (m : a ≫ g' ≅ g ≫ b) :
    IsModif (compNat (whiskerNatRight m (𝟙 (unitObj B))) (runitNat b)) (compNat (runitNat a) m)
      (runitNat g').hom (runitNat g).hom := by
  have h := IsModif.interchange (runitEquiv B).hom m
  rw [postNat_id, postNat_rightUnitSource] at h
  exact h

/-- The unit `whiskerLeftEquivUnit W η` of the whiskered adjoint equivalence `𝟙 W ⊗ₘ s` is the
pseudofunctor `W ⊗ −` applied to `η`, conjugated by its unit and composition constraints:
`(W ⊗ −)⁻¹_Y ; (W ⊗ −)(η) ; (W ⊗ −)_{s,s'}` (`tensorLeft_mapId`, `tensorLeft_mapComp_eq`). -/
theorem whiskerLeftEquivUnit_hom_eq (W : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    (whiskerLeftEquivUnit W η).hom =
      ((tensorLeft W).mapId Y).inv ≫ (tensorLeft W).map₂ η.hom ≫ ((tensorLeft W).mapComp s s').hom := by
  rw [tensorLeft_mapId, tensorLeft_mapComp_eq]
  rfl

/-- The unit of the whiskered adjoint equivalence `𝟙 W ⊗ₘ s` satisfies the axiom from `idNat (𝟙 W ⊗ g)`
to `compNat (whiskerNatLeft (𝟙 W) n) (whiskerNatLeft (𝟙 W) n')` as soon as the unit `η` of `s`
satisfies it from `idNat g` to `compNat n n'` (`IsModif.mapId`, `IsModif.map₂`, `IsModif.mapComp` for
`W ⊗ −`, with `postNat_tensorLeft`). -/
theorem whiskerLeftEquivUnit_isModif {Y Y' Z Z' : B} {g : Y ⟶ Y'} {k : Z ⟶ Z'} {s : Y ⟶ Z} {s' : Z ⟶ Y}
    {s₁ : Y' ⟶ Z'} {s₁' : Z' ⟶ Y'} {η : 𝟙 Y ≅ s ≫ s'} {η₁ : 𝟙 Y' ≅ s₁ ≫ s₁'} {n : g ≫ s₁ ≅ s ≫ k}
    {n' : k ≫ s₁' ≅ s' ≫ g} (h : IsModif (idNat g) (compNat n n') η₁.hom η.hom) (W : B) :
    IsModif (idNat (𝟙 W ⊗ₘ g)) (compNat (whiskerNatLeft (𝟙 W) n) (whiskerNatLeft (𝟙 W) n'))
      (whiskerLeftEquivUnit W η₁).hom (whiskerLeftEquivUnit W η).hom := by
  have H := (IsModif.mapId (tensorLeft W) g).symm.comp ((h.map₂ (tensorLeft W)).comp
    (IsModif.mapComp (tensorLeft W) n n'))
  rw [postNat_tensorLeft, postNat_tensorLeft] at H
  rw [whiskerLeftEquivUnit_hom_eq, whiskerLeftEquivUnit_hom_eq]
  exact H

/-- The unit `whiskerRightEquivUnit η W` of the whiskered adjoint equivalence `s ⊗ₘ 𝟙 W` (the
`η^{b⊗I}` of `lem_braiding_unit`) is the pseudofunctor `− ⊗ W` applied to `η`, conjugated by its unit
and composition constraints (`tensorRight_mapId`, `tensorRight_mapComp_eq`). -/
theorem whiskerRightEquivUnit_hom_eq {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') (W : B) :
    (whiskerRightEquivUnit η W).hom =
      ((tensorRight W).mapId Y).inv ≫ (tensorRight W).map₂ η.hom ≫
        ((tensorRight W).mapComp s s').hom := by
  rw [tensorRight_mapId, tensorRight_mapComp_eq]
  rfl

/-- The unit of the whiskered adjoint equivalence `s ⊗ₘ 𝟙 W` satisfies the axiom from `idNat (g ⊗ 𝟙 W)`
to `compNat (whiskerNatRight n (𝟙 W)) (whiskerNatRight n' (𝟙 W))` as soon as the unit `η` of `s` satisfies
it from `idNat g` to `compNat n n'`. -/
theorem whiskerRightEquivUnit_isModif {Y Y' Z Z' : B} {g : Y ⟶ Y'} {k : Z ⟶ Z'} {s : Y ⟶ Z} {s' : Z ⟶ Y}
    {s₁ : Y' ⟶ Z'} {s₁' : Z' ⟶ Y'} {η : 𝟙 Y ≅ s ≫ s'} {η₁ : 𝟙 Y' ≅ s₁ ≫ s₁'} {n : g ≫ s₁ ≅ s ≫ k}
    {n' : k ≫ s₁' ≅ s' ≫ g} (h : IsModif (idNat g) (compNat n n') η₁.hom η.hom) (W : B) :
    IsModif (idNat (g ⊗ₘ 𝟙 W)) (compNat (whiskerNatRight n (𝟙 W)) (whiskerNatRight n' (𝟙 W)))
      (whiskerRightEquivUnit η₁ W).hom (whiskerRightEquivUnit η W).hom := by
  have H := (IsModif.mapId (tensorRight W) g).symm.comp ((h.map₂ (tensorRight W)).comp
    (IsModif.mapComp (tensorRight W) n n'))
  rw [postNat_tensorRight, postNat_tensorRight] at H
  rw [whiskerRightEquivUnit_hom_eq, whiskerRightEquivUnit_hom_eq]
  exact H

end Equivalences

section TwoCells

variable [MonoidalBicategoryWeak B]

/-- The modification axiom of the pentagonator `π` (`pentagonator_naturality`) as `IsModif`. -/
theorem pentagonator_isModif {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (k : W ⟶ W') :
    IsModif (pentSrcNat f g h k) (pentTgtNat f g h k) (pentagonator X' Y' Z' W').hom
      (pentagonator X Y Z W).hom :=
  MonoidalBicategory.pentagonator_naturality f g h k

/-- The modification axiom of the left 2-unitor `λ` (`leftTwoUnitor_naturality`) as `IsModif`. -/
theorem leftTwoUnitor_isModif {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    IsModif (leftTwoUnitorSrcNat f g) (leftTwoUnitorTgtNat f g) (leftTwoUnitor X' Y').hom
      (leftTwoUnitor X Y).hom :=
  MonoidalBicategory.leftTwoUnitor_naturality f g

/-- The modification axiom of the middle 2-unitor `μ` (`middleTwoUnitor_naturality`) as `IsModif`. -/
theorem middleTwoUnitor_isModif {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    IsModif (middleTwoUnitorSrcNat f g) (middleTwoUnitorTgtNat f g) (middleTwoUnitor X' Y').hom
      (middleTwoUnitor X Y).hom :=
  MonoidalBicategory.middleTwoUnitor_naturality f g

/-- The modification axiom of the right 2-unitor `ρ` (`rightTwoUnitor_naturality`) as `IsModif`. -/
theorem rightTwoUnitor_isModif {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    IsModif (rightTwoUnitorSrcNat f g) (rightTwoUnitorTgtNat f g) (rightTwoUnitor X' Y').hom
      (rightTwoUnitor X Y).hom :=
  MonoidalBicategory.rightTwoUnitor_naturality f g

end TwoCells

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

section Braiding

variable [BraidedMonoidalBicategoryStructWeak B]

/-- A product square `(n₁, n₂)` carried through `⊗ ∘ swap` (the target `braidTarget` of the braiding)
is the swapped square `(n₂, n₁)` carried through `⊗`: the composition constraint of `swap` is an
`eqToIso` of a reflexive equation. -/
theorem postNat_braidTarget {A₁ A₁' Z₁ Z₁' A₂ A₂' Z₂ Z₂' : B} {x₁ : A₁ ⟶ A₁'} {s₁' : A₁' ⟶ Z₁'}
    {s₁ : A₁ ⟶ Z₁} {y₁ : Z₁ ⟶ Z₁'} {x₂ : A₂ ⟶ A₂'} {s₂' : A₂' ⟶ Z₂'} {s₂ : A₂ ⟶ Z₂} {y₂ : Z₂ ⟶ Z₂'}
    (n₁ : x₁ ≫ s₁' ≅ s₁ ≫ y₁) (n₂ : x₂ ≫ s₂' ≅ s₂ ≫ y₂) :
    postNat (braidTarget B (tensorFun B))
        (Iso.prod n₁ n₂ : (x₁ ×ₘ x₂) ≫ (s₁' ×ₘ s₂') ≅ (s₁ ×ₘ s₂) ≫ (y₁ ×ₘ y₂)) =
      postNat (tensorFun B) (Iso.prod n₂ n₁ : (x₂ ×ₘ x₁) ≫ (s₂' ×ₘ s₁') ≅ (s₂ ×ₘ s₁) ≫ (y₂ ×ₘ y₁)) := by
  ext
  show (((tensorFun B).mapComp (x₂ ×ₘ x₁) (s₂' ×ₘ s₁')).inv ≫
        (tensorFun B).map₂ (eqToHom (rfl : (x₂ ×ₘ x₁) ≫ (s₂' ×ₘ s₁') = (x₂ ×ₘ x₁) ≫ (s₂' ×ₘ s₁')))) ≫
      ((tensorFun B).map₂ (n₂.hom ×ₘ n₁.hom) ≫
        ((tensorFun B).map₂ (eqToHom (rfl : (s₂ ×ₘ s₁) ≫ (y₂ ×ₘ y₁) = (s₂ ×ₘ s₁) ≫ (y₂ ×ₘ y₁))) ≫
          ((tensorFun B).mapComp (s₂ ×ₘ s₁) (y₂ ×ₘ y₁)).hom)) =
    ((tensorFun B).mapComp (x₂ ×ₘ x₁) (s₂' ×ₘ s₁')).inv ≫
      ((tensorFun B).map₂ (n₂.hom ×ₘ n₁.hom) ≫ ((tensorFun B).mapComp (s₂ ×ₘ s₁) (y₂ ×ₘ y₁)).hom)
  simp only [eqToHom_refl, PrelaxFunctor.map₂_id, Category.id_comp, Category.comp_id]

/-- The unit `η^b : 𝟙 ≅ b ⊙ b^•` of the braiding at the 1-cell `(f, g)` satisfies the axiom from
`idNat (f ⊗ g)` to `compNat (braidNat f g) (braidInvNat f g)`. -/
theorem braidUnit_isModif {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    IsModif (idNat (f ⊗ₘ g)) (compNat (braidNat f g) (braidInvNat f g))
      (braidUnit X' Y').hom (braidUnit X Y).hom :=
  Pseudofunctor.AdjEquiv.unitApp_isModif (braidEquiv B) (f ×ₘ g)

/-- The counit `ε^b : b^• ⊙ b ≅ 𝟙` of the braiding at `(f, g)` satisfies the axiom from
`compNat (braidInvNat f g) (braidNat f g)` to `idNat (g ⊗ f)`. -/
theorem braidCounit_isModif {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    IsModif (compNat (braidInvNat f g) (braidNat f g)) (idNat (g ⊗ₘ f))
      (braidCounit X' Y').hom (braidCounit X Y).hom :=
  Pseudofunctor.AdjEquiv.counitApp_isModif (braidEquiv B) (f ×ₘ g)

/-- The interchanger of `b` with a product square `(m₁, m₂)`: `b_{(g₁',g₂')}` and `b_{(g₁,g₂)}` satisfy the
axiom from `compNat (⊗(m₁, m₂)) (braidNat b₁ b₂)` to `compNat (braidNat a₁ a₂) (⊗(m₂, m₁))`
(`IsModif.interchange` for `b`, with `postNat_braidTarget`; `⊗(m₁, m₂)` is `whiskerNatRight m₁ k` or
`whiskerNatLeft f m₂` when one factor is a unitor square, `whiskerNatLeft_eq_postNat`,
`whiskerNatRight_eq_postNat`). -/
theorem braidNat_interchange {A₁ A₁' Z₁ Z₁' A₂ A₂' Z₂ Z₂' : B} {a₁ : A₁ ⟶ A₁'} {g₁' : A₁' ⟶ Z₁'}
    {g₁ : A₁ ⟶ Z₁} {b₁ : Z₁ ⟶ Z₁'} {a₂ : A₂ ⟶ A₂'} {g₂' : A₂' ⟶ Z₂'} {g₂ : A₂ ⟶ Z₂} {b₂ : Z₂ ⟶ Z₂'}
    (m₁ : a₁ ≫ g₁' ≅ g₁ ≫ b₁) (m₂ : a₂ ≫ g₂' ≅ g₂ ≫ b₂) :
    IsModif (compNat (postNat (tensorFun B) (Iso.prod m₁ m₂)) (braidNat b₁ b₂))
      (compNat (braidNat a₁ a₂) (postNat (tensorFun B) (Iso.prod m₂ m₁)))
      (braidNat g₁' g₂').hom (braidNat g₁ g₂).hom := by
  have h := IsModif.interchange (braidEquiv B).hom
    (Iso.prod m₁ m₂ : (a₁ ×ₘ a₂) ≫ (g₁' ×ₘ g₂') ≅ (g₁ ×ₘ g₂) ≫ (b₁ ×ₘ b₂))
  rw [postNat_braidTarget] at h
  exact h

end Braiding

section Hexagons

variable [BraidedMonoidalBicategoryHexStructWeak B]

/-- The modification axiom of the hexagon modification `R` (`hexagonR_naturality`) as `IsModif`. -/
theorem hexR_isModif {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    IsModif (hexRSrcNat f g h) (hexRTgtNat f g h) (hexR X' Y' Z').hom (hexR X Y Z).hom :=
  BraidedMonoidalBicategoryHexStructWeak.hexagonR_naturality f g h

/-- The modification axiom of the hexagon modification `S` (`hexagonS_naturality`) as `IsModif`. -/
theorem hexS_isModif {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    IsModif (hexSSrcNat f g h) (hexSTgtNat f g h) (hexS X' Y' Z').hom (hexS X Y Z).hom :=
  BraidedMonoidalBicategoryHexStructWeak.hexagonS_naturality f g h

end Hexagons

section WhiskeredCounits

variable [MonoidalBicategoryWeak B] {Y Y' Z Z' W W' : B}

/-- The counit `whiskerLeftEquivCounit W ε : (U_W ⊗ s') ⊙ (U_W ⊗ s) ≅ 𝟙` of the whiskered adjoint equivalence
satisfies the modification axiom at a 1-cell `w : W ⟶ W'` of the whiskering factor and `k : Z ⟶ Z'` of the
other, from `compNat (whiskerNatLeft w n') (whiskerNatLeft w n)` to `idNat (w ⊗ k)`, as soon as the counit `ε`
of `s` satisfies it from `compNat n' n` to `idNat k` (the counit twin of `whiskerLeftEquivUnit_isModif`, with a
varying 1-cell `w`). **Proof.** `whiskerLeftEquivCounit W ε = χ⁻¹ ; (l°_{U_W} ⊗ 1) ; (1 ⊗ ε) ; ι`, and
`whiskerNatLeft w m = postNat ⊗ (idNat w, m)`; so the four factors are `IsModif.mapComp` (inverted),
`IsModif.map₂` of the product squares `(leftUnitor (idNat w), id)` and `(id, h)` of `B × B` (componentwise),
and `IsModif.mapId`, composed. -/
theorem whiskerLeftEquivCounit_isModif {s : Y ⟶ Z} {s' : Z ⟶ Y} {s₁ : Y' ⟶ Z'} {s₁' : Z' ⟶ Y'}
    {ε : s' ≫ s ≅ 𝟙 Z} {ε₁ : s₁' ≫ s₁ ≅ 𝟙 Z'} {g₀ : Y ⟶ Y'} {k : Z ⟶ Z'} {n' : k ≫ s₁' ≅ s' ≫ g₀}
    {n : g₀ ≫ s₁ ≅ s ≫ k} (h : IsModif (compNat n' n) (idNat k) ε₁.hom ε.hom) (w : W ⟶ W') :
    IsModif (compNat (whiskerNatLeft w n') (whiskerNatLeft w n)) (idNat (w ⊗ₘ k))
      (whiskerLeftEquivCounit W' ε₁).hom (whiskerLeftEquivCounit W ε).hom := by
  have h1 := (IsModif.mapComp (tensorFun B)
    (Iso.prod (idNat w) n' : (w ×ₘ k) ≫ (𝟙 W' ×ₘ s₁') ≅ (𝟙 W ×ₘ s') ≫ (w ×ₘ g₀))
    (Iso.prod (idNat w) n : (w ×ₘ g₀) ≫ (𝟙 W' ×ₘ s₁) ≅ (𝟙 W ×ₘ s) ≫ (w ×ₘ k))).symm
  have h2 : IsModif (x := w ×ₘ k) (s := (𝟙 W' ×ₘ s₁') ≫ (𝟙 W' ×ₘ s₁)) (s' := 𝟙 W' ×ₘ (s₁' ≫ s₁))
      (t := (𝟙 W ×ₘ s') ≫ (𝟙 W ×ₘ s)) (t' := 𝟙 W ×ₘ (s' ≫ s)) (y := w ×ₘ k)
      (compNat (Iso.prod (idNat w) n' : (w ×ₘ k) ≫ (𝟙 W' ×ₘ s₁') ≅ (𝟙 W ×ₘ s') ≫ (w ×ₘ g₀))
        (Iso.prod (idNat w) n : (w ×ₘ g₀) ≫ (𝟙 W' ×ₘ s₁) ≅ (𝟙 W ×ₘ s) ≫ (w ×ₘ k)))
      (Iso.prod (idNat w) (compNat n' n))
      ((λ_ (𝟙 W')).hom ×ₘ 𝟙 (s₁' ≫ s₁)) ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (s' ≫ s)) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    · exact (IsModif.leftUnitor (idNat w)).eq
    · show (k ◁ 𝟙 (s₁' ≫ s₁)) ≫ (compNat n' n).hom = (compNat n' n).hom ≫ 𝟙 (s' ≫ s) ▷ k
      simp
  have h3 : IsModif (x := w ×ₘ k) (s := 𝟙 W' ×ₘ (s₁' ≫ s₁)) (s' := 𝟙 W' ×ₘ 𝟙 Z')
      (t := 𝟙 W ×ₘ (s' ≫ s)) (t' := 𝟙 W ×ₘ 𝟙 Z) (y := w ×ₘ k)
      (Iso.prod (idNat w) (compNat n' n)) (idNat (w ×ₘ k))
      (𝟙 (𝟙 W') ×ₘ ε₁.hom) (𝟙 (𝟙 W) ×ₘ ε.hom) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    · show (w ◁ 𝟙 (𝟙 W')) ≫ (idNat w).hom = (idNat w).hom ≫ 𝟙 (𝟙 W) ▷ w
      simp
    · exact h.eq
  have h4 := IsModif.mapId (tensorFun B) (w ×ₘ k)
  have H := h1.comp ((h2.map₂ (tensorFun B)).comp ((h3.map₂ (tensorFun B)).comp h4))
  have e : ∀ (W : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z),
      (whiskerLeftEquivCounit W ε).hom =
        ((tensorFun B).mapComp (𝟙 W ×ₘ s') (𝟙 W ×ₘ s)).inv ≫
          (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (s' ≫ s)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ε.hom) ≫ ((tensorFun B).mapId (W, Z)).hom := by
    intros
    simp only [whiskerLeftEquivCounit, tensorLeftComp, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [e, e]
  exact H

/-- The counit `whiskerRightEquivCounit ε W : (s' ⊗ U_W) ⊙ (s ⊗ U_W) ≅ 𝟙` of the whiskered adjoint equivalence
satisfies the modification axiom at `w : W ⟶ W'` and `k : Z ⟶ Z'`, from
`compNat (whiskerNatRight n' w) (whiskerNatRight n w)` to `idNat (k ⊗ w)`, as soon as `ε` satisfies it from
`compNat n' n` to `idNat k` (the mirror of `whiskerLeftEquivCounit_isModif`; `whiskerRightEquivCounit` is
written with `λ_ (𝟙 W)`, whose axiom is `IsModif.leftUnitor (idNat w)` as well). -/
theorem whiskerRightEquivCounit_isModif {s : Y ⟶ Z} {s' : Z ⟶ Y} {s₁ : Y' ⟶ Z'} {s₁' : Z' ⟶ Y'}
    {ε : s' ≫ s ≅ 𝟙 Z} {ε₁ : s₁' ≫ s₁ ≅ 𝟙 Z'} {g₀ : Y ⟶ Y'} {k : Z ⟶ Z'} {n' : k ≫ s₁' ≅ s' ≫ g₀}
    {n : g₀ ≫ s₁ ≅ s ≫ k} (h : IsModif (compNat n' n) (idNat k) ε₁.hom ε.hom) (w : W ⟶ W') :
    IsModif (compNat (whiskerNatRight n' w) (whiskerNatRight n w)) (idNat (k ⊗ₘ w))
      (whiskerRightEquivCounit ε₁ W').hom (whiskerRightEquivCounit ε W).hom := by
  have h1 := (IsModif.mapComp (tensorFun B)
    (Iso.prod n' (idNat w) : (k ×ₘ w) ≫ (s₁' ×ₘ 𝟙 W') ≅ (s' ×ₘ 𝟙 W) ≫ (g₀ ×ₘ w))
    (Iso.prod n (idNat w) : (g₀ ×ₘ w) ≫ (s₁ ×ₘ 𝟙 W') ≅ (s ×ₘ 𝟙 W) ≫ (k ×ₘ w))).symm
  have h2 : IsModif (x := k ×ₘ w) (s := (s₁' ×ₘ 𝟙 W') ≫ (s₁ ×ₘ 𝟙 W')) (s' := (s₁' ≫ s₁) ×ₘ 𝟙 W')
      (t := (s' ×ₘ 𝟙 W) ≫ (s ×ₘ 𝟙 W)) (t' := (s' ≫ s) ×ₘ 𝟙 W) (y := k ×ₘ w)
      (compNat (Iso.prod n' (idNat w) : (k ×ₘ w) ≫ (s₁' ×ₘ 𝟙 W') ≅ (s' ×ₘ 𝟙 W) ≫ (g₀ ×ₘ w))
        (Iso.prod n (idNat w) : (g₀ ×ₘ w) ≫ (s₁ ×ₘ 𝟙 W') ≅ (s ×ₘ 𝟙 W) ≫ (k ×ₘ w)))
      (Iso.prod (compNat n' n) (idNat w))
      (𝟙 (s₁' ≫ s₁) ×ₘ (λ_ (𝟙 W')).hom) (𝟙 (s' ≫ s) ×ₘ (λ_ (𝟙 W)).hom) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    · show (k ◁ 𝟙 (s₁' ≫ s₁)) ≫ (compNat n' n).hom = (compNat n' n).hom ≫ 𝟙 (s' ≫ s) ▷ k
      simp
    · exact (IsModif.leftUnitor (idNat w)).eq
  have h3 : IsModif (x := k ×ₘ w) (s := (s₁' ≫ s₁) ×ₘ 𝟙 W') (s' := 𝟙 Z' ×ₘ 𝟙 W')
      (t := (s' ≫ s) ×ₘ 𝟙 W) (t' := 𝟙 Z ×ₘ 𝟙 W) (y := k ×ₘ w)
      (Iso.prod (compNat n' n) (idNat w)) (idNat (k ×ₘ w))
      (ε₁.hom ×ₘ 𝟙 (𝟙 W')) (ε.hom ×ₘ 𝟙 (𝟙 W)) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    · exact h.eq
    · show (w ◁ 𝟙 (𝟙 W')) ≫ (idNat w).hom = (idNat w).hom ≫ 𝟙 (𝟙 W) ▷ w
      simp
  have h4 := IsModif.mapId (tensorFun B) (k ×ₘ w)
  have H := h1.comp ((h2.map₂ (tensorFun B)).comp ((h3.map₂ (tensorFun B)).comp h4))
  have e : ∀ {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) (W : B),
      (whiskerRightEquivCounit ε W).hom =
        ((tensorFun B).mapComp (s' ×ₘ 𝟙 W) (s ×ₘ 𝟙 W)).inv ≫
          (tensorFun B).map₂ (𝟙 (s' ≫ s) ×ₘ (λ_ (𝟙 W)).hom) ≫
          (tensorFun B).map₂ (ε.hom ×ₘ 𝟙 (𝟙 W)) ≫ ((tensorFun B).mapId (Z, W)).hom := by
    intros
    simp only [whiskerRightEquivCounit, tensorRightComp, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [e, e]
  exact H

end WhiskeredCounits

end Cattrace.BraidedMonoidalBicategory
