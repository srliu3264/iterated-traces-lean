import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# The sink square at `χ` from its sub-squares: `χ` is a modification in its block variable, and the assembly

Four theorems, proved, no `sorry` (proved by SHEAF G4 hand UG, 2026-12-02): `Cattrace.natPaste_square` for any bicategory, the others in the namespace
`Cattrace.BraidedMonoidalBicategory` over a symmetric weak monoidal bicategory. Throughout, `V`, `R`, `R'` are 0-cells and `e : V ⟶ I`,
`f : R ⊗ R' ⟶ I` arbitrary 1-cells (two sinks; no triangle 2-cell is assumed). Notation: `I` is the unit 0-cell, `U_X` the identity 1-cell of `X`,
`a`, `a•` the associator and its adjoint inverse, `b` the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell, `lunit`, `runit` the
unitors, `u_X = braidUnitUIso X : b_{I,X} ⊙ runit X ≅ lunit X` the unit cell of the braiding (`Cattrace.Bicategory.Monoidal.BraidingUnit`), `ν` the
syllepsis, `⊙` composition in diagrammatic order.

**The letters.** (N-χ) is the proposition `SinkChiSquare e f` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`), the sink square at `χ`: `sinkOverTensor e f` (the sink `e` carried over the block
`R ⊗ R'`) followed by `chiStep V R R'` equals `sinkChiRhs e f` (the sink carried over `R`, then `ν_{R,R'}⁻¹`, then `R ⊗ sink` carried back over `R'`),
where `chiStep V R R' : a_{V,R,R'} ⊙ b_{V,R⊗R'} ≅ (b_{V,R} ⊗ U_{R'}) ⊙ chiTail V R R'` is the cell `χ`. (N-L) is `SinkOverTensorNat e f`, (N-R) is
`SinkChiRhsNat e f`, (S1) is `SinkUnitSquare g`, (S3) is `SinkChiUnitCore R R'` and (U) is `SinkChiUnitSquare f` — the five propositions of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`, the sub-squares into which (N-χ) is cut; (S2) is the modification property
of `χ` in its variable `V` (`chiStep_isModif`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.Assembly`). The declaration docstrings
use these names.

* `Cattrace.natPaste_square hU hM` (any bicategory) — the assembly on free letters: if the unit-level square `hU : P ≪≫ (χI ▷ (g ⊙ l)) = Q` holds and
  `hM : IsModif σ τ χI χV` (`χ` satisfies the modification axiom from `σ` to `τ`; `IsModif` of `Cattrace.Bicategory.ComponentModification`), then
  `natPaste E P σ m ≪≫ (χV ▷ (g' ⊙ l)) = natPaste E Q τ m` (`natPaste` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`).
  One interchange (`whisker_exchange`) and coherence.
* `chiBlock_isModif w Z X`, for `w : V ⟶ V₁` — the cell `chiBlock − Z X` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`) is a
  modification in its first variable: its modification axiom at `w`, between `braidNat w (𝟙 Z ⊗ₘ 𝟙 X)` and the pasting of the pseudonaturality cells
  of its target word. Proof: the landed `hexRVar₁_isModif w (𝟙 Z) (𝟙 X)` and `hexSVar₁_isModif (𝟙 Z) w (𝟙 X)`
  (`Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`), `whiskerRightEquivCounit_isModif` at the modification axiom
  `syllepsis_naturality (𝟙 Z) (𝟙 X)` of the syllepsis and `assocUnit_isModif (𝟙 X) (𝟙 Z) w` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`), glued
  by `IsModif.bicategoricalIsoComp` and the whiskerings of `IsModif`.
* **(S2)** `chiStep_isModif w R R'` — `chiStep − R R'` satisfies the modification axiom at `w` from `chiSrcNat w R R'` to `chiTgtNat w R R'`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`); from `chiBlock_isModif w R R'` and `assocUnit_isModif w (𝟙 R) (𝟙 R')`,
  glued in the same way.
* `sinkChiSquare_of_parts hL hR hU : SinkChiSquare e f`, for `hL : SinkOverTensorNat e f`, `hR : SinkChiRhsNat e f`, `hU : SinkChiUnitSquare f` —
  (N-χ) from (N-L), (N-R) and the unit-level square (U): `hL` and `hR` are rewritten, then `natPaste_square` at `hU` and `chiStep_isModif e R R'`.

**The class.** The declarations of the namespace `Cattrace.BraidedMonoidalBicategory` bind `SymmetricMonoidalBicategoryWeak B`, as the statement
module does. `natPaste_square` is stated for any bicategory. Of the classes the proofs use the modification axiom of the syllepsis and the landed
modification facts named above.

**Source.** No document states them.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-- **The assembly, abstractly** (any bicategory): the unit-level square and the modification axiom of `χ` give the square at `E`. -/
theorem natPaste_square {C : Type u} [Bicategory.{w, v} C] {A₀ A₁ B₀ B₁ M Z : C} {E : A₀ ⟶ A₁} {s₀ : A₁ ⟶ Z}
    {sI tI : A₁ ⟶ B₁} {sV tV : A₀ ⟶ B₀} {y : B₀ ⟶ B₁} {g : B₁ ⟶ M} {g' : B₀ ⟶ M} {l : M ⟶ Z}
    {P : s₀ ≅ sI ≫ g ≫ l} {Q : s₀ ≅ tI ≫ g ≫ l} {σ : E ≫ sI ≅ sV ≫ y} {τ : E ≫ tI ≅ tV ≫ y} {m : y ≫ g ≅ g'}
    {χI : sI ≅ tI} {χV : sV ≅ tV}
    (hU : P ≪≫ whiskerRightIso χI (g ≫ l) = Q) (hM : IsModif σ τ χI.hom χV.hom) :
    natPaste E P σ m ≪≫ whiskerRightIso χV (g' ≫ l) = natPaste E Q τ m := by
  subst hU
  have hM' : E ◁ χI.hom ≫ τ.hom = σ.hom ≫ χV.hom ▷ y := hM
  apply Iso.ext
  simp only [natPaste, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
  calc _ = E ◁ P.hom ⊗≫ σ.hom ▷ (g ≫ l) ⊗≫ (sV ◁ (m.hom ▷ l) ≫ χV.hom ▷ (g' ≫ l)) := by
        bicategory
    _ = E ◁ P.hom ⊗≫ σ.hom ▷ (g ≫ l) ⊗≫ (χV.hom ▷ ((y ≫ g) ≫ l) ≫ tV ◁ (m.hom ▷ l)) := by
        rw [whisker_exchange]
    _ = E ◁ P.hom ⊗≫ (σ.hom ≫ χV.hom ▷ y) ▷ (g ≫ l) ⊗≫ tV ◁ (m.hom ▷ l) := by
        bicategory
    _ = E ◁ P.hom ⊗≫ (E ◁ χI.hom ≫ τ.hom) ▷ (g ≫ l) ⊗≫ tV ◁ (m.hom ▷ l) := by
        rw [hM']
    _ = _ := by
        bicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **`χ` is a modification in its block variable**: the modification axiom of `chiBlock − Z X` at `w : V ⟶ V₁` (and the identities of
`Z`, `X`). Syllepsis 1 | 1. -/
theorem chiBlock_isModif {V V₁ : B} (w : V ⟶ V₁) (Z X : B) :
    IsModif (braidNat w (𝟙 Z ⊗ₘ 𝟙 X))
      (compNat (assocInvNat w (𝟙 Z) (𝟙 X)) (compNat (whiskerNatRight (braidNat w (𝟙 Z)) (𝟙 X))
        (compNat (braidNat (𝟙 Z ⊗ₘ w) (𝟙 X))
          (compNat (assocInvNat (𝟙 X) (𝟙 Z) w) (whiskerNatRight (braidNat (𝟙 X) (𝟙 Z)) w)))))
      (chiBlock V₁ Z X).hom (chiBlock V Z X).hom := by
  have hν : IsModif (compNat (braidNat (𝟙 Z) (𝟙 X)) (braidNat (𝟙 X) (𝟙 Z))) (idNat (𝟙 Z ⊗ₘ 𝟙 X))
      (syllepsis Z X).hom (syllepsis Z X).hom :=
    SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (𝟙 Z) (𝟙 X)
  unfold chiBlock
  refine IsModif.bicategoricalIsoComp (hexRVar₁_isModif w (𝟙 Z) (𝟙 X)) ?_ (IsModif.bicategoricalIsoComp
    -- the un-kill `ν_{Z,X}⁻¹ ⊗ U_V`
    ((whiskerRightEquivCounit_isModif hν w).symm.whiskerLeft
      (compNat (assocInvNat w (𝟙 Z) (𝟙 X)) (compNat (whiskerNatRight (braidNat w (𝟙 Z)) (𝟙 X))
        (compNat (assocNat (𝟙 Z) w (𝟙 X)) (compNat (whiskerNatLeft (𝟙 Z) (braidNat w (𝟙 X)))
          (assocInvNat (𝟙 Z) (𝟙 X) w)))))) ?_
    (IsModif.bicategoricalIsoComp
    -- the unit of `a_{X,Z,V}`
    (((assocUnit_isModif (𝟙 X) (𝟙 Z) w).whiskerRight (whiskerNatRight (braidNat (𝟙 X) (𝟙 Z)) w)).whiskerLeft
      (compNat (assocInvNat w (𝟙 Z) (𝟙 X)) (compNat (whiskerNatRight (braidNat w (𝟙 Z)) (𝟙 X))
        (compNat (assocNat (𝟙 Z) w (𝟙 X)) (compNat (whiskerNatLeft (𝟙 Z) (braidNat w (𝟙 X)))
          (compNat (assocInvNat (𝟙 Z) (𝟙 X) w) (whiskerNatRight (braidNat (𝟙 Z) (𝟙 X)) w))))))) ?_
    (IsModif.bicategoricalIsoComp
    -- `Ŝ(Z,V,X)⁻¹`
    (((hexSVar₁_isModif (𝟙 Z) w (𝟙 X)).symm.whiskerRight
      (compNat (assocInvNat (𝟙 X) (𝟙 Z) w) (whiskerNatRight (braidNat (𝟙 X) (𝟙 Z)) w))).whiskerLeft
      (compNat (assocInvNat w (𝟙 Z) (𝟙 X)) (whiskerNatRight (braidNat w (𝟙 Z)) (𝟙 X)))) ?_
    (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom]
    bicategory

/-- **(S2)** `chiStep − R R'` is a modification in its block variable: its modification axiom at `w : V ⟶ V₁`, from `chiSrcNat` to
`chiTgtNat`. Syllepsis 1 | 1. -/
theorem chiStep_isModif {V V₁ : B} (w : V ⟶ V₁) (R R' : B) :
    IsModif (chiSrcNat w R R') (chiTgtNat w R R') (chiStep V₁ R R').hom (chiStep V R R').hom := by
  unfold chiStep chiSrcNat chiTgtNat chiTail
  refine IsModif.bicategoricalIsoComp
    ((chiBlock_isModif w R R').whiskerLeft (assocNat w (𝟙 R) (𝟙 R'))) ?_
    (IsModif.bicategoricalIsoComp
    (((assocUnit_isModif w (𝟙 R) (𝟙 R')).symm.whiskerRight
      (compNat (whiskerNatRight (braidNat w (𝟙 R)) (𝟙 R'))
        (compNat (braidNat (𝟙 R ⊗ₘ w) (𝟙 R'))
          (compNat (assocInvNat (𝟙 R') (𝟙 R) w) (whiskerNatRight (braidNat (𝟙 R') (𝟙 R)) w)))))) ?_
    (IsModif.id _))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom]
    bicategory

variable {V R R' : B} (e : V ⟶ unitObj B) (f : R ⊗ R' ⟶ unitObj B)

/-- **(N-χ) from its sub-squares**: (N-L), (N-R), the unit-level square (U), and the modification axiom of `χ` at the sink `e`. -/
theorem sinkChiSquare_of_parts (hL : SinkOverTensorNat e f) (hR : SinkChiRhsNat e f) (hU : SinkChiUnitSquare f) :
    SinkChiSquare e f := by
  unfold SinkOverTensorNat at hL
  unfold SinkChiRhsNat at hR
  unfold SinkChiSquare
  rw [hL, hR]
  exact natPaste_square hU (chiStep_isModif e R R')

end BraidedMonoidalBicategory

end Cattrace
