import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.DPassLetters

/-!
# The composition laws of the braiding, of the right unitor and of the tensorator on the windows of the sink-back square

Five theorems, proved, no `sorry` (proved by SHEAF G1 hand SK for G4, 2026-12-02). Generic in every letter: no event, no datum. Each is
a landed fact brought to the form in which `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBackAbstract` takes it as a hypothesis: an
equation between chains of whiskered cells on one window. `⊙` is the composition of 1-cells in diagrammatic order, `U_X` the identity
1-cell, `b` the braiding, `R_X` the right unitor, `I` the unit 0-cell. The PASS of a letter `g : Y ⟶ Y'` across a 0-cell `D` is the
pseudonaturality cell `braidNat g (𝟙 D) : (g ⊗ U_D) ⊙ b_{Y',D} ≅ b_{Y,D} ⊙ (U_D ⊗ g)`.

* `braidPass₂ D g h` — the pass of the two-letter word `g ⊙ h`, between the tensorator `tensorRightComp g h D` before it and the inverse
  tensorator `(tensorLeftComp D g h)⁻¹` behind it, is the pass of `h` followed by the pass of `g`. From the landed
  `braidNat_tensorRightComp_hom` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`: the composition axiom of the braiding
  in its first slot) and `squarePaste_hom` (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`); the two tensorators cancel against their
  inverses.
* `braidPass₃ D f₁ f₂ f₃` — the same for a three-letter word (`tensorRightComp₃`, `tensorLeftComp₃`): the passes of `f₃`, `f₂`, `f₁`, in this
  order. From the landed `braidNat_comp₃_unit_eq_pass` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.DPassLetters`).
* `braidPass_split D v w θ` — for a letter `vw` with a splitting `θ : vw ≅ v ⊙ w`: the split `θ ⊗ U_D` with the inverse tensorator, then the
  passes of `w` and of `v`, is the pass of `vw`, then the split `U_D ⊗ θ` with the inverse tensorator. From the 2-naturality of the
  braiding, `braidNat_natural` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`) at the 2-cell `θ`, and `braidNat_tensorRightComp_hom`.
* `runitNat_comp_inv_chain c f` — the inverse of the pseudonaturality cell of `R` at a composite `c ⊙ f` is the inverse cell at `c` (before
  `f`), the inverse cell at `f` (behind `c ⊗ U_I`) and the tensorator `tensorRightComp c f I`. From the landed `runitNat_comp`
  (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`), inverted.
* `tensorIdCompRight_tensorIdCompLeft c f β e` — the two ways of merging `(U_Y ⊗ β) ⊙ (c ⊗ U_V) ⊙ (f ⊗ e)` into `(c ⊙ f) ⊗ (β ⊙ e)` agree:
  `tensorIdCompRight e c f` behind `U_Y ⊗ β`, then `tensorIdCompLeft (c ⊙ f) β e`, is `unitBlockMerge c β` before `f ⊗ e`, then the tensorator
  of `⊗` merging `(c ⊗ β) ⊙ (f ⊗ e)`. The merges are the landed cells of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells` and
  `Cattrace.Bicategory.Monoidal.ShadowRearrangement`. From the pseudofunctor laws of `⊗` in the landed forms
  `Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv`, `Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`
  (`Cattrace.Bicategory.Monoidal.TensorInterchange`) and `mapComp_inv_whiskerRight_comp_mapComp_inv`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenComp`); what remains is `⊗` applied to two pairs of 2-cells that agree by
  coherence.

**The class.** The three theorems on the braiding are typed over and bind `BraidedMonoidalBicategoryStructWeak`; the last two are
typed over and bind `MonoidalBicategoryWeak`.

**Source.** No document states them; they are formal consequences of the composition axiom and the 2-naturality of the braiding, of
the pseudonaturality of the right unitor and of the pseudofunctor axioms of `⊗`.

**The consumer.** `sinkBackSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkBack`), for upper events `dR`, `dS` with duals
`R'`, `S'` and sinks `e_R`, `e_S`: `braidPass₂` twice and `braidPass₃` across `R'`; `braidPass_split` at the tensorator
`U_R ⊗ (b_{S',S} ⊙ e_S) ≅ (U_R ⊗ b_{S',S}) ⊙ (U_R ⊗ e_S)`; `runitNat_comp_inv_chain` at `(b_{R',R}, e_R)`; `tensorIdCompRight_tensorIdCompLeft` at
`(b_{R',R}, e_R, b_{S',S}, e_S)`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.SinkBackLetters

open MonoidalBicategory BraidedMonoidalBicategory

section Braid

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The cell of the braiding at a two-letter word `g ⊙ h` (first slot, second slot `U_D`) between its two tensorators is the pass
of `h` followed by the pass of `g`. -/
theorem braidPass₂ (D : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (𝟙 ((g ⊗ₘ 𝟙 D) ≫ (h ⊗ₘ 𝟙 D) ≫ braid Y'' D) ⊗≫ (tensorRightComp g h D).hom ▷ braid Y'' D ⊗≫
        (braidNat (g ≫ h) (𝟙 D)).hom ⊗≫ braid Y D ◁ (tensorLeftComp D g h).inv ⊗≫
        𝟙 (braid Y D ≫ (𝟙 D ⊗ₘ g) ≫ (𝟙 D ⊗ₘ h)) :
      (g ⊗ₘ 𝟙 D) ≫ (h ⊗ₘ 𝟙 D) ≫ braid Y'' D ⟶ braid Y D ≫ (𝟙 D ⊗ₘ g) ≫ (𝟙 D ⊗ₘ h)) =
      𝟙 ((g ⊗ₘ 𝟙 D) ≫ (h ⊗ₘ 𝟙 D) ≫ braid Y'' D) ⊗≫ (g ⊗ₘ 𝟙 D) ◁ (braidNat h (𝟙 D)).hom ⊗≫
        (braidNat g (𝟙 D)).hom ▷ (𝟙 D ⊗ₘ h) ⊗≫ 𝟙 (braid Y D ≫ (𝟙 D ⊗ₘ g) ≫ (𝟙 D ⊗ₘ h)) := by
  rw [braidNat_tensorRightComp_hom (X := D) g h, squarePaste_hom]
  calc _ = 𝟙 ((g ⊗ₘ 𝟙 D) ≫ (h ⊗ₘ 𝟙 D) ≫ braid Y'' D) ⊗≫
          ((tensorRightComp g h D).hom ≫ (tensorRightComp g h D).inv) ▷ braid Y'' D ⊗≫
          (g ⊗ₘ 𝟙 D) ◁ (braidNat h (𝟙 D)).hom ⊗≫ (braidNat g (𝟙 D)).hom ▷ (𝟙 D ⊗ₘ h) ⊗≫
          braid Y D ◁ ((tensorLeftComp D g h).hom ≫ (tensorLeftComp D g h).inv) ⊗≫
          𝟙 (braid Y D ≫ (𝟙 D ⊗ₘ g) ≫ (𝟙 D ⊗ₘ h)) := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id, Iso.hom_inv_id]
        bicategory

/-- The cell of the braiding at a three-letter word between its two tensorators is the passes of the three letters, last letter
first. -/
theorem braidPass₃ (D : B) {Y₀ Y₁ Y₂ Y₃ : B} (f₁ : Y₀ ⟶ Y₁) (f₂ : Y₁ ⟶ Y₂) (f₃ : Y₂ ⟶ Y₃) :
    (𝟙 ((f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D) ≫ (f₃ ⊗ₘ 𝟙 D) ≫ braid Y₃ D) ⊗≫ (tensorRightComp₃ f₁ f₂ f₃ D).hom ▷ braid Y₃ D ⊗≫
        (braidNat (f₁ ≫ f₂ ≫ f₃) (𝟙 D)).hom ⊗≫ braid Y₀ D ◁ (tensorLeftComp₃ D f₁ f₂ f₃).inv ⊗≫
        𝟙 (braid Y₀ D ≫ (𝟙 D ⊗ₘ f₁) ≫ (𝟙 D ⊗ₘ f₂) ≫ (𝟙 D ⊗ₘ f₃)) :
      (f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D) ≫ (f₃ ⊗ₘ 𝟙 D) ≫ braid Y₃ D ⟶ braid Y₀ D ≫ (𝟙 D ⊗ₘ f₁) ≫ (𝟙 D ⊗ₘ f₂) ≫ (𝟙 D ⊗ₘ f₃)) =
      𝟙 ((f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D) ≫ (f₃ ⊗ₘ 𝟙 D) ≫ braid Y₃ D) ⊗≫
        ((f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D)) ◁ (braidNat f₃ (𝟙 D)).hom ⊗≫
        (f₁ ⊗ₘ 𝟙 D) ◁ ((braidNat f₂ (𝟙 D)).hom ▷ (𝟙 D ⊗ₘ f₃)) ⊗≫
        (braidNat f₁ (𝟙 D)).hom ▷ ((𝟙 D ⊗ₘ f₂) ≫ (𝟙 D ⊗ₘ f₃)) ⊗≫
        𝟙 (braid Y₀ D ≫ (𝟙 D ⊗ₘ f₁) ≫ (𝟙 D ⊗ₘ f₂) ≫ (𝟙 D ⊗ₘ f₃)) := by
  have h := congrArg Iso.hom (braidNat_comp₃_unit_eq_pass D f₁ f₂ f₃)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  rw [h]
  calc _ = 𝟙 ((f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D) ≫ (f₃ ⊗ₘ 𝟙 D) ≫ braid Y₃ D) ⊗≫
          ((tensorRightComp₃ f₁ f₂ f₃ D).hom ≫ (tensorRightComp₃ f₁ f₂ f₃ D).inv) ▷ braid Y₃ D ⊗≫
          ((f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D)) ◁ (braidNat f₃ (𝟙 D)).hom ⊗≫
          (f₁ ⊗ₘ 𝟙 D) ◁ ((braidNat f₂ (𝟙 D)).hom ▷ (𝟙 D ⊗ₘ f₃)) ⊗≫
          (braidNat f₁ (𝟙 D)).hom ▷ ((𝟙 D ⊗ₘ f₂) ≫ (𝟙 D ⊗ₘ f₃)) ⊗≫
          braid Y₀ D ◁ ((tensorLeftComp₃ D f₁ f₂ f₃).hom ≫ (tensorLeftComp₃ D f₁ f₂ f₃).inv) ⊗≫
          𝟙 (braid Y₀ D ≫ (𝟙 D ⊗ₘ f₁) ≫ (𝟙 D ⊗ₘ f₂) ≫ (𝟙 D ⊗ₘ f₃)) := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id, Iso.hom_inv_id]
        bicategory

/-- A letter `vw` with a splitting `θ : vw ≅ v ⊙ w`: the split `θ ⊗ D` (with the tensorator), then the passes of `w` and `v`, is
the pass of `vw`, then the split `D ⊗ θ` (with the tensorator). -/
theorem braidPass_split (D : B) {X1 X2 X3 : B} (v : X1 ⟶ X2) (w : X2 ⟶ X3) {vw : X1 ⟶ X3} (θ : vw ≅ v ≫ w) :
    (𝟙 ((vw ⊗ₘ 𝟙 D) ≫ braid X3 D) ⊗≫
        (((tensorFun B).map₂Iso (Iso.prod θ (Iso.refl (𝟙 D)))).hom ≫ (tensorRightComp v w D).inv) ▷ braid X3 D ⊗≫
        (v ⊗ₘ 𝟙 D) ◁ (braidNat w (𝟙 D)).hom ⊗≫ (braidNat v (𝟙 D)).hom ▷ (𝟙 D ⊗ₘ w) ⊗≫
        𝟙 (braid X1 D ≫ (𝟙 D ⊗ₘ v) ≫ (𝟙 D ⊗ₘ w)) :
      (vw ⊗ₘ 𝟙 D) ≫ braid X3 D ⟶ braid X1 D ≫ (𝟙 D ⊗ₘ v) ≫ (𝟙 D ⊗ₘ w)) =
      𝟙 ((vw ⊗ₘ 𝟙 D) ≫ braid X3 D) ⊗≫ (braidNat vw (𝟙 D)).hom ⊗≫
        braid X1 D ◁ ((tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ θ.hom) ≫ (tensorLeftComp D v w).inv) ⊗≫
        𝟙 (braid X1 D ≫ (𝟙 D ⊗ₘ v) ≫ (𝟙 D ⊗ₘ w)) := by
  have hn : (tensorFun B).map₂ (θ.hom ×ₘ 𝟙 (𝟙 D)) ▷ braid X3 D ≫ (braidNat (v ≫ w) (𝟙 D)).hom =
      (braidNat vw (𝟙 D)).hom ≫ braid X1 D ◁ (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ θ.hom) := braidNat_natural θ.hom (𝟙 (𝟙 D))
  have hc := braidNat_tensorRightComp_hom (X := D) v w
  rw [squarePaste_hom] at hc
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  symm
  calc _ = 𝟙 ((vw ⊗ₘ 𝟙 D) ≫ braid X3 D) ⊗≫
          ((braidNat vw (𝟙 D)).hom ≫ braid X1 D ◁ (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ θ.hom)) ⊗≫
          braid X1 D ◁ (tensorLeftComp D v w).inv ⊗≫ 𝟙 (braid X1 D ≫ (𝟙 D ⊗ₘ v) ≫ (𝟙 D ⊗ₘ w)) := by
        bicategory
    _ = 𝟙 ((vw ⊗ₘ 𝟙 D) ≫ braid X3 D) ⊗≫
          ((tensorFun B).map₂ (θ.hom ×ₘ 𝟙 (𝟙 D)) ▷ braid X3 D ≫ (braidNat (v ≫ w) (𝟙 D)).hom) ⊗≫
          braid X1 D ◁ (tensorLeftComp D v w).inv ⊗≫ 𝟙 (braid X1 D ≫ (𝟙 D ⊗ₘ v) ≫ (𝟙 D ⊗ₘ w)) := by
        rw [hn]
    _ = 𝟙 ((vw ⊗ₘ 𝟙 D) ≫ braid X3 D) ⊗≫
          ((tensorFun B).map₂ (θ.hom ×ₘ 𝟙 (𝟙 D)) ≫ (tensorRightComp v w D).inv) ▷ braid X3 D ⊗≫
          (v ⊗ₘ 𝟙 D) ◁ (braidNat w (𝟙 D)).hom ⊗≫ (braidNat v (𝟙 D)).hom ▷ (𝟙 D ⊗ₘ w) ⊗≫
          braid X1 D ◁ ((tensorLeftComp D v w).hom ≫ (tensorLeftComp D v w).inv) ⊗≫
          𝟙 (braid X1 D ≫ (𝟙 D ⊗ₘ v) ≫ (𝟙 D ⊗ₘ w)) := by
        rw [hc]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

end Braid

section Unit

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `(R_{(c ⊙ f)})⁻¹` is `(R_{(c)})⁻¹` before `f`, `(R_{(f)})⁻¹` behind `c ⊗ U_I`, and the tensorator `tensorRightComp c f I`. -/
theorem runitNat_comp_inv_chain {Y X J : B} (c : Y ⟶ X) (f : X ⟶ J) :
    (runitNat (c ≫ f)).inv =
      𝟙 (runit Y ≫ c ≫ f) ⊗≫ (runitNat c).inv ▷ f ⊗≫ (c ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat f).inv ⊗≫
        (tensorRightComp c f (unitObj B)).hom ▷ runit J ⊗≫ 𝟙 (((c ≫ f) ⊗ₘ 𝟙 (unitObj B)) ≫ runit J) := by
  have h := congrArg Iso.inv (runitNat_comp c f)
  simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at h
  rw [h]
  bicategory

/-- The two ways of merging `(U_Y ⊗ β) ⊙ (c ⊗ U_V) ⊙ (f ⊗ e)` into `(c ⊙ f) ⊗ (β ⊙ e)` agree: `tensorIdCompRight e c f` behind
`U_Y ⊗ β`, then `tensorIdCompLeft (c ⊙ f) β e`, is `unitBlockMerge c β` before `f ⊗ e`, then the tensorator of `⊗` at
`(c, β)`, `(f, e)`. -/
theorem tensorIdCompRight_tensorIdCompLeft {Y X J W V Z : B} (c : Y ⟶ X) (f : X ⟶ J) (β : W ⟶ V) (e : V ⟶ Z) :
    (𝟙 Y ⊗ₘ β) ◁ (tensorIdCompRight e c f).hom ≫ (tensorIdCompLeft (c ≫ f) β e).hom =
      (α_ _ _ _).inv ≫ (unitBlockMerge c β).hom ▷ (f ⊗ₘ e) ≫ ((tensorFun B).mapComp (c ×ₘ β) (f ×ₘ e)).inv := by
  simp only [tensorIdCompRight, tensorIdCompLeft, unitBlockMerge, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  erw [Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv_assoc, Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv,
    mapComp_inv_whiskerRight_comp_mapComp_inv_assoc]
  simp only [Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · show 𝟙 Y ◁ 𝟙 (c ≫ f) ≫ (λ_ (c ≫ f)).hom = (α_ (𝟙 Y) c f).inv ≫ (λ_ c).hom ▷ f
    bicategory
  · show β ◁ (λ_ e).hom ≫ 𝟙 (β ≫ e) = (α_ β (𝟙 V) e).inv ≫ (ρ_ β).hom ▷ e
    bicategory

end Unit

end Cattrace.SinkBackLetters
