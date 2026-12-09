import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSrc
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Canonical

/-!
# The Σ-commutation library, part 12: a nested Σ-cell passes a braid word on the strands above (`pass_word_nest`)
(G4 second hand, 2026-10-31; the PERMUTED heads of J1's S5/S2 whose two runs carry the SAME Σ-brick under two nests, the strands above
permuted by a crossing that sits before the brick on one side and after it on the other.) G1's `CastConj.pass_word_right` (SigmaPastCross)
is the flat statement: a 2-cell `ψ` on the part below a braid word `w` passes it, `(𝟙 s ⊗ ψ) ▷ (w ⊗ 𝟙) ≈ (w ⊗ 𝟙) ◁ (𝟙 t ⊗ ψ)`.
The engine nests its bricks strand by strand (`nestComp₂₂ P σ`); `heq_nestMap₂_flat` reads the nest as one flat whisker
(`𝟙 x ⊗ (𝟙 y ⊗ θ) ≈ 𝟙 (x ⊗ y) ⊗ θ` for 2-cells: the Gray associativity `assocSource_eq`, and the unit `leftUnitSource_eq`), and
`pass_word_nest` transports the flat statement to the engine's two nests and its two crossing letters (any spellings heterogeneously equal
to `w.eval ⊗ₘ 𝟙 _`, e.g. `heq_jumpCross_braid`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §1 The nest of a 2-cell as one flat whisker -/

/-- `𝟙 𝟙 ⊗ θ ≈ θ` for 2-cells (`leftUnitSource_eq`). -/
theorem heq_tlWhisk_unit {Y Z : B} {f g : Y ⟶ Z} (θ : f ⟶ g) :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ) : 𝟙 (unitObj B) ⊗ₘ f ⟶ 𝟙 (unitObj B) ⊗ₘ g) θ :=
  Cattrace.Pseudofunctor.map₂_congr_heq IsGrayMonoid.leftUnitSource_eq θ

/-- The first slot of a whisker, up to an equality of its 1-cell. -/
theorem heq_map₂_id_fst_congr {X X' Y Z : B} {u u' : X ⟶ X'} (hu : u = u') {f g : Y ⟶ Z} (θ : f ⟶ g) :
    HEq ((tensorFun B).map₂ (𝟙 u ×ₘ θ) : u ⊗ₘ f ⟶ u ⊗ₘ g) ((tensorFun B).map₂ (𝟙 u' ×ₘ θ) : u' ⊗ₘ f ⟶ u' ⊗ₘ g) := by
  subst hu; rfl

/-- The object of a whisker, up to an equality. -/
theorem heq_tlWhisk_obj_congr {x x' : B} (hx : x = x') {Y Z : B} {f g : Y ⟶ Z} (θ : f ⟶ g) :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ f ⟶ 𝟙 x ⊗ₘ g) ((tensorFun B).map₂ (𝟙 (𝟙 x') ×ₘ θ) : 𝟙 x' ⊗ₘ f ⟶ 𝟙 x' ⊗ₘ g) := by
  subst hx; rfl

/-- The object of a left identity tensor, up to an equality. -/
theorem heq_id_tensorHom_obj_congr {x x' : B} (hx : x = x') {Y Z : B} (k : Y ⟶ Z) : HEq (𝟙 x ⊗ₘ k) (𝟙 x' ⊗ₘ k) := by
  subst hx; rfl

/-- Two whisker layers merge: `𝟙 x ⊗ (𝟙 y ⊗ θ) ≈ 𝟙 (x ⊗ y) ⊗ θ` for 2-cells (`assocSource_eq`, `id_tensorHom_id`). -/
theorem heq_tlWhisk_tlWhisk (x y : B) {Y Z : B} {f g : Y ⟶ Z} (θ : f ⟶ g) :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ ((tensorFun B).map₂ (𝟙 (𝟙 y) ×ₘ θ) : 𝟙 y ⊗ₘ f ⟶ 𝟙 y ⊗ₘ g)) :
        𝟙 x ⊗ₘ (𝟙 y ⊗ₘ f) ⟶ 𝟙 x ⊗ₘ (𝟙 y ⊗ₘ g))
      ((tensorFun B).map₂ (𝟙 (𝟙 (x ⊗ y)) ×ₘ θ) : 𝟙 (x ⊗ y) ⊗ₘ f ⟶ 𝟙 (x ⊗ y) ⊗ₘ g) := by
  have h : HEq ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ ((tensorFun B).map₂ (𝟙 (𝟙 y) ×ₘ θ) : 𝟙 y ⊗ₘ f ⟶ 𝟙 y ⊗ₘ g)) :
        𝟙 x ⊗ₘ (𝟙 y ⊗ₘ f) ⟶ 𝟙 x ⊗ₘ (𝟙 y ⊗ₘ g))
      ((tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) : 𝟙 x ⊗ₘ 𝟙 y ⟶ 𝟙 x ⊗ₘ 𝟙 y) ×ₘ θ) :
        (𝟙 x ⊗ₘ 𝟙 y) ⊗ₘ f ⟶ (𝟙 x ⊗ₘ 𝟙 y) ⊗ₘ g) :=
    (Cattrace.Pseudofunctor.map₂_congr_heq IsGrayMonoid.assocSource_eq
      ((𝟙 (𝟙 x) ×ₘ (𝟙 (𝟙 y) ×ₘ θ)) : (𝟙 x ×ₘ (𝟙 y ×ₘ f)) ⟶ (𝟙 x ×ₘ (𝟙 y ×ₘ g)))).symm
  have e : ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y)) : 𝟙 x ⊗ₘ 𝟙 y ⟶ 𝟙 x ⊗ₘ 𝟙 y) = 𝟙 (𝟙 x ⊗ₘ 𝟙 y) :=
    (tensorFun B).map₂_id _
  refine h.trans ?_
  rw [e]
  exact heq_map₂_id_fst_congr (id_tensorHom_id x y) θ

/-- `nestObj P 𝟙 ⊗ Y = nestObj P Y`. -/
theorem nestObj_unit_tensor (P : List B) (Y : B) : nestObj P (unitObj B) ⊗ Y = nestObj P Y := by
  rw [nestObj_tensor, unit_tensorObj_nest]

/-- **The nest of a 2-cell is one flat whisker**: `nestMap₂ P θ ≈ 𝟙 (nestObj P 𝟙) ⊗ θ` (induction on the strands, `heq_tlWhisk_tlWhisk`). -/
theorem heq_nestMap₂_flat (P : List B) {Y Z : B} {f g : Y ⟶ Z} (θ : f ⟶ g) :
    HEq (nestMap₂ P θ)
      ((tensorFun B).map₂ (𝟙 (𝟙 (nestObj P (unitObj B))) ×ₘ θ) : 𝟙 (nestObj P (unitObj B)) ⊗ₘ f ⟶ 𝟙 (nestObj P (unitObj B)) ⊗ₘ g) := by
  induction P with
  | nil => exact (heq_tlWhisk_unit θ).symm
  | cons x xs ih =>
    refine HEq.trans ?_ (heq_tlWhisk_tlWhisk x (nestObj xs (unitObj B)) θ)
    exact heq_tlWhisk_congr x (nestObj_unit_tensor xs Y).symm (nestObj_unit_tensor xs Z).symm (heq_nest_letter xs f)
      (heq_nest_letter xs g) ih

/-! ## §2 The nested brick passes the braid word above it -/

/-- **`pass_word_nest`**: the engine's brick `σ` nested under `P₂` and followed by the crossing letter `c'`, against the crossing letter `c`
followed by the brick nested under `P₁`, when the two nests are the two ends of a braid word `w` on the strands above (`nestObj P₂ 𝟙 = s`,
`nestObj P₁ 𝟙 = t`) and the letters are spellings of `w.eval ⊗ 𝟙 _` (`heq_jumpCross_braid`, `heq_slideCross_braid`, …). `pass_word_right`
transported to the nests (`nestComp₂₂_castConj_nestMap₂`, `heq_nestMap₂_flat`, `heq_nest_letter`). -/
theorem pass_word_nest (P₁ P₂ : List B) {s t : Obj B} (w : Word s t) (hs : nestObj P₂ (unitObj B) = s.eval)
    (ht : nestObj P₁ (unitObj B) = t.eval) {Y Z Z' Y' : B} {a : Y ⟶ Z} {b : Z ⟶ Y'} {a' : Y ⟶ Z'} {b' : Z' ⟶ Y'}
    (σ : a ≫ b ≅ a' ≫ b') (c : nestObj P₂ Y ⟶ nestObj P₁ Y) (hc : HEq c (w.eval ⊗ₘ 𝟙 Y))
    (c' : nestObj P₂ Y' ⟶ nestObj P₁ Y') (hc' : HEq c' (w.eval ⊗ₘ 𝟙 Y')) :
    CastConj ((nestComp₂₂ P₂ σ).hom ▷ c') (c ◁ (nestComp₂₂ P₁ σ).hom) := by
  have base := CastConj.pass_word_right w σ.hom
  have hA : s.eval ⊗ Y = nestObj P₂ Y := by rw [← hs, nestObj_unit_tensor]
  have hB : t.eval ⊗ Y' = nestObj P₁ Y' := by rw [← ht, nestObj_unit_tensor]
  have hM₂ : s.eval ⊗ Y' = nestObj P₂ Y' := by rw [← hs, nestObj_unit_tensor]
  have hM₁ : t.eval ⊗ Y = nestObj P₁ Y := by rw [← ht, nestObj_unit_tensor]
  -- the nests as flat whiskers, on the 2-cells and on their 1-cells
  have H₂ : HEq ((tensorFun B).map₂ (𝟙 (𝟙 s.eval) ×ₘ σ.hom) : 𝟙 s.eval ⊗ₘ (a ≫ b) ⟶ 𝟙 s.eval ⊗ₘ (a' ≫ b'))
      (nestMap₂ P₂ σ.hom) :=
    (heq_tlWhisk_obj_congr hs.symm σ.hom).trans (heq_nestMap₂_flat P₂ σ.hom).symm
  have H₁ : HEq ((tensorFun B).map₂ (𝟙 (𝟙 t.eval) ×ₘ σ.hom) : 𝟙 t.eval ⊗ₘ (a ≫ b) ⟶ 𝟙 t.eval ⊗ₘ (a' ≫ b'))
      (nestMap₂ P₁ σ.hom) :=
    (heq_tlWhisk_obj_congr ht.symm σ.hom).trans (heq_nestMap₂_flat P₁ σ.hom).symm
  have L₂ : ∀ k : Y ⟶ Y', HEq (𝟙 s.eval ⊗ₘ k) (nestHom P₂ k) := fun k =>
    (heq_id_tensorHom_obj_congr hs.symm k).trans (heq_nest_letter P₂ k).symm
  have L₁ : ∀ k : Y ⟶ Y', HEq (𝟙 t.eval ⊗ₘ k) (nestHom P₁ k) := fun k =>
    (heq_id_tensorHom_obj_congr ht.symm k).trans (heq_nest_letter P₁ k).symm
  -- the flat statement moved into the nests' hom-category
  have TFC := (base.whiskerLeft (eqToHom hA.symm)).whiskerRight (eqToHom hB)
  have BR := CastConj.of_heq hA hB (heq_comp_congr hA hM₂ hB (L₂ (a ≫ b)) hc'.symm)
    (heq_comp_congr hA hM₂ hB (L₂ (a' ≫ b')) hc'.symm)
    (heq_whiskerRight_congr hA hM₂ hB (L₂ (a ≫ b)) (L₂ (a' ≫ b')) H₂ hc'.symm)
  have BL := CastConj.of_heq hA hB (heq_comp_congr hA hM₁ hB hc.symm (L₁ (a ≫ b)))
    (heq_comp_congr hA hM₁ hB hc.symm (L₁ (a' ≫ b')))
    (heq_whiskerLeft_congr hA hM₁ hB hc.symm (L₁ (a ≫ b)) (L₁ (a' ≫ b')) H₁)
  have N₂ := (nestComp₂₂_castConj_nestMap₂ P₂ σ).whiskerRight c'
  have N₁ := (nestComp₂₂_castConj_nestMap₂ P₁ σ).whiskerLeft c
  exact (N₂.trans BR).of_both (N₁.trans (BL.trans TFC))

end Cattrace.MonoidalBicategory
