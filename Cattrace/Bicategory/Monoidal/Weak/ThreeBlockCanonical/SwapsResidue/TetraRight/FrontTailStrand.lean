import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.Frames
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.PentR0Form

/-!
# The right tetrahedron T2 of (Σ), region F3: the two five-strand cells

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`), part
`TetraRight/FrontTailStrand` of the front-tail identity `tetraRight_front_tail` (G3 hand PX for G2's hand t2, 2026-12-02; text protocol).

On the left side of the front-tail identity the link slot carries `fiveStrand Y Z Z' X X'` inverted and the upper tail cell carries
`tetraRightFiveStrand X X' Y Z Z'`, both under `U_{Y'} ⊗ −`. In `B` the two cells compose to the cell of the tensorator of `U_Y ⊗ −` and
`closeRebracket Z Z' X X'` followed by the inverse counit of `a_{Y,Ez,Ex}`: the pentagons `π(By,Z,X',X)` (`pentVar₁` against `pentagonCell`)
and `π(Y,Z',Z,Ex)` (`pentShiftRight` against `pentVar₂`) cancel, each with one zigzag of `a`.

* `counitInv_cell_unitInv`, `cell_unit_cell_conj` (plain bicategory): the two zigzag moves;
* `five_strand_pair_cancel` (plain bicategory): the cancellation on abstract cells;
* `tetraRightFiveStrand_fiveStrand_inv`: the statement, by K4 `pentVar₁_eq_unit_pentagonCell`, the definition of `pentShiftRight`, K2
  `closeRebracket_eq_pentagonCell_symm` and the landed zigzags of `AssocEquivTriangles`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- A cell `Φ : x ⟶ a' ≫ y` between the inverse counit `ε⁻¹` of `a'` in front and the inverse unit `η⁻¹` behind is `Φ` (inverted zigzag
`tri` of `a'`, one interchange). -/
theorem counitInv_cell_unitInv {P Q R : C} {a : P ⟶ Q} {a' : Q ⟶ P} (ε : a' ≫ a ≅ 𝟙 Q) (η : 𝟙 P ≅ a ≫ a')
    (tri : (λ_ a').inv ≫ ε.inv ▷ a' ≫ (α_ a' a a').hom ≫ a' ◁ η.inv ≫ (ρ_ a').hom = 𝟙 a')
    {x : Q ⟶ R} {y : P ⟶ R} (Φ : x ⟶ a' ≫ y) :
    (𝟙 _ ⊗≫ ε.inv ▷ x ⊗≫ a' ◁ (a ◁ Φ) ⊗≫ a' ◁ (η.inv ▷ y) ⊗≫ 𝟙 _ : x ⟶ a' ≫ y) = Φ := by
  calc _ = 𝟙 _ ⊗≫ (ε.inv ▷ x ≫ (a' ≫ a) ◁ Φ) ⊗≫ a' ◁ (η.inv ▷ y) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ Φ ≫ ε.inv ▷ (a' ≫ y)) ⊗≫ a' ◁ (η.inv ▷ y) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = Φ ⊗≫ ((λ_ a').inv ≫ ε.inv ▷ a' ≫ (α_ a' a a').hom ≫ a' ◁ η.inv ≫ (ρ_ a').hom) ▷ y ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [tri]; bicategory

/-- An iso `Φ : s ≅ w₁ ≫ w₂ ≫ a`, the unit of `a` inserted in front of the last letter, and `Φ⁻¹`: the inverse counit of `a` behind `s`
(zigzag `tri` of `a`, one interchange). -/
theorem cell_unit_cell_conj {P Q R S : C} {a : P ⟶ Q} {a' : Q ⟶ P} (η : 𝟙 P ≅ a ≫ a') (ε : a' ≫ a ≅ 𝟙 Q)
    (tri : (λ_ a).inv ≫ η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom ≫ (ρ_ a).hom = 𝟙 a)
    {s : R ⟶ Q} {w₁ : R ⟶ S} {w₂ : S ⟶ P} (Φ : s ≅ w₁ ≫ w₂ ≫ a) :
    (𝟙 _ ⊗≫ Φ.hom ⊗≫ (w₁ ≫ w₂) ◁ (η.hom ▷ a) ⊗≫ Φ.inv ▷ (a' ≫ a) ⊗≫ 𝟙 _ : s ⟶ s ≫ a' ≫ a) = 𝟙 _ ⊗≫ s ◁ ε.inv ⊗≫ 𝟙 _ := by
  have hη : (𝟙 _ ⊗≫ η.hom ▷ a ⊗≫ 𝟙 _ : a ⟶ a ≫ a' ≫ a) = 𝟙 _ ⊗≫ a ◁ ε.inv ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ η.hom ▷ a ⊗≫ a ◁ (ε.hom ≫ ε.inv) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = ((λ_ a).inv ≫ η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom ≫ (ρ_ a).hom) ⊗≫ a ◁ ε.inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [tri]
  calc _ = 𝟙 _ ⊗≫ Φ.hom ⊗≫ (w₁ ≫ w₂) ◁ (𝟙 _ ⊗≫ η.hom ▷ a ⊗≫ 𝟙 _ : a ⟶ a ≫ a' ≫ a) ⊗≫ Φ.inv ▷ (a' ≫ a) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Φ.hom ⊗≫ (w₁ ≫ w₂) ◁ (𝟙 _ ⊗≫ a ◁ ε.inv ⊗≫ 𝟙 _ : a ⟶ a ≫ a' ≫ a) ⊗≫ Φ.inv ▷ (a' ≫ a) ⊗≫ 𝟙 _ := by
        rw [hη]
    _ = 𝟙 _ ⊗≫ Φ.hom ⊗≫ ((w₁ ≫ w₂ ≫ a) ◁ ε.inv ≫ Φ.inv ▷ (a' ≫ a)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Φ.hom ⊗≫ (Φ.inv ▷ 𝟙 _ ≫ s ◁ ε.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Φ.hom ≫ Φ.inv) ⊗≫ s ◁ ε.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

/-- **The cancellation of the two five-strand cells on abstract cells.** `S` is `pentShiftRight` (built from `V₂ = pentVar₂` and the unit `η₁`,
`hS`), `V₁ = pentVar₁` is the unit `η₂` followed by `Pc = pentagonCell` (`hV₁`), `ν'`, `ν` are the naturality of `a` with the unit
constraint and its inverse (`hν`), `mm` the last two cells. With the zigzags of the three equivalences the chain is `mm` followed by the
inverse counit `ε₃⁻¹`. -/
theorem five_strand_pair_cancel {P₀ P₁ P₂ P₃ Q₁ R₀ R₁ R₂ : C}
    {c₁ : P₀ ⟶ P₁} {h₁ : P₁ ⟶ P₂} {h₂ : P₂ ⟶ P₃} {d₂ : P₁ ⟶ P₃} {H : P₀ ⟶ Q₁} {c₁' : Q₁ ⟶ P₂}
    {a₁ : R₁ ⟶ Q₁} {a₁' : Q₁ ⟶ R₁} {k : R₁ ⟶ R₂} {a₃ : R₂ ⟶ P₃} {a₃' : P₃ ⟶ R₂} {a₂ : R₀ ⟶ P₀} {a₂' : P₀ ⟶ R₀} {q : R₀ ⟶ R₁}
    (ε₁ : a₁' ≫ a₁ ≅ 𝟙 Q₁) (η₁ : 𝟙 R₁ ≅ a₁ ≫ a₁')
    (tri₁ : (λ_ a₁').inv ≫ ε₁.inv ▷ a₁' ≫ (α_ a₁' a₁ a₁').hom ≫ a₁' ◁ η₁.inv ≫ (ρ_ a₁').hom = 𝟙 a₁')
    (ε₂ : a₂' ≫ a₂ ≅ 𝟙 P₀) (η₂ : 𝟙 R₀ ≅ a₂ ≫ a₂')
    (tri₂ : (λ_ a₂').inv ≫ ε₂.inv ▷ a₂' ≫ (α_ a₂' a₂ a₂').hom ≫ a₂' ◁ η₂.inv ≫ (ρ_ a₂').hom = 𝟙 a₂')
    (η₃ : 𝟙 R₂ ≅ a₃ ≫ a₃') (ε₃ : a₃' ≫ a₃ ≅ 𝟙 P₃)
    (tri₃ : (λ_ a₃).inv ≫ η₃.hom ▷ a₃ ≫ (α_ a₃ a₃' a₃).hom ≫ a₃ ◁ ε₃.hom ≫ (ρ_ a₃).hom = 𝟙 a₃)
    (V₂ : c₁' ≫ h₂ ≅ a₁' ≫ k ≫ a₃) (S : k ≫ a₃ ≅ a₁ ≫ c₁' ≫ h₂)
    (hS : S.inv = 𝟙 _ ⊗≫ a₁ ◁ V₂.hom ⊗≫ η₁.inv ▷ (k ≫ a₃) ⊗≫ 𝟙 _)
    (V₁ : q ≅ a₂ ≫ H ≫ a₁') (Pc : a₂' ≫ q ≅ H ≫ a₁')
    (hV₁ : V₁.inv = 𝟙 _ ⊗≫ a₂ ◁ Pc.inv ⊗≫ η₂.inv ▷ q ⊗≫ 𝟙 _)
    (ν : H ≫ c₁' ⟶ c₁ ≫ h₁) (ν' : c₁ ≫ h₁ ⟶ H ≫ c₁') (hν : ν' ≫ ν = 𝟙 _) (mm : h₁ ≫ h₂ ⟶ d₂) :
    (𝟙 _ ⊗≫ ν' ▷ h₂ ⊗≫ H ◁ (ε₁.inv ▷ (c₁' ≫ h₂)) ⊗≫ (H ≫ a₁') ◁ S.inv ⊗≫ ε₂.inv ▷ (H ≫ a₁' ≫ k ≫ a₃) ⊗≫
        a₂' ◁ (V₁.inv ▷ (k ≫ a₃)) ⊗≫ Pc.hom ▷ (k ≫ a₃) ⊗≫ (H ≫ a₁' ≫ k) ◁ (η₃.hom ▷ a₃) ⊗≫ H ◁ (V₂.inv ▷ (a₃' ≫ a₃)) ⊗≫
        ν ▷ (h₂ ≫ a₃' ≫ a₃) ⊗≫ c₁ ◁ (mm ▷ (a₃' ≫ a₃)) ⊗≫ 𝟙 _ : (c₁ ≫ h₁) ≫ h₂ ⟶ (c₁ ≫ d₂ ≫ a₃') ≫ a₃) =
      𝟙 _ ⊗≫ c₁ ◁ mm ⊗≫ (c₁ ≫ d₂) ◁ ε₃.inv ⊗≫ 𝟙 _ := by
  have hA : (𝟙 _ ⊗≫ ε₁.inv ▷ (c₁' ≫ h₂) ⊗≫ a₁' ◁ S.inv ⊗≫ 𝟙 _ : c₁' ≫ h₂ ⟶ a₁' ≫ k ≫ a₃) = V₂.hom := by
    rw [hS]; exact Eq.trans (by bicategory) (counitInv_cell_unitInv ε₁ η₁ tri₁ V₂.hom)
  have hB : (𝟙 _ ⊗≫ ε₂.inv ▷ (H ≫ a₁') ⊗≫ a₂' ◁ V₁.inv ⊗≫ 𝟙 _ : H ≫ a₁' ⟶ a₂' ≫ q) = Pc.inv := by
    rw [hV₁]; exact Eq.trans (by bicategory) (counitInv_cell_unitInv ε₂ η₂ tri₂ Pc.inv)
  have h3 : (𝟙 _ ⊗≫ V₂.hom ⊗≫ (a₁' ≫ k) ◁ (η₃.hom ▷ a₃) ⊗≫ V₂.inv ▷ (a₃' ≫ a₃) ⊗≫ 𝟙 _ :
      c₁' ≫ h₂ ⟶ (c₁' ≫ h₂) ≫ a₃' ≫ a₃) = 𝟙 _ ⊗≫ (c₁' ≫ h₂) ◁ ε₃.inv ⊗≫ 𝟙 _ :=
    Eq.trans (by bicategory) (Eq.trans (cell_unit_cell_conj η₃ ε₃ tri₃ V₂) (by bicategory))
  calc _ = 𝟙 _ ⊗≫ ν' ▷ h₂ ⊗≫
          H ◁ (𝟙 _ ⊗≫ ε₁.inv ▷ (c₁' ≫ h₂) ⊗≫ a₁' ◁ S.inv ⊗≫ 𝟙 _ : c₁' ≫ h₂ ⟶ a₁' ≫ k ≫ a₃) ⊗≫
          ((𝟙 _ ⊗≫ ε₂.inv ▷ (H ≫ a₁') ⊗≫ a₂' ◁ V₁.inv ⊗≫ 𝟙 _ : H ≫ a₁' ⟶ a₂' ≫ q) ≫ Pc.hom) ▷ (k ≫ a₃) ⊗≫
          (H ≫ a₁' ≫ k) ◁ (η₃.hom ▷ a₃) ⊗≫ H ◁ (V₂.inv ▷ (a₃' ≫ a₃)) ⊗≫ ν ▷ (h₂ ≫ a₃' ≫ a₃) ⊗≫
          c₁ ◁ (mm ▷ (a₃' ≫ a₃)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ν' ▷ h₂ ⊗≫ H ◁ V₂.hom ⊗≫ (Pc.inv ≫ Pc.hom) ▷ (k ≫ a₃) ⊗≫
          (H ≫ a₁' ≫ k) ◁ (η₃.hom ▷ a₃) ⊗≫ H ◁ (V₂.inv ▷ (a₃' ≫ a₃)) ⊗≫ ν ▷ (h₂ ≫ a₃' ≫ a₃) ⊗≫
          c₁ ◁ (mm ▷ (a₃' ≫ a₃)) ⊗≫ 𝟙 _ := by
        rw [hA, hB]
    _ = 𝟙 _ ⊗≫ ν' ▷ h₂ ⊗≫
          H ◁ (𝟙 _ ⊗≫ V₂.hom ⊗≫ (a₁' ≫ k) ◁ (η₃.hom ▷ a₃) ⊗≫ V₂.inv ▷ (a₃' ≫ a₃) ⊗≫ 𝟙 _ :
            c₁' ≫ h₂ ⟶ (c₁' ≫ h₂) ≫ a₃' ≫ a₃) ⊗≫
          ν ▷ (h₂ ≫ a₃' ≫ a₃) ⊗≫ c₁ ◁ (mm ▷ (a₃' ≫ a₃)) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ν' ▷ h₂ ⊗≫
          H ◁ (𝟙 _ ⊗≫ (c₁' ≫ h₂) ◁ ε₃.inv ⊗≫ 𝟙 _ : c₁' ≫ h₂ ⟶ (c₁' ≫ h₂) ≫ a₃' ≫ a₃) ⊗≫
          ν ▷ (h₂ ≫ a₃' ≫ a₃) ⊗≫ c₁ ◁ (mm ▷ (a₃' ≫ a₃)) ⊗≫ 𝟙 _ := by
        rw [h3]
    _ = 𝟙 _ ⊗≫ ν' ▷ h₂ ⊗≫
          ((H ≫ c₁' ≫ h₂) ◁ ε₃.inv ≫
            (𝟙 _ ⊗≫ ν ▷ h₂ ⊗≫ c₁ ◁ mm ⊗≫ 𝟙 _ : H ≫ c₁' ≫ h₂ ⟶ c₁ ≫ d₂) ▷ (a₃' ≫ a₃)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ν' ▷ h₂ ⊗≫
          ((𝟙 _ ⊗≫ ν ▷ h₂ ⊗≫ c₁ ◁ mm ⊗≫ 𝟙 _ : H ≫ c₁' ≫ h₂ ⟶ c₁ ≫ d₂) ▷ 𝟙 _ ≫ (c₁ ≫ d₂) ◁ ε₃.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (ν' ≫ ν) ▷ h₂ ⊗≫ c₁ ◁ mm ⊗≫ (c₁ ≫ d₂) ◁ ε₃.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hν]; bicategory

end Generic

-- PIECE INSTANCE
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The two five-strand cells cancel.** `fiveStrand Y Z Z' X X'` inverted, then `tetraRightFiveStrand X X' Y Z Z'` (in front of
`a_{Y,Ez,Ex}`) is the tensorator of `U_Y ⊗ −` at `Z' ⊗ a_{Z,X',X}`, `a•_{Z',Z,Ex}` and `closeRebracket Z Z' X X'` under `U_Y ⊗ −`, then the
inverse counit of `a_{Y,Ez,Ex}`; the associators and unitors of `B` are written out (the form in which a pseudofunctor carries the identity). -/
theorem tetraRightFiveStrand_fiveStrand_inv (X X' Y Z Z' : B) :
    (fiveStrand Y Z Z' X X').inv ≫ (α_ (assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) (assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) (assoc Y (Z' ⊗ Z) (X' ⊗ X))).inv ≫
        (Iso.refl ((assocInv (Y ⊗ Z') (Z ⊗ X') X ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X)) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X ≫ (assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X))) ≪⊗≫ tetraRightFiveStrand X X' Y Z Z').hom ▷ assoc Y (Z' ⊗ Z) (X' ⊗ X) =
      (α_ (assoc Y Z' ((Z ⊗ X') ⊗ X)) (𝟙 Y ⊗ₘ (𝟙 Z' ⊗ₘ assoc Z X' X)) (𝟙 Y ⊗ₘ assocInv Z' Z (X' ⊗ X))).hom ≫
        assoc Y Z' ((Z ⊗ X') ⊗ X) ◁ (((tensorLeftComp Y (𝟙 Z' ⊗ₘ assoc Z X' X) (assocInv Z' Z (X' ⊗ X))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (closeRebracket Z Z' X X').hom)) ≫
          (ρ_ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X))).inv ≫ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) ◁ (assocCounit Y (Z' ⊗ Z) (X' ⊗ X)).inv ≫
          (α_ (𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) (assocInv Y (Z' ⊗ Z) (X' ⊗ X)) (assoc Y (Z' ⊗ Z) (X' ⊗ X))).inv) ≫
        (α_ (assoc Y Z' ((Z ⊗ X') ⊗ X)) ((𝟙 Y ⊗ₘ (assocInv Z' (Z ⊗ X') X ≫ (assocInv Z' Z X' ⊗ₘ 𝟙 X) ≫ assoc (Z' ⊗ Z) X' X)) ≫ assocInv Y (Z' ⊗ Z) (X' ⊗ X)) (assoc Y (Z' ⊗ Z) (X' ⊗ X))).inv := by
  have hS : (pentShiftRight Y Z' Z (X' ⊗ X)).inv = 𝟙 _ ⊗≫ assoc (Y ⊗ Z') Z (X' ⊗ X) ◁ (pentVar₂ Y Z' Z (X' ⊗ X)).hom ⊗≫
      (assocUnit (Y ⊗ Z') Z (X' ⊗ X)).inv ▷ ((assoc Y Z' Z ⊗ₘ 𝟙 (X' ⊗ X)) ≫ assoc Y (Z' ⊗ Z) (X' ⊗ X)) ⊗≫ 𝟙 _ := by
    simp only [pentShiftRight, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv]
    bicategory
  have hV₁ : (pentVar₁ (Y ⊗ Z') Z X' X).inv = 𝟙 _ ⊗≫ assoc (Y ⊗ Z') (Z ⊗ X') X ◁ (pentagonCell (Y ⊗ Z') Z X' X).inv ⊗≫
      (assocUnit (Y ⊗ Z') (Z ⊗ X') X).inv ▷ ((assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 X) ≫ assoc ((Y ⊗ Z') ⊗ Z) X' X) ⊗≫ 𝟙 _ := by
    rw [pentVar₁_eq_unit_pentagonCell]
    simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  have hν : ((assocNat (𝟙 Y) (𝟙 Z') (assoc Z X' X)).inv ≫ (tensorIdLeft Y Z' (assoc Z X' X)).hom ▷ assoc Y Z' (Z ⊗ (X' ⊗ X))) ≫
      ((tensorIdLeft Y Z' (assoc Z X' X)).inv ▷ assoc Y Z' (Z ⊗ (X' ⊗ X)) ≫ (assocNat (𝟙 Y) (𝟙 Z') (assoc Z X' X)).hom) = 𝟙 _ := by
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id]
  have key := five_strand_pair_cancel (assocCounit (Y ⊗ Z') Z (X' ⊗ X)) (assocUnit (Y ⊗ Z') Z (X' ⊗ X))
    (assocCounit_inv_assocUnit_inv_left_id (Y ⊗ Z') Z (X' ⊗ X)) (assocCounit (Y ⊗ Z') (Z ⊗ X') X) (assocUnit (Y ⊗ Z') (Z ⊗ X') X)
    (assocCounit_inv_assocUnit_inv_left_id (Y ⊗ Z') (Z ⊗ X') X) (assocUnit Y (Z' ⊗ Z) (X' ⊗ X)) (assocCounit Y (Z' ⊗ Z) (X' ⊗ X))
    (assocUnit_assocCounit_left_id Y (Z' ⊗ Z) (X' ⊗ X)) (pentVar₂ Y Z' Z (X' ⊗ X)) (pentShiftRight Y Z' Z (X' ⊗ X)) (hS.trans (by bicategory))
    (pentVar₁ (Y ⊗ Z') Z X' X) (pentagonCell (Y ⊗ Z') Z X' X) (hV₁.trans (by bicategory)) _ _ hν
    ((tensorLeftComp Y (𝟙 Z' ⊗ₘ assoc Z X' X) (assocInv Z' Z (X' ⊗ X))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (closeRebracket Z Z' X X').hom))
  refine Eq.trans ?_ (key.trans ?_)
  · rw [closeRebracket_eq_pentagonCell_symm]
    simp only [fiveStrand, tetraRightFiveStrand, tensorLeftIso₁₁, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
    bicategory
  · bicategory

end Cattrace.BraidedMonoidalBicategory
