import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarTensorRightAssocNatSwap
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The mate step for the shape of `pentVar₄` (bare bicategory)

Part of the second probe of the weak unit-leaf family ((Ξ₂), `lem_braiding_unit_u_tensor_weak`): the unit forms of the pentagon variants that hand GR's proof consumes (G3 hand UE3, 2026-12-02, on hand PX's route; layout of hand RC, `Weak/ThreeBlockCells/PentVarUnitForms/`). `pentVar₄` is the full reversal `fullMate` of a (V4)(V2) variation `Θ` of `π⁻¹`, with a nested four-letter counit. Five generic lemmas, no monoidal structure:

* `fullMate_whiskerRight_varTgtFirst` — a full reversal whiskered behind by `r`, followed by the (V2) mate of `Λ : r ≅ G ≫ T` along `G`, is `Λ`, the inverse of the reversed cell and the counit (one exchange, the left triangle of `G`);
* `fullMate_varTgtLast_varTgtFirst_collapse` — for the cell `Θ` and the counit of `pentVar₄`: `Θ⁻¹` followed by the counit is the unit of `q`, `π`, the counits of `s₂` and `s₃`, the inverse unit of `q` (one exchange, the left triangle of `p` inverted);
* `whiskerLeft_eq_unit_slide` — a cell `Φ : W ≫ q ⟶ 𝟙` behind `q` is the same cell in front of a unit pair of `q` (the left triangle of `q`, one exchange);
* `whiskerLeft_unit_slide_sandwich` — the same cell between `K⁻¹` and `K`, for `K : q ≫ m ≅ U`, is the collapsed cell `q ≫ W ⟶ 𝟙` in front of `U` (one exchange);
* `fullMate_varTgtLast_varTgtFirst_mate_form` — the mate step: from the class axiom in the shape "`π`, `Λ₃⁻¹` = `K`, `Λ₀⁻¹`, `C₁`, `N`, `t`" (hypothesis `H`), the variant whiskered by `r` and collapsed by the mate of `Λ₀` is `C₁`, the mate of `N` along `s₂` and `k`, `t`, the mate of `Λ₃`, `K` and the inverse unit of `k`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- A full reversal `fullMate εF ηG Γ : F' ≅ G'` whiskered behind by `r`, followed by the (V2) mate along `G` of `Λ : r ≅ G ≫ T`: it is `Λ`
behind `F'`, then `Γ⁻¹`, then the counit `εF` (the unit of `G` in the reversal meets the counit of `G` in the mate: the left triangle of `G`). -/
theorem fullMate_whiskerRight_varTgtFirst {a b c : C} {F G : a ⟶ b} {F' G' : b ⟶ a}
    (εF : F' ≫ F ≅ 𝟙 b) (ηG : 𝟙 a ≅ G ≫ G') (εG : G' ≫ G ≅ 𝟙 b)
    (triG : ηG.hom ▷ G ≫ (α_ G G' G).hom ≫ G ◁ εG.hom = (λ_ G).hom ≫ (ρ_ G).inv)
    (Γ : F ≅ G) {r : a ⟶ c} {T : b ⟶ c} (Λ : r ≅ G ≫ T) :
    (𝟙 _ ⊗≫ (fullMate εF ηG Γ).hom ▷ r ⊗≫ (varTgtFirst εG Λ).hom ⊗≫ 𝟙 _ : F' ≫ r ⟶ T) =
      𝟙 _ ⊗≫ F' ◁ Λ.hom ⊗≫ F' ◁ Γ.inv ▷ T ⊗≫ εF.hom ▷ T ⊗≫ 𝟙 _ := by
  have hΛ : ηG.hom ▷ r ≫ (α_ G G' r).hom ≫ G ◁ (varTgtFirst εG Λ).hom = (λ_ r).hom ≫ Λ.hom := by
    have h := unit_whiskerLeft_varTgtFirst_cancel ηG εG triG Λ.hom
    rw [← h]
    simp only [varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.hom_inv_id_assoc]
  calc _ = 𝟙 _ ⊗≫ F' ◁ ηG.hom ▷ r ⊗≫
          ((𝟙 _ ⊗≫ F' ◁ Γ.inv ⊗≫ εF.hom : F' ≫ G ⟶ 𝟙 b) ▷ (G' ≫ r) ≫ 𝟙 b ◁ (varTgtFirst εG Λ).hom) ⊗≫ 𝟙 _ := by
        simp only [fullMate, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ F' ◁ ηG.hom ▷ r ⊗≫
          ((F' ≫ G) ◁ (varTgtFirst εG Λ).hom ≫ (𝟙 _ ⊗≫ F' ◁ Γ.inv ⊗≫ εF.hom : F' ≫ G ⟶ 𝟙 b) ▷ T) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ F' ◁ (ηG.hom ▷ r ≫ (α_ G G' r).hom ≫ G ◁ (varTgtFirst εG Λ).hom) ⊗≫
          (𝟙 _ ⊗≫ F' ◁ Γ.inv ⊗≫ εF.hom : F' ≫ G ⟶ 𝟙 b) ▷ T ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hΛ]
        bicategory

/-- The collapse of the cell and the counit of `pentVar₄`: for `π : p ≫ G ≫ q ≅ s₂ ≫ s₃`, the cell `Θ = varTgtLast ηq (varTgtFirst εp π⁻¹)`
inverted, followed by the four-letter counit `compCounit₂ (compCounit₂ ηp⁻¹ (compCounit₂ ε₂ ε₃)) ηq⁻¹`, is the unit of `q`, then `π`, the
counits of `s₂` and `s₃`, and the inverse unit of `q`: the inverse counit of `p` that `Θ⁻¹` inserts meets the inverse unit of `p` of the
four-letter counit (one exchange with `π`, the left triangle of `p` inverted). -/
theorem fullMate_varTgtLast_varTgtFirst_collapse {V₀ V₁ V₂ V₃ V₄ : C}
    {p : V₀ ⟶ V₁} {p' : V₁ ⟶ V₀} (ηp : 𝟙 V₀ ≅ p ≫ p') (εp : p' ≫ p ≅ 𝟙 V₁)
    (trip : ηp.hom ▷ p ≫ (α_ p p' p).hom ≫ p ◁ εp.hom = (λ_ p).hom ≫ (ρ_ p).inv)
    {G : V₁ ⟶ V₂} {q : V₂ ⟶ V₃} {q' : V₃ ⟶ V₂} (ηq : 𝟙 V₂ ≅ q ≫ q')
    {s₂ : V₀ ⟶ V₄} {s₂' : V₄ ⟶ V₀} (ε₂ : s₂' ≫ s₂ ≅ 𝟙 V₄)
    {s₃ : V₄ ⟶ V₃} {s₃' : V₃ ⟶ V₄} (ε₃ : s₃' ≫ s₃ ≅ 𝟙 V₃)
    (π : p ≫ G ≫ q ≅ s₂ ≫ s₃) :
    (𝟙 _ ⊗≫ (q ≫ (s₃' ≫ s₂') ≫ p) ◁ (varTgtLast ηq (varTgtFirst εp π.symm)).inv ⊗≫
        (compCounit₂ (compCounit₂ ηp.symm (compCounit₂ ε₂ ε₃)) ηq.symm).hom ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ G ⟶ 𝟙 V₂) =
      𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ ηq.hom ⊗≫
        q ◁ (𝟙 _ ⊗≫ (s₃' ≫ s₂') ◁ π.hom ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : (s₃' ≫ s₂' ≫ p ≫ G) ≫ q ⟶ 𝟙 V₃) ▷ q' ⊗≫
        ηq.inv ⊗≫ 𝟙 _ := by
  have hp : p ◁ εp.inv ≫ (α_ p p' p).inv ≫ ηp.inv ▷ p = (ρ_ p).hom ≫ (λ_ p).inv := by
    have h : whiskerRightIso ηp p ≪≫ α_ p p' p ≪≫ whiskerLeftIso p εp = λ_ p ≪≫ (ρ_ p).symm := Iso.ext trip
    have h' := congrArg Iso.inv h
    simpa only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc] using h'
  calc _ = 𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ ηq.hom ⊗≫
          (q ≫ s₃' ≫ s₂') ◁ (p ◁ εp.inv ▷ (G ≫ q) ⊗≫ ((p ≫ p') ◁ π.hom ≫ ηp.inv ▷ (s₂ ≫ s₃))) ▷ q' ⊗≫
          q ◁ (𝟙 _ ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : s₃' ≫ s₂' ≫ s₂ ≫ s₃ ⟶ 𝟙 V₃) ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ := by
        simp only [varTgtLast, varTgtFirst, compCounit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
          whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ ηq.hom ⊗≫
          (q ≫ s₃' ≫ s₂') ◁ (p ◁ εp.inv ▷ (G ≫ q) ⊗≫ (ηp.inv ▷ (p ≫ G ≫ q) ≫ 𝟙 V₀ ◁ π.hom)) ▷ q' ⊗≫
          q ◁ (𝟙 _ ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : s₃' ≫ s₂' ≫ s₂ ≫ s₃ ⟶ 𝟙 V₃) ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ ηq.hom ⊗≫
          (q ≫ s₃' ≫ s₂') ◁ ((p ◁ εp.inv ≫ (α_ p p' p).inv ≫ ηp.inv ▷ p) ▷ (G ≫ q)) ▷ q' ⊗≫ (q ≫ s₃' ≫ s₂') ◁ π.hom ▷ q' ⊗≫
          q ◁ (𝟙 _ ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : s₃' ≫ s₂' ≫ s₂ ≫ s₃ ⟶ 𝟙 V₃) ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hp]
        bicategory

/-- A cell `Φ : W ≫ q ⟶ 𝟙` behind `q` is the same cell in front of a unit pair of `q`: insert the unit of `q` behind `q ≫ W`, apply `Φ` to
`W` and the new `q`, remove the first `q` with the new `q'` (the left triangle of `q`, one exchange). -/
theorem whiskerLeft_eq_unit_slide {b c : C} {q : b ⟶ c} {q' : c ⟶ b} (ηq : 𝟙 b ≅ q ≫ q') (εq : q' ≫ q ≅ 𝟙 c)
    (triq : ηq.hom ▷ q ≫ (α_ q q' q).hom ≫ q ◁ εq.hom = (λ_ q).hom ≫ (ρ_ q).inv)
    {W : c ⟶ b} (Φ : W ≫ q ⟶ 𝟙 c) :
    (𝟙 _ ⊗≫ q ◁ Φ ⊗≫ 𝟙 _ : q ≫ W ≫ q ⟶ q) =
      𝟙 _ ⊗≫ (q ≫ W) ◁ ηq.hom ▷ q ⊗≫ q ◁ Φ ▷ (q' ≫ q) ⊗≫ ηq.inv ▷ q ⊗≫ 𝟙 _ := by
  have hq : ηq.inv ▷ q = (α_ q q' q).hom ≫ q ◁ εq.hom ≫ (ρ_ q).hom ≫ (λ_ q).inv := by
    have t2 : ηq.hom ▷ q ≫ (α_ q q' q).hom ≫ q ◁ εq.hom ≫ (ρ_ q).hom ≫ (λ_ q).inv = 𝟙 _ := by
      have h := congrArg (fun t => t ≫ (ρ_ q).hom ≫ (λ_ q).inv) triq
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id] at h
      exact h
    rw [← cancel_epi (ηq.hom ▷ q), hom_inv_whiskerRight, t2]
  calc _ = 𝟙 _ ⊗≫ (q ≫ W) ◁ (ηq.hom ▷ q ≫ (α_ q q' q).hom ≫ q ◁ εq.hom) ⊗≫ q ◁ Φ ⊗≫ 𝟙 _ := by
        rw [triq]
        bicategory
    _ = 𝟙 _ ⊗≫ (q ≫ W) ◁ ηq.hom ▷ q ⊗≫ q ◁ ((W ≫ q) ◁ εq.hom ≫ Φ ▷ 𝟙 c) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (q ≫ W) ◁ ηq.hom ▷ q ⊗≫ q ◁ (Φ ▷ (q' ≫ q) ≫ 𝟙 c ◁ εq.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        rw [hq]
        bicategory

/-- The slide between a cell and its inverse: for `K : q ≫ m ≅ U`, the cell `Φ : W ≫ q ⟶ 𝟙` applied between `K⁻¹` and `K` is the cell
`(q ≫ W) ◁ η_q ; q ◁ Φ ▷ q' ; η_q⁻¹ : q ≫ W ⟶ 𝟙` in front of `U` (`whiskerLeft_eq_unit_slide`, one exchange with `K⁻¹`, `K⁻¹ ; K = 𝟙`). -/
theorem whiskerLeft_unit_slide_sandwich {b c d : C} {q : b ⟶ c} {q' : c ⟶ b} (ηq : 𝟙 b ≅ q ≫ q') (εq : q' ≫ q ≅ 𝟙 c)
    (triq : ηq.hom ▷ q ≫ (α_ q q' q).hom ≫ q ◁ εq.hom = (λ_ q).hom ≫ (ρ_ q).inv)
    {W : c ⟶ b} (Φ : W ≫ q ⟶ 𝟙 c) {m : c ⟶ d} {U : b ⟶ d} (K : q ≫ m ≅ U) :
    (𝟙 _ ⊗≫ (q ≫ W) ◁ K.inv ⊗≫ q ◁ Φ ▷ m ⊗≫ K.hom ⊗≫ 𝟙 _ : q ≫ W ≫ U ⟶ U) =
      𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (q ≫ W) ◁ ηq.hom ⊗≫ q ◁ Φ ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ : q ≫ W ⟶ 𝟙 b) ▷ U ⊗≫ 𝟙 _ := by
  have h3 := whiskerLeft_eq_unit_slide ηq εq triq Φ
  calc _ = 𝟙 _ ⊗≫ (q ≫ W) ◁ K.inv ⊗≫ (𝟙 _ ⊗≫ q ◁ Φ ⊗≫ 𝟙 _ : q ≫ W ≫ q ⟶ q) ▷ m ⊗≫ K.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (q ≫ W) ◁ K.inv ⊗≫
          (𝟙 _ ⊗≫ (q ≫ W) ◁ ηq.hom ▷ q ⊗≫ q ◁ Φ ▷ (q' ≫ q) ⊗≫ ηq.inv ▷ q ⊗≫ 𝟙 _ : q ≫ W ≫ q ⟶ q) ▷ m ⊗≫ K.hom ⊗≫ 𝟙 _ := by
        rw [h3]
    _ = 𝟙 _ ⊗≫ ((q ≫ W) ◁ K.inv ≫
          (𝟙 _ ⊗≫ (q ≫ W) ◁ ηq.hom ⊗≫ q ◁ Φ ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ : q ≫ W ⟶ 𝟙 b) ▷ (q ≫ m)) ⊗≫ K.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((𝟙 _ ⊗≫ (q ≫ W) ◁ ηq.hom ⊗≫ q ◁ Φ ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ : q ≫ W ⟶ 𝟙 b) ▷ U ≫ 𝟙 b ◁ K.inv) ⊗≫
          K.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (q ≫ W) ◁ ηq.hom ⊗≫ q ◁ Φ ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ : q ≫ W ⟶ 𝟙 b) ▷ U ⊗≫ (K.inv ≫ K.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- **The mate step for the shape of `pentVar₄`.** `pentVar₄` is `fullMate εF ηG Θ` for `π : p ≫ G ≫ q ≅ s₂ ≫ s₃`, `Θ = varTgtLast ηq (varTgtFirst εp π⁻¹)` and the
four-letter counit `εF`. If `π` followed by `Λ₃⁻¹` is `K`, `Λ₀⁻¹`, `C₁`, `N`, `t` (hypothesis `H`: the class axiom, in its own orientation),
then the variant whiskered behind by `r` and collapsed by the (V2) mate of `Λ₀` along `G` is: `C₁`; the mate of `N` along `s₂` and `k` (the
unit of `k`, `N`, the counit of `s₂`); `t`; the (V2) mate of `Λ₃` along `s₃`; `K`; the inverse unit of `k`. Proof: both sides are `Λ₀` behind
`q ≫ s₃' ≫ s₂' ≫ p` followed by the collapsed cell `Z : q ≫ s₃' ≫ s₂' ≫ p ≫ G ⟶ 𝟙` in front of `T` — the left side by
`fullMate_whiskerRight_varTgtFirst` and `fullMate_varTgtLast_varTgtFirst_collapse`, the right side by two exchanges, `H` solved for
`C₁ ; N ; t ; Λ₃`, `whiskerLeft_unit_slide_sandwich` (the pair `K⁻¹`, `K`), one exchange of the unit of `k` and `ηk ; ηk⁻¹ = 𝟙`. -/
theorem fullMate_varTgtLast_varTgtFirst_mate_form {V₀ V₁ V₂ V₃ V₄ Q₁ Q₂ : C}
    {p : V₀ ⟶ V₁} {p' : V₁ ⟶ V₀} (ηp : 𝟙 V₀ ≅ p ≫ p') (εp : p' ≫ p ≅ 𝟙 V₁)
    (trip : ηp.hom ▷ p ≫ (α_ p p' p).hom ≫ p ◁ εp.hom = (λ_ p).hom ≫ (ρ_ p).inv)
    {G : V₁ ⟶ V₂} {G' : V₂ ⟶ V₁} (ηG : 𝟙 V₁ ≅ G ≫ G') (εG : G' ≫ G ≅ 𝟙 V₂)
    (triG : ηG.hom ▷ G ≫ (α_ G G' G).hom ≫ G ◁ εG.hom = (λ_ G).hom ≫ (ρ_ G).inv)
    {q : V₂ ⟶ V₃} {q' : V₃ ⟶ V₂} (ηq : 𝟙 V₂ ≅ q ≫ q') (εq : q' ≫ q ≅ 𝟙 V₃)
    (triq : ηq.hom ▷ q ≫ (α_ q q' q).hom ≫ q ◁ εq.hom = (λ_ q).hom ≫ (ρ_ q).inv)
    {s₂ : V₀ ⟶ V₄} {s₂' : V₄ ⟶ V₀} (ε₂ : s₂' ≫ s₂ ≅ 𝟙 V₄)
    {s₃ : V₄ ⟶ V₃} {s₃' : V₃ ⟶ V₄} (ε₃ : s₃' ≫ s₃ ≅ 𝟙 V₃)
    (π : p ≫ G ≫ q ≅ s₂ ≫ s₃)
    {r : V₁ ⟶ Q₁} {T : V₂ ⟶ Q₁} (Λ₀ : r ≅ G ≫ T)
    {k : Q₁ ⟶ Q₂} {k' : Q₂ ⟶ Q₁} (ηk : 𝟙 Q₁ ≅ k ≫ k')
    {m₁ : V₀ ⟶ Q₁} {m₂ n₂ : V₄ ⟶ Q₂} {m₃ : V₃ ⟶ Q₂}
    (C₁ : p ≫ r ⟶ m₁) (N : m₁ ≫ k ⟶ s₂ ≫ n₂) (t : n₂ ⟶ m₂) (Λ₃ : m₂ ≅ s₃ ≫ m₃) (K : q ≫ m₃ ≅ T ≫ k)
    (H : (𝟙 _ ⊗≫ π.hom ▷ m₃ ⊗≫ s₂ ◁ Λ₃.inv ⊗≫ 𝟙 _ : (p ≫ G ≫ q) ≫ m₃ ⟶ s₂ ≫ m₂) =
      𝟙 _ ⊗≫ (p ≫ G) ◁ K.hom ⊗≫ p ◁ Λ₀.inv ▷ k ⊗≫ C₁ ▷ k ⊗≫ N ⊗≫ s₂ ◁ t ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ (fullMate (compCounit₂ (compCounit₂ ηp.symm (compCounit₂ ε₂ ε₃)) ηq.symm) ηG
          (varTgtLast ηq (varTgtFirst εp π.symm))).hom ▷ r ⊗≫ (varTgtFirst εG Λ₀).hom ⊗≫ 𝟙 _ :
        q ≫ s₃' ≫ s₂' ≫ p ≫ r ⟶ T) =
      𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂') ◁ C₁ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ m₁) ◁ ηk.hom ⊗≫ (q ≫ s₃' ≫ s₂') ◁ N ▷ k' ⊗≫
        (q ≫ s₃') ◁ ε₂.hom ▷ (n₂ ≫ k') ⊗≫ (q ≫ s₃') ◁ t ▷ k' ⊗≫ q ◁ (varTgtFirst ε₃ Λ₃).hom ▷ k' ⊗≫ K.hom ▷ k' ⊗≫
        T ◁ ηk.inv ⊗≫ 𝟙 _ := by
  have h1 := fullMate_whiskerRight_varTgtFirst (compCounit₂ (compCounit₂ ηp.symm (compCounit₂ ε₂ ε₃)) ηq.symm) ηG εG triG
    (varTgtLast ηq (varTgtFirst εp π.symm)) Λ₀
  have h2 := fullMate_varTgtLast_varTgtFirst_collapse ηp εp trip (G := G) ηq ε₂ ε₃ π
  have hS : (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ K.inv ⊗≫
          q ◁ (𝟙 _ ⊗≫ (s₃' ≫ s₂') ◁ π.hom ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : (s₃' ≫ s₂' ≫ p ≫ G) ≫ q ⟶ 𝟙 V₃) ▷ m₃ ⊗≫ K.hom ⊗≫ 𝟙 _ :
          q ≫ (s₃' ≫ s₂' ≫ p ≫ G) ≫ T ≫ k ⟶ T ≫ k) =
      𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ ηq.hom ⊗≫ q ◁ (𝟙 _ ⊗≫ (s₃' ≫ s₂') ◁ π.hom ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : (s₃' ≫ s₂' ≫ p ≫ G) ≫ q ⟶ 𝟙 V₃) ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ G ⟶ 𝟙 V₂) ▷ (T ≫ k) ⊗≫ 𝟙 _ := by
    refine Eq.trans ?_ (Eq.trans (whiskerLeft_unit_slide_sandwich ηq εq triq
      (𝟙 _ ⊗≫ (s₃' ≫ s₂') ◁ π.hom ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : (s₃' ≫ s₂' ≫ p ≫ G) ≫ q ⟶ 𝟙 V₃) K) ?_) <;> bicategory
  have Hs : (𝟙 _ ⊗≫ C₁ ▷ k ⊗≫ N ⊗≫ s₂ ◁ (t ≫ Λ₃.hom) ⊗≫ 𝟙 _ : p ≫ r ≫ k ⟶ s₂ ≫ s₃ ≫ m₃) =
      𝟙 _ ⊗≫ p ◁ Λ₀.hom ▷ k ⊗≫ (p ≫ G) ◁ K.inv ⊗≫ π.hom ▷ m₃ ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ p ◁ (Λ₀.hom ≫ Λ₀.inv) ▷ k ⊗≫ C₁ ▷ k ⊗≫ N ⊗≫ s₂ ◁ (t ≫ Λ₃.hom) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]
          bicategory
      _ = 𝟙 _ ⊗≫ p ◁ Λ₀.hom ▷ k ⊗≫ (p ≫ G) ◁ (K.inv ≫ K.hom) ⊗≫ p ◁ Λ₀.inv ▷ k ⊗≫ C₁ ▷ k ⊗≫ N ⊗≫ s₂ ◁ (t ≫ Λ₃.hom) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]
          bicategory
      _ = 𝟙 _ ⊗≫ p ◁ Λ₀.hom ▷ k ⊗≫ (p ≫ G) ◁ K.inv ⊗≫
            (𝟙 _ ⊗≫ (p ≫ G) ◁ K.hom ⊗≫ p ◁ Λ₀.inv ▷ k ⊗≫ C₁ ▷ k ⊗≫ N ⊗≫ s₂ ◁ t ⊗≫ 𝟙 _ : (p ≫ G ≫ q) ≫ m₃ ⟶ s₂ ≫ m₂) ⊗≫
            s₂ ◁ Λ₃.hom ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ p ◁ Λ₀.hom ▷ k ⊗≫ (p ≫ G) ◁ K.inv ⊗≫
            (𝟙 _ ⊗≫ π.hom ▷ m₃ ⊗≫ s₂ ◁ Λ₃.inv ⊗≫ 𝟙 _ : (p ≫ G ≫ q) ≫ m₃ ⟶ s₂ ≫ m₂) ⊗≫
            s₂ ◁ Λ₃.hom ⊗≫ 𝟙 _ := by
          rw [← H]
      _ = 𝟙 _ ⊗≫ p ◁ Λ₀.hom ▷ k ⊗≫ (p ≫ G) ◁ K.inv ⊗≫ π.hom ▷ m₃ ⊗≫ s₂ ◁ (Λ₃.inv ≫ Λ₃.hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory
  refine Eq.trans (b := (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p) ◁ Λ₀.hom ⊗≫ (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ ηq.hom ⊗≫ q ◁ (𝟙 _ ⊗≫ (s₃' ≫ s₂') ◁ π.hom ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : (s₃' ≫ s₂' ≫ p ≫ G) ≫ q ⟶ 𝟙 V₃) ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ G ⟶ 𝟙 V₂) ▷ T ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ r ⟶ T)) ?_ ?_
  · rw [← h2]
    refine Eq.trans ?_ (Eq.trans (congrArg (fun (x : (q ≫ (s₃' ≫ s₂') ≫ p) ≫ r ⟶ T) =>
      (𝟙 _ ⊗≫ x ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ r ⟶ T)) h1) ?_) <;> bicategory
  · symm
    calc _ = 𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂') ◁ (C₁ ▷ 𝟙 Q₁ ≫ m₁ ◁ ηk.hom) ⊗≫ (q ≫ s₃' ≫ s₂') ◁ N ▷ k' ⊗≫
          (q ≫ s₃') ◁ (ε₂.hom ▷ (n₂ ≫ k') ≫ 𝟙 V₄ ◁ ((t ≫ Λ₃.hom) ▷ k')) ⊗≫
          q ◁ ε₃.hom ▷ (m₃ ≫ k') ⊗≫ K.hom ▷ k' ⊗≫ T ◁ ηk.inv ⊗≫ 𝟙 _ := by
          simp only [varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂') ◁ ((p ≫ r) ◁ ηk.hom ≫ C₁ ▷ (k ≫ k')) ⊗≫ (q ≫ s₃' ≫ s₂') ◁ N ▷ k' ⊗≫
          (q ≫ s₃') ◁ ((s₂' ≫ s₂) ◁ ((t ≫ Λ₃.hom) ▷ k') ≫ ε₂.hom ▷ ((s₃ ≫ m₃) ≫ k')) ⊗≫
          q ◁ ε₃.hom ▷ (m₃ ≫ k') ⊗≫ K.hom ▷ k' ⊗≫ T ◁ ηk.inv ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange C₁ ηk.hom, ← whisker_exchange ε₂.hom ((t ≫ Λ₃.hom) ▷ k')]
      _ = 𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ r) ◁ ηk.hom ⊗≫ (q ≫ s₃' ≫ s₂') ◁ (𝟙 _ ⊗≫ C₁ ▷ k ⊗≫ N ⊗≫ s₂ ◁ (t ≫ Λ₃.hom) ⊗≫ 𝟙 _ : p ≫ r ≫ k ⟶ s₂ ≫ s₃ ≫ m₃) ▷ k' ⊗≫
          (q ≫ s₃') ◁ ε₂.hom ▷ (s₃ ≫ m₃ ≫ k') ⊗≫ q ◁ ε₃.hom ▷ (m₃ ≫ k') ⊗≫ K.hom ▷ k' ⊗≫ T ◁ ηk.inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ r) ◁ ηk.hom ⊗≫ (q ≫ s₃' ≫ s₂') ◁ (𝟙 _ ⊗≫ p ◁ Λ₀.hom ▷ k ⊗≫ (p ≫ G) ◁ K.inv ⊗≫ π.hom ▷ m₃ ⊗≫ 𝟙 _ : p ≫ r ≫ k ⟶ s₂ ≫ s₃ ≫ m₃) ▷ k' ⊗≫
          (q ≫ s₃') ◁ ε₂.hom ▷ (s₃ ≫ m₃ ≫ k') ⊗≫ q ◁ ε₃.hom ▷ (m₃ ≫ k') ⊗≫ K.hom ▷ k' ⊗≫ T ◁ ηk.inv ⊗≫ 𝟙 _ := by
          rw [Hs]
      _ = 𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ r) ◁ ηk.hom ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p) ◁ Λ₀.hom ▷ (k ≫ k') ⊗≫
          (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ K.inv ⊗≫
          q ◁ (𝟙 _ ⊗≫ (s₃' ≫ s₂') ◁ π.hom ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : (s₃' ≫ s₂' ≫ p ≫ G) ≫ q ⟶ 𝟙 V₃) ▷ m₃ ⊗≫ K.hom ⊗≫ 𝟙 _ :
          q ≫ (s₃' ≫ s₂' ≫ p ≫ G) ≫ T ≫ k ⟶ T ≫ k) ▷ k' ⊗≫ T ◁ ηk.inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ r) ◁ ηk.hom ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p) ◁ Λ₀.hom ▷ (k ≫ k') ⊗≫
          (𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ ηq.hom ⊗≫ q ◁ (𝟙 _ ⊗≫ (s₃' ≫ s₂') ◁ π.hom ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : (s₃' ≫ s₂' ≫ p ≫ G) ≫ q ⟶ 𝟙 V₃) ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ G ⟶ 𝟙 V₂) ▷ (T ≫ k) ⊗≫ 𝟙 _ :
          q ≫ (s₃' ≫ s₂' ≫ p ≫ G) ≫ T ≫ k ⟶ T ≫ k) ▷ k' ⊗≫ T ◁ ηk.inv ⊗≫ 𝟙 _ := by
          rw [hS]
      _ = 𝟙 _ ⊗≫ ((q ≫ s₃' ≫ s₂' ≫ p ≫ r) ◁ ηk.hom ≫
          (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p) ◁ Λ₀.hom ⊗≫ (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ ηq.hom ⊗≫ q ◁ (𝟙 _ ⊗≫ (s₃' ≫ s₂') ◁ π.hom ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : (s₃' ≫ s₂' ≫ p ≫ G) ≫ q ⟶ 𝟙 V₃) ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ G ⟶ 𝟙 V₂) ▷ T ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ r ⟶ T) ▷ (k ≫ k')) ⊗≫ T ◁ ηk.inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p) ◁ Λ₀.hom ⊗≫ (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ ηq.hom ⊗≫ q ◁ (𝟙 _ ⊗≫ (s₃' ≫ s₂') ◁ π.hom ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : (s₃' ≫ s₂' ≫ p ≫ G) ≫ q ⟶ 𝟙 V₃) ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ G ⟶ 𝟙 V₂) ▷ T ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ r ⟶ T) ▷ 𝟙 Q₁ ≫
          T ◁ ηk.hom) ⊗≫ T ◁ ηk.inv ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p) ◁ Λ₀.hom ⊗≫ (𝟙 _ ⊗≫ (q ≫ s₃' ≫ s₂' ≫ p ≫ G) ◁ ηq.hom ⊗≫ q ◁ (𝟙 _ ⊗≫ (s₃' ≫ s₂') ◁ π.hom ⊗≫ s₃' ◁ ε₂.hom ▷ s₃ ⊗≫ ε₃.hom : (s₃' ≫ s₂' ≫ p ≫ G) ≫ q ⟶ 𝟙 V₃) ▷ q' ⊗≫ ηq.inv ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ G ⟶ 𝟙 V₂) ▷ T ⊗≫ 𝟙 _ : q ≫ s₃' ≫ s₂' ≫ p ≫ r ⟶ T) ⊗≫
          T ◁ (ηk.hom ≫ ηk.inv) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory

end Cattrace.MonoidalBicategory
