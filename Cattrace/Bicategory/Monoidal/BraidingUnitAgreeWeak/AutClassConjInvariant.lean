import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# The class of an automorphism of an invertible 1-cell, and its transport (Eckmann–Hilton)

DAG node `lem_braiding_unit_agree_weak_aut_class_conj_invariant` (G3; the generic brick (EH) of region B3b of the direct proof of
`lem_braiding_unit_2cells_agree_weak`, `lean/.sandbox/G3/braiding_unit_plan_BU/PLAN.md` §10.5, §11.1, §11.4). Any bicategory `C`, 0-cells `X Y`.

For an invertible 1-cell `W : X ⟶ Y` with inverse data `(W', ε : W ⊙ W' ≅ 𝟙 X)`, the **class** of an automorphism `φ : W ≅ W` is
`cl_W φ := ε⁻¹ ; (φ ▷ W') ; ε : 𝟙 X ≅ 𝟙 X` (`autClass`), an element of `Aut(𝟙 X)`, which is abelian by Eckmann–Hilton (`endo_id_comm`).

* (i) `autClass_trans`: `cl_W` is a homomorphism (`autClass_refl`, `autClass_comm`); `autClass_injective`: it is injective (given a unit
  `η : 𝟙 Y ≅ W' ⊙ W`, by the right cancellation of whiskering along `W'`, `lem_whisker_cancel_equivalence_section` (c)).
* (ii) `autClass_indep`: `cl_W` does not depend on the inverse data: for `(W', ε)`, `(W'', ε₂)` the classes agree. Proof: for the SAME
  inverse 1-cell (`autClass_eq_of_counit`) the two counits differ by `δ := ε⁻¹ ; ε₂ ∈ Aut(𝟙 X)` and `cl` changes by conjugation with `δ`,
  trivial since `Aut(𝟙 X)` is abelian; for two inverse 1-cells there is an iso `γ : W' ≅ W''` (`inverseIso`, from `η` and `ε₂` by the unitors
  and the associator) and `(W'', ε₃ := (W ◁ γ⁻¹) ; ε)` is inverse data again, with `cl_{ε₃} = cl_ε` by the interchange law
  (`autClass_eq_of_inverseIso`). No triangle identity is needed.
* (iii) `autClass_conj` (TRANSPORT): for an invertible `Π : W₁ ≅ W₂` and `ψ : W₂ ≅ W₂`, `cl_{W₁} (Π ; ψ ; Π⁻¹) = cl_{W₂} ψ`: compute `cl_{W₂}` with
  the inverse data `(W₁', (Π⁻¹ ▷ W₁') ; ε₁)` by (ii).
* `eq_iff_autClass_eq`: an equation `X_L ; Π ; Y_L = X_R ; Π ; Y_R` of invertible 2-cells holds iff `cl_{W₁} (X_R⁻¹ ; X_L) = cl_{W₂} (Y_R ; Y_L⁻¹)`
  — the conjugating `Π` drops out (the form region B3b applies to Stay's axiom (5) at `(I,I,I,I)`).
* Bookkeeping for the additive reading (PLAN.md §11.4): `relClass ε ρ₁ ρ₂ θ := cl_V (ρ₁⁻¹ ; θ ; ρ₂)`, the class of a 2-cell `θ : w₁ ≅ w₂` read
  through reference isos `ρᵢ : wᵢ ≅ V` to a fixed invertible `V`; `relClass_trans`: the class of a composite is the sum of the classes;
  `relClass_refl`, `relClass_injective`: two 2-cells with the same class are equal.

Source: no document states it; Eckmann–Hilton for `Aut(𝟙 X)` is Cheng–Gurski's degenerate-bicategory argument (`def_unit_endomorphism_symmetry`),
in the library as `whiskerLeft_eq_whiskerRight_of_iso_id` (`VerticalMate.lean`); the statement and the transport are the agent's (hand BU, forms
fixed by Probe 1 `lean/.sandbox/G3/braiding_unit_plan_BU/probes/BraidUnitProbe1.lean`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Bicategory

variable {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C}

/-- **Eckmann–Hilton**: the 2-cells `𝟙 X ⟶ 𝟙 X` commute. `u ; v = r°⁻¹ ; (u ▷ 𝟙) ; (𝟙 ◁ v) ; r°` (unitor naturality, `λ_{𝟙} = ρ_{𝟙}`),
and `(u ▷ 𝟙) ; (𝟙 ◁ v) = (𝟙 ◁ v) ; (u ▷ 𝟙)` by the interchange law. -/
theorem endo_id_comm {X : C} (u v : 𝟙 X ⟶ 𝟙 X) : u ≫ v = v ≫ u := by
  calc u ≫ v = 𝟙 _ ⊗≫ (u ▷ 𝟙 X ≫ 𝟙 X ◁ v) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 X ◁ v ≫ u ▷ 𝟙 X) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = v ≫ u := by bicategory

/-- `cl_W φ := ε⁻¹ ; (φ ▷ W') ; ε : 𝟙 X ≅ 𝟙 X`, the class of the automorphism `φ : W ≅ W` of the invertible 1-cell `W` with inverse
data `(W', ε : W ≫ W' ≅ 𝟙 X)`. -/
def autClass {W : X ⟶ Y} {W' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) (φ : W ≅ W) : 𝟙 X ≅ 𝟙 X :=
  ε.symm ≪≫ whiskerRightIso φ W' ≪≫ ε

@[simp] theorem autClass_hom {W : X ⟶ Y} {W' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) (φ : W ≅ W) :
    (autClass ε φ).hom = ε.inv ≫ φ.hom ▷ W' ≫ ε.hom := by
  simp [autClass]

/-- (i) `cl_W` is a homomorphism: `cl_W (φ ; φ') = cl_W φ ; cl_W φ'`. -/
theorem autClass_trans {W : X ⟶ Y} {W' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) (φ φ' : W ≅ W) :
    autClass ε (φ ≪≫ φ') = autClass ε φ ≪≫ autClass ε φ' := by
  ext
  simp [autClass, comp_whiskerRight]

theorem autClass_refl {W : X ⟶ Y} {W' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) :
    autClass ε (Iso.refl W) = Iso.refl (𝟙 X) := by
  ext
  simp [autClass]

/-- `Aut(𝟙 X)` is abelian: the classes commute. -/
theorem autClass_comm {W : X ⟶ Y} {W' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) (φ φ' : W ≅ W) :
    autClass ε φ ≪≫ autClass ε φ' = autClass ε φ' ≪≫ autClass ε φ := by
  ext
  exact endo_id_comm _ _

/-- (i) `cl_W` is injective, given a unit `η : 𝟙 Y ≅ W' ≫ W` of `W' ⊣ W`: `cl_W φ = cl_W φ'` gives `φ ▷ W' = φ' ▷ W'` (cancel `ε`), and
`− ▷ W'` is injective by the right cancellation along `W'` (`Bicategory.rightCancel_whiskerRight`, `lem_whisker_cancel_equivalence_section` (c)). -/
theorem autClass_injective {W : X ⟶ Y} {W' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) (η : 𝟙 Y ≅ W' ≫ W)
    {φ φ' : W ≅ W} (h : autClass ε φ = autClass ε φ') : φ = φ' := by
  have h1 : φ.hom ▷ W' = φ'.hom ▷ W' := by
    have h' := congrArg Iso.hom h
    simp only [autClass_hom] at h'
    rwa [Iso.cancel_iso_inv_left, cancel_mono] at h'
  ext
  calc φ.hom = Bicategory.rightCancel η (φ.hom ▷ W') := (Bicategory.rightCancel_whiskerRight η φ.hom).symm
    _ = Bicategory.rightCancel η (φ'.hom ▷ W') := by rw [h1]
    _ = φ'.hom := Bicategory.rightCancel_whiskerRight η φ'.hom

/-- (ii), same inverse 1-cell: two counits `ε, ε₂ : W ≫ W' ≅ 𝟙 X` give the same class. `ε₂ = ε ; δ` with `δ := ε⁻¹ ; ε₂ ∈ Aut(𝟙 X)`, so
`cl_{ε₂} φ = δ⁻¹ ; cl_ε φ ; δ = cl_ε φ` (`endo_id_comm`). -/
theorem autClass_eq_of_counit {W : X ⟶ Y} {W' : Y ⟶ X} (ε ε₂ : W ≫ W' ≅ 𝟙 X) (φ : W ≅ W) :
    autClass ε φ = autClass ε₂ φ := by
  ext
  simp only [autClass_hom]
  have hc := endo_id_comm (ε.inv ≫ φ.hom ▷ W' ≫ ε.hom) (ε.inv ≫ ε₂.hom)
  calc ε.inv ≫ φ.hom ▷ W' ≫ ε.hom
      = (ε₂.inv ≫ ε.hom) ≫ ((ε.inv ≫ ε₂.hom) ≫ (ε.inv ≫ φ.hom ▷ W' ≫ ε.hom)) := by simp
    _ = (ε₂.inv ≫ ε.hom) ≫ ((ε.inv ≫ φ.hom ▷ W' ≫ ε.hom) ≫ (ε.inv ≫ ε₂.hom)) := by rw [hc]
    _ = ε₂.inv ≫ φ.hom ▷ W' ≫ ε₂.hom := by simp

/-- (ii), two inverse 1-cells related by an iso `γ : W' ≅ W''`: the classes agree. With `ε₃ := (W ◁ γ⁻¹) ; ε : W ≫ W'' ≅ 𝟙 X`,
`cl_{ε₃} φ = ε⁻¹ ; (W ◁ γ) ; (φ ▷ W'') ; (W ◁ γ⁻¹) ; ε = cl_ε φ` by the interchange law, and `cl_{ε₂} = cl_{ε₃}` by `autClass_eq_of_counit`. -/
theorem autClass_eq_of_inverseIso {W : X ⟶ Y} {W' W'' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) (ε₂ : W ≫ W'' ≅ 𝟙 X)
    (γ : W' ≅ W'') (φ : W ≅ W) : autClass ε φ = autClass ε₂ φ := by
  rw [autClass_eq_of_counit ε₂ (whiskerLeftIso W γ.symm ≪≫ ε) φ]
  ext
  simp only [autClass_hom, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
    Iso.symm_inv, Category.assoc]
  rw [whisker_exchange_assoc]
  simp

/-- The canonical iso between two inverses of `W`: `W' ≅ W' ⊙ 𝟙 ≅ W' ⊙ (W ⊙ W'') ≅ (W' ⊙ W) ⊙ W'' ≅ 𝟙 ⊙ W'' ≅ W''`, from a unit
`η : 𝟙 Y ≅ W' ≫ W` and a counit `ε₂ : W ≫ W'' ≅ 𝟙 X`. -/
def inverseIso {W : X ⟶ Y} {W' W'' : Y ⟶ X} (η : 𝟙 Y ≅ W' ≫ W) (ε₂ : W ≫ W'' ≅ 𝟙 X) : W' ≅ W'' :=
  (ρ_ W').symm ≪≫ whiskerLeftIso W' ε₂.symm ≪≫ (α_ W' W W'').symm ≪≫ whiskerRightIso η.symm W'' ≪≫ λ_ W''

/-- (ii) `cl_W` does not depend on the inverse data `(W', ε)` vs `(W'', ε₂)` (a unit `η : 𝟙 Y ≅ W' ≫ W` of the first provides the iso
`inverseIso η ε₂ : W' ≅ W''`). -/
theorem autClass_indep {W : X ⟶ Y} {W' W'' : Y ⟶ X} (ε : W ≫ W' ≅ 𝟙 X) (ε₂ : W ≫ W'' ≅ 𝟙 X)
    (η : 𝟙 Y ≅ W' ≫ W) (φ : W ≅ W) : autClass ε φ = autClass ε₂ φ :=
  autClass_eq_of_inverseIso ε ε₂ (inverseIso η ε₂) φ

/-- (iii) TRANSPORT: conjugation by an invertible `Π : W₁ ≅ W₂` does not change the class: `cl_{W₁} (Π ; ψ ; Π⁻¹) = cl_{W₂} ψ`. Compute
`cl_{W₂}` with the inverse data `(W₁', (Π⁻¹ ▷ W₁') ; ε₁)` (`autClass_indep`, with the unit `η₁ ; (W₁' ◁ Π)` of `W₁' ⊣ W₂`); then both sides
are `ε₁⁻¹ ; ((Π ; ψ ; Π⁻¹) ▷ W₁') ; ε₁` (`comp_whiskerRight`). -/
theorem autClass_conj {W₁ W₂ : X ⟶ Y} {W₁' W₂' : Y ⟶ X} (ε₁ : W₁ ≫ W₁' ≅ 𝟙 X) (ε₂ : W₂ ≫ W₂' ≅ 𝟙 X)
    (η₁ : 𝟙 Y ≅ W₁' ≫ W₁) (Pi₀ : W₁ ≅ W₂) (ψ : W₂ ≅ W₂) :
    autClass ε₁ (Pi₀ ≪≫ ψ ≪≫ Pi₀.symm) = autClass ε₂ ψ := by
  rw [← autClass_indep (whiskerRightIso Pi₀.symm W₁' ≪≫ ε₁) ε₂ (η₁ ≪≫ whiskerLeftIso W₁' Pi₀) ψ]
  ext
  simp [autClass_hom, comp_whiskerRight]

/-- The consequence used by region B3b: an equation `X_L ; Π ; Y_L = X_R ; Π ; Y_R` of invertible 2-cells holds iff
`cl_{W₁} (X_R⁻¹ ; X_L) = cl_{W₂} (Y_R ; Y_L⁻¹)` — the conjugating `Π` drops out. (`⟹`: the equation is `X_R⁻¹ ; X_L = Π ; (Y_R ; Y_L⁻¹) ; Π⁻¹`,
take classes and transport (iii); `⟸`: the same by the injectivity (i).) -/
theorem eq_iff_autClass_eq {P Q W₁ W₂ : X ⟶ Y} {W₁' W₂' : Y ⟶ X} (ε₁ : W₁ ≫ W₁' ≅ 𝟙 X) (ε₂ : W₂ ≫ W₂' ≅ 𝟙 X)
    (η₁ : 𝟙 Y ≅ W₁' ≫ W₁) (XL XR : P ≅ W₁) (Pi₀ : W₁ ≅ W₂) (YL YR : W₂ ≅ Q) :
    XL ≪≫ Pi₀ ≪≫ YL = XR ≪≫ Pi₀ ≪≫ YR ↔
      autClass ε₁ (XR.symm ≪≫ XL) = autClass ε₂ (YR ≪≫ YL.symm) := by
  have key : (XL ≪≫ Pi₀ ≪≫ YL = XR ≪≫ Pi₀ ≪≫ YR) ↔
      (XR.symm ≪≫ XL = Pi₀ ≪≫ (YR ≪≫ YL.symm) ≪≫ Pi₀.symm) := by
    constructor
    · intro h
      have h' := congrArg Iso.hom h
      simp only [Iso.trans_hom] at h'
      ext
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      calc XR.inv ≫ XL.hom = XR.inv ≫ (XL.hom ≫ Pi₀.hom ≫ YL.hom) ≫ YL.inv ≫ Pi₀.inv := by simp
        _ = XR.inv ≫ (XR.hom ≫ Pi₀.hom ≫ YR.hom) ≫ YL.inv ≫ Pi₀.inv := by rw [h']
        _ = Pi₀.hom ≫ YR.hom ≫ YL.inv ≫ Pi₀.inv := by simp
    · intro h
      have h' := congrArg Iso.hom h
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at h'
      ext
      simp only [Iso.trans_hom]
      calc XL.hom ≫ Pi₀.hom ≫ YL.hom = XR.hom ≫ (XR.inv ≫ XL.hom) ≫ Pi₀.hom ≫ YL.hom := by simp
        _ = XR.hom ≫ (Pi₀.hom ≫ YR.hom ≫ YL.inv ≫ Pi₀.inv) ≫ Pi₀.hom ≫ YL.hom := by rw [h']
        _ = XR.hom ≫ Pi₀.hom ≫ YR.hom := by simp
  rw [key, ← autClass_conj ε₁ ε₂ η₁ Pi₀ (YR ≪≫ YL.symm)]
  exact ⟨fun h => by rw [h], autClass_injective ε₁ η₁⟩

/-! ### Bookkeeping for the additive reading: the class of a 2-cell between two words, through reference isos -/

/-- The class of a 2-cell `θ : w₁ ≅ w₂` between 1-cells `X ⟶ Y`, read through reference isos `ρ₁ : w₁ ≅ V`, `ρ₂ : w₂ ≅ V` to a fixed invertible
1-cell `V` with inverse data `ε`: `cl_V (ρ₁⁻¹ ; θ ; ρ₂)`. -/
def relClass {V : X ⟶ Y} {V' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) {w₁ w₂ : X ⟶ Y} (ρ₁ : w₁ ≅ V) (ρ₂ : w₂ ≅ V)
    (θ : w₁ ≅ w₂) : 𝟙 X ≅ 𝟙 X :=
  autClass ε (ρ₁.symm ≪≫ θ ≪≫ ρ₂)

/-- **The class of a composite is the sum of the classes** (the reference iso of the middle word cancels). -/
theorem relClass_trans {V : X ⟶ Y} {V' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) {w₁ w₂ w₃ : X ⟶ Y} (ρ₁ : w₁ ≅ V)
    (ρ₂ : w₂ ≅ V) (ρ₃ : w₃ ≅ V) (θ : w₁ ≅ w₂) (θ' : w₂ ≅ w₃) :
    relClass ε ρ₁ ρ₃ (θ ≪≫ θ') = relClass ε ρ₁ ρ₂ θ ≪≫ relClass ε ρ₂ ρ₃ θ' := by
  unfold relClass
  rw [← autClass_trans]
  congr 1
  ext
  simp

theorem relClass_refl {V : X ⟶ Y} {V' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) {w : X ⟶ Y} (ρ : w ≅ V) :
    relClass ε ρ ρ (Iso.refl w) = Iso.refl (𝟙 X) := by
  unfold relClass
  rw [← autClass_refl ε]
  congr 1
  ext
  simp

/-- Two 2-cells `w₁ ≅ w₂` with the same class are equal (given a unit `η : 𝟙 Y ≅ V' ≫ V`). -/
theorem relClass_injective {V : X ⟶ Y} {V' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) (η : 𝟙 Y ≅ V' ≫ V) {w₁ w₂ : X ⟶ Y}
    (ρ₁ : w₁ ≅ V) (ρ₂ : w₂ ≅ V) {θ θ' : w₁ ≅ w₂} (h : relClass ε ρ₁ ρ₂ θ = relClass ε ρ₁ ρ₂ θ') : θ = θ' := by
  have h1 := autClass_injective ε η h
  have h2 := congrArg Iso.hom h1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.cancel_iso_inv_left, cancel_mono] at h2
  exact Iso.ext h2

end Cattrace.Bicategory
