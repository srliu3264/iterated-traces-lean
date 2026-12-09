import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Fuse

/-! # The `Zt` box-move stage squares of side B: the generic cells

The library part `Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares` (G3; written for the side-B stage squares of
`lem_3_fold_twisting_gamma1_eq_slot`, re-housed from the scratch `g1bridges/SideB_Stg_Zt.lean`). The opening-stage squares `g1eBStg3A/B`,
`12A/B`, `13A/B`, `14A/B` of G4's `BricksB`/`EqStepsB*` parts are the slot step of `g1sB` at the closed slot `Z₁` against the
opening of the slot (conj side: `conjSlotOpen`; triangle side: `upperTriangleOpen`), all under `k` whiskered prefixes and
with a rest `z`. Two generic square shapes carry them:

* the **conj shape**: a square `σ : a ⊙ b ≅ a' ⊙ b'` whose source edge `a` is opened by `κ : a ≅ aᵒ` and whose target
  edge `b'` by `κ' : b' ≅ b'ᵒ`, against the opened square `τ : aᵒ ⊙ b ≅ a' ⊙ b'ᵒ`: `conj_rest_of` puts such an identity
  under a rest `z` in the form the generated squares have; `tlComp_lift_conj` lifts it through `U_X ⊗ −`;
* the **split shape** (a8b00's `tlComp_lift_split` hypothesis): the opened edge split into two, `h : E ≅ E₁ ⊙ E₂`,
  with the square `c` against the pasting of the two part squares `c₁`, `c₂`: a7c52's `Cattrace.split_rest_of` (the
  `Unnest` part, imported here) puts it under a rest.

The inner identities: `slotPast_conjSlotOpen` (the slot step past an event against the opening of the conjugated slot
into the box `U ⊗ f`: `slotPast_natural_iso` at `boxThroughBraid`, then `slotPast_boxUpper` (U2)) and its inverse form
`conjSlotOpen_slotPast_inv`; `upperTriangleOpen_split` (the box opened into `E*_8`, `C*_7` against an event `G`:
`upperTriangleOpen_slide` in the split form); `blockInterchange_split` (the interchange with a split event, from
`blockInterchange_comp_right` and `blockInterchange_natural_right`); `tlComp₂₂_symm_hom`.

Namespaces: `Cattrace.conj_rest_of` (any bicategory); `Cattrace.MonoidalBicategory.tlComp₂₂_symm_hom`,
`tlComp_lift_conj`, `blockInterchange_split`; `Cattrace.BraidedMonoidalBicategory.slotPast_conjSlotOpen`,
`conjSlotOpen_slotPast_inv` (where `conjSlotOpen` lives); `Cattrace.TwoDualizableData.upperTriangleOpen_split`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The conj square under a rest.** From `σ ; (a' ◁ κ') = (κ ▷ b) ; τ` (the square `σ` followed by the opening of its
target edge is the opening of its source edge followed by the opened square `τ`): the same with the rest `z` beside, in
the generated form `a°⁻¹ ; (σ ▷ z) ; a° ; (a' ◁ (κ' ▷ z)) = (κ ▷ (b ⊙ z)) ; a°⁻¹ ; (τ ▷ z) ; a°`. -/
theorem conj_rest_of {P Q Q' R S : C} {a ao : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ Q'} {b' b'o : Q' ⟶ R}
    {σ : a ≫ b ≅ a' ≫ b'} {κ : a ≅ ao} {κ' : b' ≅ b'o} {τ : ao ≫ b ≅ a' ≫ b'o}
    (H : σ.hom ≫ a' ◁ κ'.hom = κ.hom ▷ b ≫ τ.hom) (z : R ⟶ S) :
    (α_ a b z).inv ≫ σ.hom ▷ z ≫ (α_ a' b' z).hom ≫ a' ◁ (κ'.hom ▷ z) =
      κ.hom ▷ (b ≫ z) ≫ (α_ ao b z).inv ≫ τ.hom ▷ z ≫ (α_ a' b'o z).hom := by
  refine Eq.trans (b := (α_ a b z).inv ≫ (σ.hom ≫ a' ◁ κ'.hom) ▷ z ≫ (α_ a' b'o z).hom) ?_ ?_
  · bicategory
  · rw [H]
    bicategory

end Generic

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `tlComp₂₂ X` of an inverse square is the inverse of `tlComp₂₂ X` of the square. -/
theorem tlComp₂₂_symm_hom (X : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (h : a ≫ b ≅ a' ≫ b') : (tlComp₂₂ X h.symm).hom = (tlComp₂₂ X h).inv := by
  simp [tlComp₂₂, tlWhisk]

/-- **Lifting a conj identity through `U_X ⊗ −`** (`tlComp₂₂`, `tlWhisk`): the tensorator is natural in the square
(`postNat_whiskerLeft`, `postNat_whiskerRight` of `⊗` at the squares in `B × B`). -/
theorem tlComp_lift_conj (X : B) {P Q Q' R : B} {a ao : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ Q'} {b' b'o : Q' ⟶ R}
    {σ : a ≫ b ≅ a' ≫ b'} {κ : a ≅ ao} {κ' : b' ≅ b'o} {τ : ao ≫ b ≅ a' ≫ b'o}
    (H : σ.hom ≫ a' ◁ κ'.hom = κ.hom ▷ b ≫ τ.hom) :
    (tlComp₂₂ X σ).hom ≫ (𝟙 X ⊗ₘ a') ◁ (tlWhisk X κ').hom =
      (tlWhisk X κ).hom ▷ (𝟙 X ⊗ₘ b) ≫ (tlComp₂₂ X τ).hom := by
  have H' : σ ≪≫ whiskerLeftIso a' κ' = whiskerRightIso κ b ≪≫ τ := by
    ext
    simpa using H
  have p₁ : (Iso.prod (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm) σ :
        (𝟙 X ×ₘ a) ≫ (𝟙 X ×ₘ b) ≅ (𝟙 X ×ₘ a') ≫ (𝟙 X ×ₘ b')) ≪≫
      whiskerLeftIso (𝟙 X ×ₘ a') (Iso.prod (Iso.refl (𝟙 X)) κ' : (𝟙 X ×ₘ b') ≅ (𝟙 X ×ₘ b'o)) =
        (Iso.prod (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm) (σ ≪≫ whiskerLeftIso a' κ') :
          (𝟙 X ×ₘ a) ≫ (𝟙 X ×ₘ b) ≅ (𝟙 X ×ₘ a') ≫ (𝟙 X ×ₘ b'o)) := by
    ext
    all_goals
      dsimp
      simp
  have p₂ : whiskerRightIso (Iso.prod (Iso.refl (𝟙 X)) κ : (𝟙 X ×ₘ a) ≅ (𝟙 X ×ₘ ao)) (𝟙 X ×ₘ b) ≪≫
      (Iso.prod (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm) τ :
        (𝟙 X ×ₘ ao) ≫ (𝟙 X ×ₘ b) ≅ (𝟙 X ×ₘ a') ≫ (𝟙 X ×ₘ b'o)) =
        (Iso.prod (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm) (whiskerRightIso κ b ≪≫ τ) :
          (𝟙 X ×ₘ a) ≫ (𝟙 X ×ₘ b) ≅ (𝟙 X ×ₘ a') ≫ (𝟙 X ×ₘ b'o)) := by
    ext
    all_goals
      dsimp
      simp
  have e₁ := postNat_whiskerLeft (tensorFun B)
    (Iso.prod (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm) σ : (𝟙 X ×ₘ a) ≫ (𝟙 X ×ₘ b) ≅ (𝟙 X ×ₘ a') ≫ (𝟙 X ×ₘ b'))
    (Iso.prod (Iso.refl (𝟙 X)) κ' : (𝟙 X ×ₘ b') ≅ (𝟙 X ×ₘ b'o))
  have e₂ := postNat_whiskerRight (tensorFun B) (Iso.prod (Iso.refl (𝟙 X)) κ : (𝟙 X ×ₘ a) ≅ (𝟙 X ×ₘ ao))
    (Iso.prod (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm) τ : (𝟙 X ×ₘ ao) ≫ (𝟙 X ×ₘ b) ≅ (𝟙 X ×ₘ a') ≫ (𝟙 X ×ₘ b'o))
  rw [p₁, H', ← p₂, ← e₂] at e₁
  have e := congrArg Iso.hom e₁
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at e
  rw [tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft, whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat]
  exact e

/-- **The interchange with a split event**: for `h : g ≅ g₁ ⊙ g₂`, the split `U_X ⊗ h` followed by the pasting of the
interchanges of `f` with `g₁`, `g₂` is the interchange of `f` with `g` followed by the split `U_{X'} ⊗ h`
(`blockInterchange_natural_right` and `blockInterchange_comp_right`). -/
theorem blockInterchange_split {X X' Y Y' Y'' : B} (f : X ⟶ X') {g : Y ⟶ Y''} {g₁ : Y ⟶ Y'} {g₂ : Y' ⟶ Y''}
    (h : g ≅ g₁ ≫ g₂) :
    (tlComp₁₂ X h).hom ▷ (f ⊗ₘ 𝟙 Y'') ≫ (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).hom =
      (blockInterchange f g).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tlComp₁₂ X' h).hom := by
  have hc := congrArg Iso.hom (blockInterchange_comp_right f g₁ g₂)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hc
  have hn := blockInterchange_natural_right f h.hom
  simp only [tlComp₁₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← cancel_mono ((f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' g₁ g₂).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [← hn, hc]

end MonoidalBicategory

namespace BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The slot step past an event against the opening of the conjugated slot** (the conj-side stage square of a `Zt`
box move): `slotPast (b ⊙ (f ⊗ U) ⊙ b) G` followed by `conjSlotOpen f R'` whiskered is `conjSlotOpen f R` whiskered
followed by the box interchange under `U_{y₁} ⊗ −` — `slotPast_natural_iso` at `boxThroughBraid f`, then
`slotPast_boxUpper` (U2). -/
theorem slotPast_conjSlotOpen {y₁ y₂ R R' : B} (f : y₂ ⟶ y₂) (G : R ⟶ R') :
    slotPast (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁) G ≪≫
        whiskerRightIso (conjSlotOpen f R) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) (conjSlotOpen f R') ≪≫ tlComp₂₂ y₁ (blockInterchange f G) := by
  have h₁ := congrArg Iso.hom (slotPast_natural_iso (boxThroughBraid (y₁ := y₁) f) G)
  have h₂ := congrArg Iso.hom (slotPast_boxUpper y₁ f G)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h₁ h₂
  ext
  simp only [conjSlotOpen, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  rw [reassoc_of% h₁, h₂]

/-- `slotPast_conjSlotOpen` in the inverse form the generated squares use (the slot step as `(slotPast …).symm`, the
interchange as `tlComp₂₂ y₁ (blockInterchange f G).symm`). -/
theorem conjSlotOpen_slotPast_inv {y₁ y₂ R R' : B} (f : y₂ ⟶ y₂) (G : R ⟶ R') :
    (slotPast (braid y₁ y₂ ≫ (f ⊗ₘ 𝟙 y₁) ≫ braid y₂ y₁) G).symm.hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ◁ (conjSlotOpen f R').hom =
      (conjSlotOpen f R).hom ▷ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ≫ (tlComp₂₂ y₁ (blockInterchange f G).symm).hom := by
  rw [tlComp₂₂_symm_hom, Iso.symm_hom]
  have h := congrArg Iso.hom (slotPast_conjSlotOpen (y₁ := y₁) f G)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end BraidedMonoidalBicategory

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- **The opened triangle against an event, split form** (the triangle-side stage square of a `Zt` box move):
`upperTriangleOpen_slide` as a8b00's split identity — the opening `upperTriangleOpen d R₁` whiskered by `U_A ⊗ G`
followed by the pasting of the two moves (`E*_8` past `G`, `C*_7` past `G`, inverse forms) is the interchange backwards
followed by the opening at `R₂`. -/
theorem upperTriangleOpen_split (d : TwoDualizableData A) {R₁ R₂ : B} (G : R₁ ⟶ R₂) :
    (d.upperTriangleOpen R₁).hom ▷ (𝟙 A ⊗ₘ G) ≫
        (squarePaste (tlComp₂₂ A (srcBottomPast d.evDual G).symm)
          (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ G)).symm).hom =
      (blockInterchange d.TStar G).symm.hom ≫ (𝟙 A ⊗ₘ G) ◁ (d.upperTriangleOpen R₂).hom := by
  simp only [squarePaste_hom, Iso.symm_hom, tlComp₂₂_symm_hom]
  exact d.upperTriangleOpen_slide G

end TwoDualizableData

end Cattrace
