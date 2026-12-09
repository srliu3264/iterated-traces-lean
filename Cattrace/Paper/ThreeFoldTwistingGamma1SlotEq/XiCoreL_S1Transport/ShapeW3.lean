import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Lift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLayer
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkWalk
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma2

/-! # `XiCoreL_S1Transport.ShapeW3`: the W shape, piece A — the idle rest is a conjugation

HELPER MODULE (G1 worker, 2026-10-27; prefix `xcLS1_tw_`). A square whose strand edges carry an idle 1-cell `e` with `κ : e ≅ e'` is the
conjugate of the square at `e'` by the cells `xcLS1_tw_ins f κ = f ⊗ κ` inserted at the position of `e` (`xcLS1_tw_conj_of_nat` from the
hom-level naturalities `assocNat_natural₃`, `assocInvNat_natural₃`, `whiskerNatRight_conj_strand`; `whiskerNatLeft` of a conjugate); the
conjugates paste (`xcLS1_tw_compNat_conj`: the middle cells cancel; `xcLS1_tw_squarePaste_conj`: the strand cells tensor up); the eleven
squares of the statement's 𝕋 and 𝔼 that carry `e` directly (`xcLS1_tw_T₁_conj … T₇_conj`, `E₂ … E₅`); the sink form at a conjugated unit
constraint (`xcLS1_tw_sinkBr_cocycle`) and the nested unit constraint split (`xcLS1_tw_ιCons_split`). No `sorry`; standard axioms. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

/-- A 2-cell inserted at the second factor of a tensor: `f ⊗ κ` (`tlIso` for `f = 𝟙 W`). -/
abbrev xcLS1_tw_ins {A A' : B} (f : A ⟶ A') {X X' : B} {e e' : X ⟶ X'} (κ : e ≅ e') : f ⊗ₘ e ≅ f ⊗ₘ e' :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) κ)

theorem xcLS1_tw_ins_symm {A A' : B} (f : A ⟶ A') {X X' : B} {e e' : X ⟶ X'} (κ : e ≅ e') :
    xcLS1_tw_ins f κ.symm = (xcLS1_tw_ins f κ).symm := Iso.ext rfl

theorem xcLS1_tw_ins_trans {A A' : B} (f : A ⟶ A') {X X' : B} {e e' e'' : X ⟶ X'} (κ : e ≅ e') (κ' : e' ≅ e'') :
    xcLS1_tw_ins f (κ ≪≫ κ') = xcLS1_tw_ins f κ ≪≫ xcLS1_tw_ins f κ' := by
  ext; simp only [xcLS1_tw_ins, PrelaxFunctor.map₂Iso_hom, Iso.trans_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1; exact Prod.ext (by simp) (by simp)

omit [SymmetricMonoidalBicategory B] in
/-- A square natural in its two strand edges is the conjugate of the square at the new edges. -/
theorem xcLS1_tw_conj_of_nat {X X' Y Y' : B} {x x' : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y y' : Y ⟶ Y'} (ε : x ≅ x')
    (ε' : y ≅ y') (n : x ≫ s' ≅ s ≫ y) (n' : x' ≫ s' ≅ s ≫ y') (h : ε.hom ▷ s' ≫ n'.hom = n.hom ≫ s ◁ ε'.hom) :
    n = whiskerRightIso ε s' ≪≫ n' ≪≫ whiskerLeftIso s ε'.symm := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← Category.assoc, h, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- `assocNat f g −` is natural in the third 1-cell. -/
theorem xcLS1_tw_assocNat_conj {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Z ⟶ Z'} (κ : h ≅ h') :
    assocNat f g h =
      whiskerRightIso (xcLS1_tw_ins (f ⊗ₘ g) κ) (assoc X' Y' Z') ≪≫ assocNat f g h' ≪≫
        whiskerLeftIso (assoc X Y Z) (xcLS1_tw_ins f (xcLS1_tw_ins g κ)).symm :=
  xcLS1_tw_conj_of_nat _ _ _ _ (assocNat_natural₃ f g κ.hom)

/-- `assocInvNat f g −` is natural in the third 1-cell. -/
theorem xcLS1_tw_assocInvNat_conj {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Z ⟶ Z'} (κ : h ≅ h') :
    assocInvNat f g h =
      whiskerRightIso (xcLS1_tw_ins f (xcLS1_tw_ins g κ)) (assocInv X' Y' Z') ≪≫ assocInvNat f g h' ≪≫
        whiskerLeftIso (assocInv X Y Z) (xcLS1_tw_ins (f ⊗ₘ g) κ).symm := by
  have e := assocInvNat_natural₃ f g κ.hom
  rw [show (𝟙 f ×ₘ 𝟙 g : (f, g) ⟶ (f, g)) = 𝟙 (f, g) from rfl, PrelaxFunctor.map₂_id] at e
  exact xcLS1_tw_conj_of_nat _ _ _ _ e

/-- `whiskerNatRight n −` is natural in the idle strand. -/
theorem xcLS1_tw_whiskerNatRight_conj {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) {D D' : B} {k k' : D ⟶ D'} (κ : k ≅ k') :
    whiskerNatRight n k =
      whiskerRightIso (xcLS1_tw_ins x κ) (s' ⊗ₘ 𝟙 D') ≪≫ whiskerNatRight n k' ≪≫
        whiskerLeftIso (s ⊗ₘ 𝟙 D) (xcLS1_tw_ins y κ).symm := by
  refine xcLS1_tw_conj_of_nat _ _ _ _ ?_
  simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] using
    congrArg Iso.hom (whiskerNatRight_conj_strand n κ)

/-- `whiskerNatLeft f` of a conjugate is the conjugate by the inserted cells. -/
theorem xcLS1_tw_whiskerNatLeft_conj {A A' : B} (f : A ⟶ A') {X X' Y Y' : B} {x x' : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y}
    {y y' : Y ⟶ Y'} (ε : x ≅ x') (n : x' ≫ s' ≅ s ≫ y') (ε' : y ≅ y') :
    whiskerNatLeft f (whiskerRightIso ε s' ≪≫ n ≪≫ whiskerLeftIso s ε'.symm) =
      whiskerRightIso (xcLS1_tw_ins f ε) (𝟙 A' ⊗ₘ s') ≪≫ whiskerNatLeft f n ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ s) (xcLS1_tw_ins f ε').symm := by
  rw [whiskerNatLeft_whiskerRightIso, whiskerNatLeft_whiskerLeftIso]; rfl

/-- Two conjugates paste along their common middle edge: the middle cells cancel. -/
theorem xcLS1_tw_compNat_conj {P Q R S T U : B} {x x' : P ⟶ Q} {s₁ : Q ⟶ R} {t₁ : P ⟶ T} {y₁ y₁' : T ⟶ R}
    {s₂ : R ⟶ S} {t₂ : T ⟶ U} {y y' : U ⟶ S} (ε : x ≅ x') (n : x' ≫ s₁ ≅ t₁ ≫ y₁') (ε₁ : y₁ ≅ y₁')
    (m : y₁' ≫ s₂ ≅ t₂ ≫ y') (ε₂ : y ≅ y') :
    compNat (whiskerRightIso ε s₁ ≪≫ n ≪≫ whiskerLeftIso t₁ ε₁.symm)
        (whiskerRightIso ε₁ s₂ ≪≫ m ≪≫ whiskerLeftIso t₂ ε₂.symm) =
      whiskerRightIso ε (s₁ ≫ s₂) ≪≫ compNat n m ≪≫ whiskerLeftIso (t₁ ≫ t₂) ε₂.symm := by
  rw [compNat_conj_first, compNat_conj_middle, whiskerRightIso_symm_self_assoc, compNat_conj_last]

omit [SymmetricMonoidalBicategory B] in
/-- Two conjugates paste along the strand: the cells of the two strand edges tensor up. -/
theorem xcLS1_tw_squarePaste_conj {X X' X'' Y Y' Y'' : B} {a a₀ : X ⟶ X'} {b b₀ : X' ⟶ X''} {a' a₀' : Y ⟶ Y'}
    {b' b₀' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (ε : a ≅ a₀) (σ : a₀ ≫ w' ≅ w ≫ a₀') (ε' : a' ≅ a₀')
    (δ : b ≅ b₀) (τ : b₀ ≫ w'' ≅ w' ≫ b₀') (δ' : b' ≅ b₀') :
    squarePaste (whiskerRightIso ε w' ≪≫ σ ≪≫ whiskerLeftIso w ε'.symm)
        (whiskerRightIso δ w'' ≪≫ τ ≪≫ whiskerLeftIso w' δ'.symm) =
      whiskerRightIso (whiskerRightIso ε b ≪≫ whiskerLeftIso a₀ δ) w'' ≪≫ squarePaste σ τ ≪≫
        whiskerLeftIso w (whiskerRightIso ε'.symm b₀' ≪≫ whiskerLeftIso a' δ'.symm) := by
  rw [squarePaste_whiskerRight_first, squarePaste_whiskerRight_second, squarePaste_whiskerLeft_second,
    squarePaste_whiskerLeft_first]
  simp only [Iso.trans_assoc, whiskerRightIso_trans', whiskerLeftIso_trans']

section Sink
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)

/-- The sink form at a conjugated unit constraint: the inserted cells on both legs. -/
theorem xcLS1_tw_sinkBr_cocycle {R : B} {e e' : R ⟶ R} (κ : e ≅ e') (ι' : e' ≅ 𝟙 R) :
    xcLS1_tSinkBr F e (κ ≪≫ ι') =
      whiskerRightIso (xcLS1_tw_ins F κ) _ ≪≫
        whiskerLeftIso (F ⊗ₘ e') (whiskerRightIso (xcLS1_tw_ins (𝟙 (unitObj B)) κ) (lunit R)) ≪≫ xcLS1_tSinkBr F e' ι' := by
  have h1 : (𝟙 F ×ₘ (κ.hom ≫ ι'.hom) : (F ×ₘ e) ⟶ (F ×ₘ 𝟙 R)) = (𝟙 F ×ₘ κ.hom) ≫ (𝟙 F ×ₘ ι'.hom) := by simp
  have h2 : (𝟙 (𝟙 (unitObj B)) ×ₘ (κ.hom ≫ ι'.hom) : (𝟙 (unitObj B) ×ₘ e) ⟶ (𝟙 (unitObj B) ×ₘ 𝟙 R)) =
      (𝟙 (𝟙 (unitObj B)) ×ₘ κ.hom) ≫ (𝟙 (𝟙 (unitObj B)) ×ₘ ι'.hom) := by simp
  ext
  simp only [xcLS1_tSinkBr, xcLS1_tw_ins, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  rw [h1, h2, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc]

/-- The nested unit constraint splits off its inner conversion. -/
theorem xcLS1_tw_ιCons_split (P : B) {T : B} {e e' : T ⟶ T} (κ : e ≅ e') (ι' : e' ≅ 𝟙 T) :
    xcLS1_tιCons P (κ ≪≫ ι') = tlIso P κ ≪≫ xcLS1_tιCons P ι' := by
  simp only [xcLS1_tιCons, xcLS1_tιTens, tlIso_eq_tlWhisk]
  rw [← Iso.trans_assoc, ← tlWhisk_trans]

end Sink

section Squares
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W : B) {T : B} {e e' : T ⟶ T} (κ : e ≅ e')

/-- 𝕋's first square: natural in the idle rest. -/
theorem xcLS1_tw_T₁_conj :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (assocInvNat F (𝟙 W) e)) =
      whiskerRightIso (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) (xcLS1_tw_ins F (xcLS1_tw_ins (𝟙 W) κ)))) _ ≪≫
        whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (assocInvNat F (𝟙 W) e')) ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) (xcLS1_tw_ins (F ⊗ₘ 𝟙 W) κ))).symm := by
  rw [xcLS1_tw_assocInvNat_conj F (𝟙 W) κ, xcLS1_tw_whiskerNatLeft_conj, xcLS1_tw_whiskerNatLeft_conj]

theorem xcLS1_tw_T₂_conj :
    assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((F ⊗ₘ 𝟙 W) ⊗ₘ e) =
      whiskerRightIso (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) (xcLS1_tw_ins (F ⊗ₘ 𝟙 W) κ))) _ ≪≫
        assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((F ⊗ₘ 𝟙 W) ⊗ₘ e') ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ins (F ⊗ₘ 𝟙 W) κ)).symm :=
  xcLS1_tw_assocInvNat_conj (𝟙 Z₁) (𝟙 Z₂) (xcLS1_tw_ins (F ⊗ₘ 𝟙 W) κ)

theorem xcLS1_tw_T₃_conj :
    assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W) e =
      whiskerRightIso (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ins (F ⊗ₘ 𝟙 W) κ)) _ ≪≫
        assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W) e' ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ (F ⊗ₘ 𝟙 W)) κ).symm :=
  xcLS1_tw_assocInvNat_conj (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W) κ

theorem xcLS1_tw_T₄_conj :
    whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W)) e =
      whiskerRightIso (xcLS1_tw_ins ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ (F ⊗ₘ 𝟙 W)) κ) _ ≪≫
        whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W)) e' ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins ((F ⊗ₘ 𝟙 W) ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) κ).symm :=
  xcLS1_tw_whiskerNatRight_conj _ κ

theorem xcLS1_tw_T₅_conj :
    assocNat (F ⊗ₘ 𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e =
      whiskerRightIso (xcLS1_tw_ins ((F ⊗ₘ 𝟙 W) ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) κ) _ ≪≫
        assocNat (F ⊗ₘ 𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e' ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins (F ⊗ₘ 𝟙 W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ)).symm :=
  xcLS1_tw_assocNat_conj (F ⊗ₘ 𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ

theorem xcLS1_tw_T₆_conj :
    assocNat F (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e) =
      whiskerRightIso (xcLS1_tw_ins (F ⊗ₘ 𝟙 W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ)) _ ≪≫
        assocNat F (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e') ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins F (xcLS1_tw_ins (𝟙 W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ))).symm :=
  xcLS1_tw_assocNat_conj F (𝟙 W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ)

theorem xcLS1_tw_T₇_conj :
    whiskerNatLeft F (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e)) =
      whiskerRightIso (xcLS1_tw_ins F (xcLS1_tw_ins (𝟙 W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ))) _ ≪≫
        whiskerNatLeft F (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e')) ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins F (xcLS1_tw_ins (𝟙 W) (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) κ)))).symm := by
  rw [xcLS1_tw_assocNat_conj (𝟙 Z₁) (𝟙 Z₂) κ, xcLS1_tw_whiskerNatLeft_conj, xcLS1_tw_whiskerNatLeft_conj]

theorem xcLS1_tw_E₂_conj :
    assocInvNat (𝟙 Z₁) (𝟙 Z₂) (xcLS1_tw_ℓ W ⊗ₘ e) =
      whiskerRightIso (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) (xcLS1_tw_ins (xcLS1_tw_ℓ W) κ))) _ ≪≫
        assocInvNat (𝟙 Z₁) (𝟙 Z₂) (xcLS1_tw_ℓ W ⊗ₘ e') ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ins (xcLS1_tw_ℓ W) κ)).symm :=
  xcLS1_tw_assocInvNat_conj (𝟙 Z₁) (𝟙 Z₂) (xcLS1_tw_ins (xcLS1_tw_ℓ W) κ)

theorem xcLS1_tw_E₃_conj :
    assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ℓ W) e =
      whiskerRightIso (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ins (xcLS1_tw_ℓ W) κ)) _ ≪≫
        assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ℓ W) e' ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ xcLS1_tw_ℓ W) κ).symm :=
  xcLS1_tw_assocInvNat_conj (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ℓ W) κ

theorem xcLS1_tw_E₄_conj :
    whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ℓ W)) e =
      whiskerRightIso (xcLS1_tw_ins ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ xcLS1_tw_ℓ W) κ) _ ≪≫
        whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ℓ W)) e' ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins (xcLS1_tw_ℓ W ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) κ).symm :=
  xcLS1_tw_whiskerNatRight_conj _ κ

theorem xcLS1_tw_E₅_conj :
    assocNat (xcLS1_tw_ℓ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e =
      whiskerRightIso (xcLS1_tw_ins (xcLS1_tw_ℓ W ⊗ₘ (𝟙 Z₁ ⊗ₘ 𝟙 Z₂)) κ) _ ≪≫
        assocNat (xcLS1_tw_ℓ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e' ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins (xcLS1_tw_ℓ W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ)).symm :=
  xcLS1_tw_assocNat_conj (xcLS1_tw_ℓ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ

end Squares

/-- `Word.eraseTensR a b −` is natural in the idle 1-cell. -/
theorem xcLS1_tw_eraseTensR_conj {X Y Z W W' : B} (a : X ⟶ Y) (b : Y ⟶ Z) {c c' : W ⟶ W'} (κ : c ≅ c') :
    Word.eraseTensR a b c =
      xcLS1_tw_ins (a ≫ b) κ ≪≫ Word.eraseTensR a b c' ≪≫ (whiskerRightIso (xcLS1_tw_ins a κ) (b ⊗ₘ 𝟙 W')).symm := by
  have h := (tensorFun B).map₂_whisker_right (𝟙 a ×ₘ κ.inv : (a ×ₘ c') ⟶ (a ×ₘ c)) (b ×ₘ 𝟙 W')
  have h' : ((tensorFun B).mapComp (a ×ₘ c') (b ×ₘ 𝟙 W')).hom ≫
        (tensorFun B).map₂ (𝟙 a ×ₘ κ.inv : (a ×ₘ c') ⟶ (a ×ₘ c)) ▷ (tensorFun B).map (b ×ₘ 𝟙 W') =
      (tensorFun B).map₂ ((𝟙 a ×ₘ κ.inv : (a ×ₘ c') ⟶ (a ×ₘ c)) ▷ (b ×ₘ 𝟙 W')) ≫
        ((tensorFun B).mapComp (a ×ₘ c) (b ×ₘ 𝟙 W')).hom := by
    rw [h]; simp
  ext
  simp only [Word.eraseTensR, xcLS1_tw_ins, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [h', ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · simp
  · simp [← rightUnitor_inv_naturality_assoc]

section Shapes
variable {P C D : B}

omit [SymmetricMonoidalBicategory B] in
/-- The shape of 𝔼's first square around its two natural pieces: conjugation passes through the unitor and the associators. -/
theorem xcLS1_tw_E₁shape_conj {p p' : P ⟶ P} (L : P ⟶ C) (a : P ⟶ D) (Lt : D ⟶ C) (eTL : L ≅ a ≫ Lt) {q q' : D ⟶ D}
    (N' : p' ≫ a ≅ a ≫ q') (X : p ≅ p') (Y : q ≅ q') {r r' : D ⟶ C} (t' : r' ≅ q' ≫ Lt) (Z : r ≅ r') :
    (ρ_ (p ≫ L) ≪≫ whiskerLeftIso p eTL ≪≫ (α_ p a Lt).symm ≪≫
        whiskerRightIso (whiskerRightIso X a ≪≫ N' ≪≫ whiskerLeftIso a Y.symm) Lt ≪≫ α_ a q Lt ≪≫
        whiskerLeftIso a (Z ≪≫ t' ≪≫ (whiskerRightIso Y Lt).symm).symm) =
      whiskerRightIso (whiskerRightIso X L) (𝟙 C) ≪≫
        (ρ_ (p' ≫ L) ≪≫ whiskerLeftIso p' eTL ≪≫ (α_ p' a Lt).symm ≪≫ whiskerRightIso N' Lt ≪≫ α_ a q' Lt ≪≫
          whiskerLeftIso a t'.symm) ≪≫ whiskerLeftIso a Z.symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The shape of 𝔼's sixth square: the right unitor, the tensorator `t`, the left 2-unitor, the square `N` of `a`. -/
def xcLS1_tw_E₆shape {r : P ⟶ C} {q : P ⟶ P} (Lt : P ⟶ C) (t : r ≅ q ≫ Lt) (a : P ⟶ D) (g : D ⟶ C) (lTU : Lt ≅ a ≫ g)
    {k : D ⟶ D} (N : q ≫ a ≅ a ≫ k) : r ≫ 𝟙 C ≅ a ≫ (k ≫ g) :=
  ρ_ r ≪≫ t ≪≫ whiskerLeftIso q lTU ≪≫ (α_ q a g).symm ≪≫ whiskerRightIso N g ≪≫ α_ a k g

omit [SymmetricMonoidalBicategory B] in
/-- The shape of 𝔼's sixth square around its two natural pieces. -/
theorem xcLS1_tw_E₆shape_conj {r r' : P ⟶ C} {q q' : P ⟶ P} (Lt : P ⟶ C) (t' : r' ≅ q' ≫ Lt) (Z : r ≅ r') (Y : q ≅ q')
    (a : P ⟶ D) (g : D ⟶ C) (lTU : Lt ≅ a ≫ g) {k k' : D ⟶ D} (N' : q' ≫ a ≅ a ≫ k') (X : k ≅ k') :
    xcLS1_tw_E₆shape Lt (Z ≪≫ t' ≪≫ (whiskerRightIso Y Lt).symm) a g lTU
        (whiskerRightIso Y a ≪≫ N' ≪≫ whiskerLeftIso a X.symm) =
      whiskerRightIso Z (𝟙 C) ≪≫ xcLS1_tw_E₆shape Lt t' a g lTU N' ≪≫ whiskerLeftIso a (whiskerRightIso X g).symm := by
  ext
  simp only [xcLS1_tw_E₆shape, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← Category.assoc (Y.inv ▷ a ▷ g), ← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    id_whiskerRight, Category.id_comp, associator_naturality_middle]

omit [SymmetricMonoidalBicategory B] in
/-- The shape of 𝔼's seventh square around its natural piece. -/
theorem xcLS1_tw_E₇shape_conj {Q S V : B} (p p₀ : P ⟶ P) (L : P ⟶ Q) (g : Q ⟶ S) (h : P ⟶ V) (L' : V ⟶ S)
    (lN : h ≫ L' ≅ L ≫ g) (p' p₀' : V ⟶ V) (N' : p₀ ≫ h ≅ h ≫ p₀') (X : p ≅ p₀) (Y : p' ≅ p₀') :
    α_ p L g ≪≫ whiskerLeftIso p lN.symm ≪≫ (α_ p h L').symm ≪≫
        whiskerRightIso (whiskerRightIso X h ≪≫ N' ≪≫ whiskerLeftIso h Y.symm) L' ≪≫ α_ h p' L' =
      whiskerRightIso (whiskerRightIso X L) g ≪≫
        (α_ p₀ L g ≪≫ whiskerLeftIso p₀ lN.symm ≪≫ (α_ p₀ h L').symm ≪≫ whiskerRightIso N' L' ≪≫ α_ h p₀' L') ≪≫
        whiskerLeftIso h (whiskerRightIso Y L').symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    associator_naturality_middle]

end Shapes

end
end TwoDualizableData
end Cattrace
