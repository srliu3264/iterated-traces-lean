import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Lift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnnestTower
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TlCompPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLayer
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxOverTNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageAcrossTools

/-! # `XiCoreL_S1Transport.ShapeW2`: the W shape, piece A — the first end under the two idle strands

HELPER MODULE (G1 worker, 2026-10-27; prefix `xcLS1_tw_`; imports the library `ShapeW1`). The two-strand lift
`whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) −)` of the one-strand calculus (`tlComp₂₂`, `tlWhisk`): its values on a
composite, a symmetric, a whiskering, an associator, a right unitor, a `squarePaste`, a `compNat`, through the two-strand tensorator
`xcLS1_tw_tlc₂` (the shape of the statement's `xcLS1_tWM₀`); then the first end of `sinkAcrossB1g`: the core of `sinkRegroup` under the
two strands is `xcLS1_tSinkD2⁻¹`, the inserted unit letter, the pasting `squarePaste T₁ E₁` of the statement's first squares and the
merge of the sink letters (`xcLS1_tw_wnl₂_core`); `tlComp₁₂ Z₁ (tlComp₁₂ Z₂ sinkRegroup)` decomposed (`xcLS1_tw_φ_eq`); the junction of
the merge `tensorRightComp₃` with the middle's `Obj.homComp`s (`xcLS1_tw_junction`); the source-splitting law of `compNat`
(`xcLS1_tw_compNat_srcSplit`). No `sorry`; footprint: standard axioms. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

def xcLS1_tw_tlc₂ (Z₁ Z₂ : B) {X Y V : B} (a : X ⟶ Y) (b : Y ⟶ V) :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ a)) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ b)) ≅ 𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (a ≫ b)) :=
  tensorLeftComp Z₁ (𝟙 Z₂ ⊗ₘ a) (𝟙 Z₂ ⊗ₘ b) ≪≫ tlIso Z₁ (tensorLeftComp Z₂ a b)

section Lift
variable (Z₁ Z₂ : B)

theorem xcLS1_tw_tlComp₂₂₂ {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} (h : a ≫ b ≅ a' ≫ b') :
    tlComp₂₂ Z₁ (tlComp₂₂ Z₂ h) = xcLS1_tw_tlc₂ Z₁ Z₂ a b ≪≫ tlIso Z₁ (tlIso Z₂ h) ≪≫ (xcLS1_tw_tlc₂ Z₁ Z₂ a' b').symm := by
  simp only [tlComp₂₂, xcLS1_tw_tlc₂, tlIso_eq_tlWhisk, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm, Iso.trans_assoc]

theorem xcLS1_tw_tlComp₁₂₂ {Y Z Z' V : B} {a₁ : Y ⟶ Z} {a₂ : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} (h : a₁ ≫ a₂ ≅ a' ≫ b') :
    tlComp₁₂ Z₁ (tlComp₁₂ Z₂ h) = (xcLS1_tw_tlc₂ Z₁ Z₂ a₁ a₂).symm ≪≫ whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) h) := by
  rw [← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_eq_whiskerNatLeft, xcLS1_tw_tlComp₂₂₂]
  simp only [tlComp₁₂, xcLS1_tw_tlc₂, tlIso_eq_tlWhisk, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm, Iso.trans_assoc,
    Iso.symm_self_id_assoc]

/-- `tlComp₁₂ Z₁ (tlComp₁₂ Z₂ −)` of a one-to-two rewriting: `U ⊗ (U ⊗ −)` then the two-strand tensorator. -/
theorem xcLS1_tw_tlComp₁₂₂' {Y Z' V : B} {a : Y ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} (h : a ≅ a' ≫ b') :
    tlComp₁₂ Z₁ (tlComp₁₂ Z₂ h) = tlIso Z₁ (tlIso Z₂ h) ≪≫ (xcLS1_tw_tlc₂ Z₁ Z₂ a' b').symm := by
  simp only [tlComp₁₂, xcLS1_tw_tlc₂, tlIso_eq_tlWhisk, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm, Iso.trans_assoc]

theorem xcLS1_tw_tlIso₂_whiskerLeftIso {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z} (e : y ≅ y') :
    tlIso Z₁ (tlIso Z₂ (whiskerLeftIso x e)) =
      (xcLS1_tw_tlc₂ Z₁ Z₂ x y).symm ≪≫ whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ x)) (tlIso Z₁ (tlIso Z₂ e)) ≪≫
        xcLS1_tw_tlc₂ Z₁ Z₂ x y' := by
  simp only [xcLS1_tw_tlc₂, tlIso_eq_tlWhisk, tlWhisk_whiskerLeftIso, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc]

theorem xcLS1_tw_wnl₂_trans {Y Z Z' Z'' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} {a'' : Y ⟶ Z''}
    {b'' : Z'' ⟶ V} (h₁ : a ≫ b ≅ a' ≫ b') (h₂ : a' ≫ b' ≅ a'' ≫ b'') :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (h₁ ≪≫ h₂)) =
      whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) h₁) ≪≫ whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) h₂) := by
  simp only [← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_trans]

theorem xcLS1_tw_wnl₂_whiskerLeftIso {Y Z V : B} (a : Y ⟶ Z) {b b' : Z ⟶ V} (φ : b ≅ b') :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (whiskerLeftIso a φ)) =
      whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ a)) (tlIso Z₁ (tlIso Z₂ φ)) := by
  simp only [← tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_whiskerLeftIso, tlIso_eq_tlWhisk]

theorem xcLS1_tw_wnl₂_conj_upper {X X' Y Y' : B} {x : X ⟶ X'} {s₀ s' : X' ⟶ Y'} (e : s₀ ≅ s') {s : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (whiskerLeftIso x e ≪≫ n)) =
      whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ x)) (tlIso Z₁ (tlIso Z₂ e)) ≪≫ whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) n) := by
  rw [whiskerNatLeft_conj_upper, whiskerNatLeft_conj_upper]

theorem xcLS1_tw_wnl₁_assoc (Z : B) {X Y V U : B} (a : X ⟶ Y) (b : Y ⟶ V) (c : V ⟶ U) :
    whiskerNatLeft (𝟙 Z) (α_ a b c) =
      whiskerRightIso (tensorLeftComp Z a b).symm (𝟙 Z ⊗ₘ c) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 Z ⊗ₘ a) (tensorLeftComp Z b c) := by
  rw [← tlComp₂₂_eq_whiskerNatLeft]
  simp only [tlComp₂₂, tlWhisk_associator, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

theorem xcLS1_tw_wnl₂_assoc {X Y V U : B} (a : X ⟶ Y) (b : Y ⟶ V) (c : V ⟶ U) :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (α_ a b c)) =
      whiskerRightIso (xcLS1_tw_tlc₂ Z₁ Z₂ a b).symm (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ c)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ a)) (xcLS1_tw_tlc₂ Z₁ Z₂ b c) := by
  rw [xcLS1_tw_wnl₁_assoc, whiskerNatLeft_whiskerRightIso, whiskerNatLeft_whiskerLeftIso, xcLS1_tw_wnl₁_assoc]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv, tlIso, xcLS1_tw_tlc₂, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- The two-strand lift of a `compNat`: the tensorators of the two letter composites on the two letter edges. -/
theorem xcLS1_tw_wnl₂_compNat {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (compNat n₁ n₂)) =
      whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ x)) (xcLS1_tw_tlc₂ Z₁ Z₂ s₁ s₂).symm ≪≫
        compNat (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) n₁)) (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) n₂)) ≪≫
        whiskerRightIso (xcLS1_tw_tlc₂ Z₁ Z₂ t₁ t₂) (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ y)) := by
  rw [← tlComp₂₂_eq_whiskerNatLeft (W := Z₂), tlComp₂₂_compNat, whiskerNatLeft_conj_upper, whiskerNatLeft_trans_whiskerRightIso,
    ← tlComp₂₂_eq_whiskerNatLeft (W := Z₁), tlComp₂₂_compNat, tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft,
    tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc, tlIso, xcLS1_tw_tlc₂]

omit [SymmetricMonoidalBicategory B] in
/-- A source-splitting iso in front of the first square of a `compNat` passes to the front of the pasting. -/
theorem xcLS1_tw_compNat_srcSplit {P Q Q' R S T U : B} {x : P ⟶ Q} {S₀ : P ⟶ Q'} {x' : Q' ⟶ Q} (φ : x ≅ S₀ ≫ x')
    {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : Q' ⟶ T} {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S}
    (n : x' ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat (whiskerRightIso φ s₁ ≪≫ α_ S₀ x' s₁ ≪≫ whiskerLeftIso S₀ n ≪≫ (α_ S₀ t₁ y₁).symm) m =
      whiskerRightIso φ (s₁ ≫ s₂) ≪≫ α_ S₀ x' (s₁ ≫ s₂) ≪≫ whiskerLeftIso S₀ (compNat n m) ≪≫
        (α_ S₀ (t₁ ≫ t₂) y).symm ≪≫ whiskerRightIso (α_ S₀ t₁ t₂).symm y := by
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  bicategory

end Lift

def xcLS1_tw_u₂ (Z₁ Z₂ V : B) : 𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ 𝟙 V) ≅ 𝟙 (Z₁ ⊗ (Z₂ ⊗ V)) :=
  tlIso Z₁ (tensorIdIso Z₂ V) ≪≫ tensorIdIso Z₁ (Z₂ ⊗ V)

section Lift2
variable (Z₁ Z₂ : B)

theorem xcLS1_tw_wnl₁_runit (Z : B) {X Y V : B} (a : X ⟶ Y) (b : Y ⟶ V) :
    whiskerNatLeft (𝟙 Z) (ρ_ (a ≫ b)).symm =
      tensorLeftComp Z a b ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso (𝟙 Z ⊗ₘ (a ≫ b)) (tensorIdIso Z V).symm := by
  rw [← tlComp₂₂_eq_whiskerNatLeft]
  simp only [tlComp₂₂, tlWhisk_symm, tlWhisk_rightUnitor, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
    Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl, whiskerLeftIso_symm_eq]

theorem xcLS1_tw_wnl₂_runit {X Y V : B} (a : X ⟶ Y) (b : Y ⟶ V) :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (ρ_ (a ≫ b)).symm) =
      xcLS1_tw_tlc₂ Z₁ Z₂ a b ≪≫ (ρ_ _).symm ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (a ≫ b))) (xcLS1_tw_u₂ Z₁ Z₂ V).symm := by
  rw [xcLS1_tw_wnl₁_runit, ← Iso.trans_assoc, whiskerNatLeft_whiskerLeftIso, ← tlComp₂₂_eq_whiskerNatLeft]
  simp only [tlComp₂₂, tlWhisk_trans, tlWhisk_symm, tlWhisk_rightUnitor, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
    Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, tlIso, xcLS1_tw_tlc₂,
    xcLS1_tw_u₂, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeft_comp, Category.assoc]

theorem xcLS1_tw_wnl₂_squarePaste {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (squarePaste σ τ)) =
      whiskerRightIso (xcLS1_tw_tlc₂ Z₁ Z₂ a b).symm (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ w'')) ≪≫
        squarePaste (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) σ)) (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) τ)) ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ w)) (xcLS1_tw_tlc₂ Z₁ Z₂ a' b') := by
  rw [← tlComp₂₂_eq_whiskerNatLeft (W := Z₂), tlComp₂₂_squarePaste, whiskerNatLeft_whiskerRightIso,
    whiskerNatLeft_whiskerLeftIso, ← tlComp₂₂_eq_whiskerNatLeft (W := Z₁), tlComp₂₂_squarePaste,
    tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc, tlIso, xcLS1_tw_tlc₂]

omit [SymmetricMonoidalBicategory B] in
theorem xcLS1_tw_runit_pass {X Y : B} {f g : X ⟶ Y} (φ : f ≅ g) {h : Y ⟶ Y} (u : 𝟙 Y ≅ h) :
    φ ≪≫ (ρ_ g).symm ≪≫ whiskerLeftIso g u ≪≫ whiskerRightIso φ.symm h = (ρ_ f).symm ≪≫ whiskerLeftIso f u := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
theorem xcLS1_tw_runit_pass_assoc {X Y : B} {f g : X ⟶ Y} (φ : f ≅ g) {h : Y ⟶ Y} (u : 𝟙 Y ≅ h) {k : X ⟶ Y} (R : f ≫ h ≅ k) :
    φ ≪≫ (ρ_ g).symm ≪≫ whiskerLeftIso g u ≪≫ whiskerRightIso φ.symm h ≪≫ R = (ρ_ f).symm ≪≫ whiskerLeftIso f u ≪≫ R := by
  have e := congrArg (fun X => X ≪≫ R) (xcLS1_tw_runit_pass φ u)
  simpa only [Iso.trans_assoc] using e

end Lift2

section Core
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B)

theorem xcLS1_tw_ιCons_refl (P T : B) : xcLS1_tιCons P (Iso.refl (𝟙 T)) = (tensorFun B).mapId (P, T) := by
  simp only [xcLS1_tιCons, xcLS1_tιTens]
  rw [map₂Iso_prod_refl, Iso.refl_trans]

theorem xcLS1_tw_sf0_eq : xcLS1_tw_sf0 W T F = xcLS1_tSinkBr F (𝟙 W ⊗ₘ 𝟙 T) (xcLS1_tιCons W (Iso.refl (𝟙 T))) := by
  rw [xcLS1_tw_ιCons_refl]; rfl

theorem xcLS1_tw_wnl₂_sf0 :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (xcLS1_tw_sf0 W T F).symm) =
      xcLS1_tw_tlc₂ Z₁ Z₂ (F ⊗ₘ 𝟙 (W ⊗ T)) (lunit (W ⊗ T)) ≪≫
        (xcLS1_tSinkD2 Z₁ Z₂ F (𝟙 W ⊗ₘ 𝟙 T) (xcLS1_tιCons W (Iso.refl (𝟙 T)))).symm := by
  rw [xcLS1_tw_sf0_eq, ← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_eq_whiskerNatLeft, xcLS1_tw_tlComp₂₂₂]
  simp only [xcLS1_tSinkD2, xcLS1_tSinkD1, xcLS1_tw_tlc₂, tlIso_eq_tlWhisk, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm,
    Iso.trans_assoc]

/-- **The core under the two strands** (the first end of the W shape, sink side): `whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂)
(xcLS1_tw_core W T F))` is the statement's `σ_src⁻¹` (`xcLS1_tSinkD2` at `e := 𝟙 T`), the unit letter `U_{Z₁} ⊗ (U_{Z₂} ⊗ U_{W T})`
inserted (`ρ⁻¹`, `xcLS1_tw_u₂`), the pasting `S₁ = squarePaste T₁ E₁` of the statement's first squares, and on the far strand the
merge of the two sink letters with the `ℓ ≅ L_W` conversion. -/
theorem xcLS1_tw_wnl₂_core :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (xcLS1_tw_core W T F)) =
      xcLS1_tw_tlc₂ Z₁ Z₂ (F ⊗ₘ 𝟙 (W ⊗ T)) (lunit (W ⊗ T)) ≪≫
        (xcLS1_tSinkD2 Z₁ Z₂ F (𝟙 W ⊗ₘ 𝟙 T) (xcLS1_tιCons W (Iso.refl (𝟙 T)))).symm ≪≫
        (ρ_ _).symm ≪≫ whiskerLeftIso _ (xcLS1_tw_u₂ Z₁ Z₂ (W ⊗ T)).symm ≪≫
        squarePaste (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (assocInvNat F (𝟙 W) (𝟙 T))))
          (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (xcLS1_tw_E₁core W T))) ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T))
          (xcLS1_tw_tlc₂ Z₁ Z₂ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (xcLS1_tw_ℓ W ⊗ₘ 𝟙 T)) ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T))
          (tlIso Z₁ (tlIso Z₂ (whiskerLeftIso ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (trIso (xcLS1_tw_ℓIso W) T)))) := by
  rw [← xcLS1_tw_core_eq, xcLS1_tw_wnl₂_trans, xcLS1_tw_wnl₂_trans, xcLS1_tw_wnl₂_trans, xcLS1_tw_wnl₂_sf0,
    xcLS1_tw_wnl₂_runit, xcLS1_tw_wnl₂_squarePaste, xcLS1_tw_wnl₂_whiskerLeftIso]
  simp only [Iso.trans_assoc]
  rw [xcLS1_tw_runit_pass_assoc]


/-- `xcLS1_tw_sinkRegroup_eq` with the tail read as a `compNat` of the pentagon with the re-bracketing, then the merge. -/
theorem xcLS1_tw_sinkRegroup_eq' :
    sinkRegroup F W T =
      whiskerLeftIso (assocInv y₁ y₂ (W ⊗ T)) (xcLS1_tw_core W T F) ≪≫
        (compNat (pentRev y₁ y₂ W T).symm
            (α_ (assocInv y₁ (y₂ ⊗ W) T) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T) (((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) ≫ (lunit W ⊗ₘ 𝟙 T))) ≪≫
          whiskerLeftIso ((𝟙 y₁ ⊗ₘ assocInv y₂ W T) ≫ assocInv y₁ (y₂ ⊗ W) T)
            (tensorRightComp₃ (assocInv y₁ y₂ W) (F ⊗ₘ 𝟙 W) (lunit W) T)) := by
  rw [xcLS1_tw_sinkRegroup_eq]; simp only [compNat, Iso.trans_assoc]

/-- `Obj.homComp` on the W template's source stacking `Z₁ ⊗ (Z₂ ⊗ (u ⊗ T))`: the right tensorator under the two strands. -/
theorem xcLS1_tw_homComp_ms {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    Obj.homComp f g (xcLS1_tw_ms Z₁ Z₂ T) =
      tlIso Z₁ (tlIso Z₂ (tensorRightComp f g T).symm) ≪≫ (xcLS1_tw_tlc₂ Z₁ Z₂ (f ⊗ₘ 𝟙 T) (g ⊗ₘ 𝟙 T)).symm := by
  rw [← homComp_strand, ← homComp_strand, homComp_hole_rest]
  exact xcLS1_tw_tlComp₁₂₂' Z₁ Z₂ (tensorRightComp f g T).symm

/-- **The junction at the first end**: the merge `tensorRightComp₃` of the three sink letters under the two strands, followed by
the splittings of the middle (the two `Obj.homComp`s in their two-strand form, `xcLS1_tw_homComp_ms`), is the two-strand
tensorators only. -/
theorem xcLS1_tw_junction :
    tlIso Z₁ (tlIso Z₂ (tensorRightComp₃ (assocInv y₁ y₂ W) (F ⊗ₘ 𝟙 W) (lunit W) T)) ≪≫
      (tlIso Z₁ (tlIso Z₂ (tensorRightComp (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W) T).symm) ≪≫
        (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T) (((F ⊗ₘ 𝟙 W) ≫ lunit W) ⊗ₘ 𝟙 T)).symm) ≪≫
      whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)))
        (tlIso Z₁ (tlIso Z₂ (tensorRightComp (F ⊗ₘ 𝟙 W) (lunit W) T).symm) ≪≫
          (xcLS1_tw_tlc₂ Z₁ Z₂ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (lunit W ⊗ₘ 𝟙 T)).symm) =
    (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T) (((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) ≫ (lunit W ⊗ₘ 𝟙 T))).symm ≪≫
      whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)))
        (xcLS1_tw_tlc₂ Z₁ Z₂ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (lunit W ⊗ₘ 𝟙 T)).symm := by
  simp only [tensorRightComp₃, xcLS1_tw_tlc₂, tlIso_eq_tlWhisk, tlWhisk_trans, tlWhisk_whiskerLeftIso, Iso.trans_assoc,
    tlWhisk_symm, Iso.trans_symm, Iso.self_symm_id_assoc, Iso.symm_self_id_assoc, whiskerLeftIso_trans',
    whiskerLeftIso_self_symm_assoc]

/-- **`tlComp₁₂ Z₁ (tlComp₁₂ Z₂ sinkRegroup)` decomposed**: the merge `M₀⁻¹`, the core under the two strands (`xcLS1_tw_wnl₂_core`
after `xcLS1_tw_tlIso₂_eq`), the pentagon square under the two strands pasted with the re-bracketing, and the merge of the sink
letters (`tensorRightComp₃` under the two strands, `xcLS1_tw_junction` against the middle's `Obj.homComp`s). -/
theorem xcLS1_tw_φ_eq :
    tlComp₁₂ Z₁ (tlComp₁₂ Z₂ (sinkRegroup F W T)) =
      (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ y₂ (W ⊗ T)) ((F ⊗ₘ 𝟙 (W ⊗ T)) ≫ lunit (W ⊗ T))).symm ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T))) (tlIso Z₁ (tlIso Z₂ (xcLS1_tw_core W T F))) ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T)))
          (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv (y₁ ⊗ y₂) W T) (((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) ≫ (lunit W ⊗ₘ 𝟙 T))).symm ≪≫
        compNat (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (pentRev y₁ y₂ W T).symm))
          (whiskerRightIso (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ (y₂ ⊗ W) T) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)).symm _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _
              (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T) (((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) ≫ (lunit W ⊗ₘ 𝟙 T)))) ≪≫
        whiskerRightIso (xcLS1_tw_tlc₂ Z₁ Z₂ (𝟙 y₁ ⊗ₘ assocInv y₂ W T) (assocInv y₁ (y₂ ⊗ W) T)) _ ≪≫
        whiskerLeftIso _ (tlIso Z₁ (tlIso Z₂ (tensorRightComp₃ (assocInv y₁ y₂ W) (F ⊗ₘ 𝟙 W) (lunit W) T))) := by
  rw [xcLS1_tw_tlComp₁₂₂, xcLS1_tw_sinkRegroup_eq', xcLS1_tw_wnl₂_conj_upper, xcLS1_tw_wnl₂_trans, xcLS1_tw_wnl₂_compNat,
    xcLS1_tw_wnl₂_assoc, xcLS1_tw_wnl₂_whiskerLeftIso]
  simp only [Iso.trans_assoc]

end Core

end
end TwoDualizableData
end Cattrace
