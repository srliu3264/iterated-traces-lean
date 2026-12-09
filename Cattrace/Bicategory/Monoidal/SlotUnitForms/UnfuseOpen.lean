import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpenLift

/-! # Step 28 (G4's side-B stage `g1eBStg28`), M6: the unfuse/open of the slot sink, G4's form against the letter form

FROZEN statement file (G3 worker a3502c, 2026-10-26). The taker replaces only the two `sorry`s; helpers go in a section
above, names prefixed `m6_`. Nothing here may be renamed or restated.

The slot sink `Z₀ ⊙ (P ⊗ U_w) ⊙ F` is opened in two ways. G4: `slotBoxSinkFuse⁻¹` (into the slot `Z₀`, the box
`P ⊗ U_{w⊗R}` and the sink `F`), then the slot opened by `slotIso ω` and unnested by `u₁`; the carry `c₁` of the opened
letter past `G` then acts with the box already unnested. The letter form (the assembly's `enclosedSlideOverT_letter`,
applied to the letter `K₁` and then to the box): `ω` inside the fused sink (`lhs_open`), unfuse `slotSinkFuse⁻¹` of `K₁`
from `(P ⊗ U_w) ⊙ F`, unnest `u₁`, the carry `c₁` past `G` with the box still fused, then unfuse `slotSinkFuse⁻¹` of the
box from `F` and `slotBoxLower`. `unfuseOpen_R` is the identity at the rest `R` (bare); `unfuseOpen_T` the identity at the
rest `T` under `U_W ⊗ −`, in G4's T-side cells `tlComp₃₁ W (slotBoxSinkFuse …)`, `tlWhisk W (slotIso ω T ≪≫ u₁)` (G4's
`tlComp₁₂ W` of the opened letter is this followed by the tensorator of the two events, kept out of this statement) and
`(tlComp₂₂ W c₁)⁻¹` against the letter form `(tlComp₁₂ W (slotSinkFuse …).symm)⁻¹`, `(tlWhisk W u₁)⁻¹`,
`(tlWhisk W (slotBoxLower P T))⁻¹`, `(tlComp₂₂ W c₁)⁻¹` and `U_W ⊗ (ω inside the fused sink)⁻¹`, with the letter's carry
back (`c₁⁻¹`) before the box is refused on the letter side and after on G4's side.
Ingredients: `slotBoxSinkFuse_eq_split`, `slotBoxSinkFuse_natural` (at `ω`), one `whisker_exchange` (the carry `c₁`
against the unfuse of the box), and for `_T` the pseudofunctor coherence of `U_W ⊗ −` (`tlComp₃₁ = tensorLeftComp₃ ≪≫
tlWhisk`, `tlComp₁₂`, `tlWhisk_trans`, `tlWhisk_symm`, `tlWhisk_whiskerLeftIso`, `tlComp₂₂_eq_whiskerNatLeft`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

noncomputable section

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Unfuse and open at the rest `R`**: the letter form (`ω` inside the fused sink, unfuse of `K₁`, unnest `u₁`, carry `c₁`
with the box fused, unfuse of the box and `slotBoxLower`) equals G4's form (`slotBoxSinkFuse⁻¹`, `slotIso ω ≪≫ u₁` on the
slot, the carry `c₁` with the box unnested). -/
theorem unfuseOpen_R {x w X₀ R : B} (G : X₀ ⟶ x ⊗ (w ⊗ R)) {Z₀ K₁ : x ⊗ w ⟶ x ⊗ w} (ω : Z₀ ≅ K₁) (P : x ⟶ x)
    (F : x ⊗ w ⟶ unitObj B) {Kn₁ : x ⊗ (w ⊗ R) ⟶ x ⊗ (w ⊗ R)}
    (u₁ : assocInv x w R ≫ (K₁ ⊗ₘ 𝟙 R) ≫ assoc x w R ≅ Kn₁) {Kn₁' : X₀ ⟶ X₀} (c₁ : G ≫ Kn₁ ≅ Kn₁' ≫ G) :
    whiskerLeftIso G (whiskerLeftIso (assocInv x w R)
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (whiskerRightIso ω ((P ⊗ₘ 𝟙 w) ≫ F)) (Iso.refl (𝟙 R))))
          (lunit R))) ≪≫
      whiskerLeftIso G ((slotSinkFuse K₁ ((P ⊗ₘ 𝟙 w) ≫ F) R).symm ≪≫
        whiskerRightIso u₁ (assocInv x w R ≫ (((P ⊗ₘ 𝟙 w) ≫ F) ⊗ₘ 𝟙 R) ≫ lunit R)) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso c₁ (assocInv x w R ≫ (((P ⊗ₘ 𝟙 w) ≫ F) ⊗ₘ 𝟙 R) ≫ lunit R) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso Kn₁' (whiskerLeftIso G ((slotSinkFuse (P ⊗ₘ 𝟙 w) F R).symm ≪≫
        whiskerRightIso (slotBoxLower P R) (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R))) =
    whiskerLeftIso G ((slotBoxSinkFuse Z₀ P F R).symm ≪≫
        whiskerRightIso (slotIso ω R ≪≫ u₁) ((P ⊗ₘ 𝟙 (w ⊗ R)) ≫ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R))) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso c₁ ((P ⊗ₘ 𝟙 (w ⊗ R)) ≫ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ≪≫
      α_ _ _ _ := by
  have hn := congrArg Iso.hom (slotBoxSinkFuse_natural ω P F R)
  rw [slotBoxSinkFuse_eq_split K₁ P F R] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    whiskerLeft_comp] at hn
  have hω := (Iso.eq_inv_comp (slotBoxSinkFuse Z₀ P F R)).mpr hn.symm
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  rw [hω]
  simp only [Category.assoc, whiskerLeft_comp, whiskerLeft_hom_inv_assoc]
  calc
    _ = 𝟙 _ ⊗≫ G ◁ (slotBoxSinkFuse Z₀ P F R).inv ⊗≫
        G ◁ (slotIso ω R).hom ▷ ((P ⊗ₘ 𝟙 (w ⊗ R)) ≫ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫
        ((G ≫ (assocInv x w R ≫ (K₁ ⊗ₘ 𝟙 R) ≫ assoc x w R)) ◁
            ((slotBoxLower P R).inv ▷ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ (slotSinkFuse (P ⊗ₘ 𝟙 w) F R).hom) ≫
          (G ◁ u₁.hom ≫ c₁.hom) ▷ (assocInv x w R ≫ (((P ⊗ₘ 𝟙 w) ≫ F) ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫
        (Kn₁' ≫ G) ◁ ((slotSinkFuse (P ⊗ₘ 𝟙 w) F R).inv ≫
          (slotBoxLower P R).hom ▷ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ G ◁ (slotBoxSinkFuse Z₀ P F R).inv ⊗≫
        G ◁ (slotIso ω R).hom ▷ ((P ⊗ₘ 𝟙 (w ⊗ R)) ≫ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫
        ((G ◁ u₁.hom ≫ c₁.hom) ▷ ((P ⊗ₘ 𝟙 (w ⊗ R)) ≫ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ≫
          (Kn₁' ≫ G) ◁
            ((slotBoxLower P R).inv ▷ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ (slotSinkFuse (P ⊗ₘ 𝟙 w) F R).hom)) ⊗≫
        (Kn₁' ≫ G) ◁ ((slotSinkFuse (P ⊗ₘ 𝟙 w) F R).inv ≫
          (slotBoxLower P R).hom ▷ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ G ◁ (slotBoxSinkFuse Z₀ P F R).inv ⊗≫
        G ◁ (slotIso ω R).hom ▷ ((P ⊗ₘ 𝟙 (w ⊗ R)) ≫ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫
        (G ◁ u₁.hom ≫ c₁.hom) ▷ ((P ⊗ₘ 𝟙 (w ⊗ R)) ≫ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫
        (Kn₁' ≫ G) ◁
          (((slotBoxLower P R).inv ▷ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ (slotSinkFuse (P ⊗ₘ 𝟙 w) F R).hom) ≫
            (slotSinkFuse (P ⊗ₘ 𝟙 w) F R).inv ≫ (slotBoxLower P R).hom ▷ (assocInv x w R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) ⊗≫
        𝟙 _ := by
      bicategory
    _ = _ := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, whiskerLeft_id]
      bicategory

/-- **Refuse at the rest `T` under `U_W ⊗ −`**: the letter form (refuse of the box: `slotBoxLower⁻¹`, `slotSinkFuse`;
the carry `c₁⁻¹` back past `G`; refuse of the letter: `u₁⁻¹`, `slotSinkFuse`; `ω⁻¹` inside the fused sink) equals G4's
form (the carry `c₁⁻¹` back with the box unnested; `(slotIso ω ≪≫ u₁)⁻¹` on the slot; `slotBoxSinkFuse` of the whole),
all under `U_W ⊗ −` in the cells `tlComp₂₂ W`, `tlComp₁₂ W`, `tlWhisk W`, `tlComp₃₁ W`. -/
theorem unfuseOpen_T (W : B) {x w X₀ T : B} (G : X₀ ⟶ x ⊗ (w ⊗ T)) {Z₀ K₁ : x ⊗ w ⟶ x ⊗ w} (ω : Z₀ ≅ K₁) (P : x ⟶ x)
    (F : x ⊗ w ⟶ unitObj B) {Kn₁ : x ⊗ (w ⊗ T) ⟶ x ⊗ (w ⊗ T)}
    (u₁ : assocInv x w T ≫ (K₁ ⊗ₘ 𝟙 T) ≫ assoc x w T ≅ Kn₁) {Kn₁' : X₀ ⟶ X₀} (c₁ : G ≫ Kn₁ ≅ Kn₁' ≫ G) :
    whiskerLeftIso (𝟙 W ⊗ₘ Kn₁') (whiskerLeftIso (𝟙 W ⊗ₘ G)
        (whiskerRightIso (tlWhisk W (slotBoxLower P T)).symm (𝟙 W ⊗ₘ (assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≪≫
          (tlComp₁₂ W (slotSinkFuse (P ⊗ₘ 𝟙 w) F T).symm).symm)) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (tlComp₂₂ W c₁).symm (𝟙 W ⊗ₘ (assocInv x w T ≫ (((P ⊗ₘ 𝟙 w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)) ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 W ⊗ₘ G)
        (whiskerRightIso (tlWhisk W u₁).symm (𝟙 W ⊗ₘ (assocInv x w T ≫ (((P ⊗ₘ 𝟙 w) ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)) ≪≫
          (tlComp₁₂ W (slotSinkFuse K₁ ((P ⊗ₘ 𝟙 w) ≫ F) T).symm).symm) ≪≫
      whiskerLeftIso (𝟙 W ⊗ₘ G) (tlWhisk W (whiskerLeftIso (assocInv x w T)
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (whiskerRightIso ω ((P ⊗ₘ 𝟙 w) ≫ F)) (Iso.refl (𝟙 T))))
          (lunit T)))).symm =
    (α_ _ _ _).symm ≪≫
      whiskerRightIso (tlComp₂₂ W c₁).symm
        ((𝟙 W ⊗ₘ (P ⊗ₘ 𝟙 (w ⊗ T))) ≫ (𝟙 W ⊗ₘ (assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 W ⊗ₘ G)
        (whiskerRightIso (tlWhisk W (slotIso ω T ≪≫ u₁)).symm
            ((𝟙 W ⊗ₘ (P ⊗ₘ 𝟙 (w ⊗ T))) ≫ (𝟙 W ⊗ₘ (assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))) ≪≫
          tlComp₃₁ W (slotBoxSinkFuse Z₀ P F T)) := by
  have H := unfuseOpen_R (R := T) G ω P F u₁ c₁
  have e : ∀ {Y Y' Y'' : B} (f : Y ⟶ Y') (g : Y' ⟶ Y''),
      ((tensorLeft W).mapComp f g).hom = (tensorLeftComp W f g).inv := fun f g => by
    rw [tensorLeft_mapComp_eq]; rfl
  have e₁ : ∀ {Y Y' Z : B} (a : Y ⟶ Y') {b b' : Y' ⟶ Z} (θ : b ⟶ b'),
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (a ◁ θ)) =
        (tensorLeftComp W a b).inv ≫ (𝟙 W ⊗ₘ a) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫
          (tensorLeftComp W a b').hom := by
    intro Y Y' Z a b b' θ
    have := (tensorLeft W).map₂_whisker_left a θ
    simp only [e, tensorLeft_mapComp_inv_eq, tensorLeft_map, tensorLeft_map₂] at this
    exact this
  have e₂ : ∀ {Y Y' Z : B} {a a' : Y ⟶ Y'} (θ : a ⟶ a') (b : Y' ⟶ Z),
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (θ ▷ b)) =
        (tensorLeftComp W a b).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ▷ (𝟙 W ⊗ₘ b) ≫
          (tensorLeftComp W a' b).hom := by
    intro Y Y' Z a a' θ b
    have := (tensorLeft W).map₂_whisker_right θ b
    simp only [e, tensorLeft_mapComp_inv_eq, tensorLeft_map, tensorLeft_map₂] at this
    exact this
  have e₃ : ∀ {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (k : A₂ ⟶ A₃),
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f g k).hom) =
        (tensorLeftComp W (f ≫ g) k).inv ≫ (tensorLeftComp W f g).inv ▷ (𝟙 W ⊗ₘ k) ≫
          (α_ (𝟙 W ⊗ₘ f) (𝟙 W ⊗ₘ g) (𝟙 W ⊗ₘ k)).hom ≫ (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g k).hom ≫
          (tensorLeftComp W f (g ≫ k)).hom := by
    intro A₀ A₁ A₂ A₃ f g k
    have := (tensorLeft W).map₂_associator f g k
    simp only [e, tensorLeft_mapComp_inv_eq, tensorLeft_map, tensorLeft_map₂] at this
    exact this
  have e₄ : ∀ {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (k : A₂ ⟶ A₃),
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f g k).inv) =
        (tensorLeftComp W f (g ≫ k)).inv ≫ (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g k).inv ≫
          (α_ (𝟙 W ⊗ₘ f) (𝟙 W ⊗ₘ g) (𝟙 W ⊗ₘ k)).inv ≫ (tensorLeftComp W f g).hom ▷ (𝟙 W ⊗ₘ k) ≫
          (tensorLeftComp W (f ≫ g) k).hom := by
    intro A₀ A₁ A₂ A₃ f g k
    have := Pseudofunctor.map₂_associator_inv (tensorLeft W) f g k
    simp only [e, tensorLeft_mapComp_inv_eq, tensorLeft_map, tensorLeft_map₂] at this
    exact this
  have e₅ : ∀ {Y Y' : B} {f g k : Y ⟶ Y'} (p : f ⟶ g) (q : g ⟶ k),
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (p ≫ q) : ((𝟙 W, f) : (W, Y) ⟶ (W, Y')) ⟶ ((𝟙 W, k) : (W, Y) ⟶ (W, Y'))) =
        (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ p : ((𝟙 W, f) : (W, Y) ⟶ (W, Y')) ⟶ ((𝟙 W, g) : (W, Y) ⟶ (W, Y'))) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ q : ((𝟙 W, g) : (W, Y) ⟶ (W, Y')) ⟶ ((𝟙 W, k) : (W, Y) ⟶ (W, Y'))) := by
    intro Y Y' f g k p q
    exact map₂_id_prod_comp W p q
  have h := congrArg (fun e : _ ≅ _ => (tlWhisk W e.symm).hom) H
  simp only [tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv] at h
  ext
  simp only [tlComp₁₂, tlComp₂₂, tlComp₃₁, tensorLeftComp₃, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  set Ω := assocInv x w T ◁ (tensorFun B).map₂ (ω.inv ▷ ((P ⊗ₘ 𝟙 w) ≫ F) ×ₘ 𝟙 (𝟙 T)) ▷ lunit T
  simp only [e₅, e₁, e₂, e₃, e₄, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_hom_inv_assoc] at h
  simp only [e₅, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [cancel_epi, cancel_epi] at h
  simp only [← Category.assoc] at h
  rw [cancel_mono] at h
  simp only [Category.assoc] at h
  rw [← cancel_epi ((𝟙 W ⊗ₘ Kn₁') ◁ (𝟙 W ⊗ₘ G) ◁
    (tensorLeftComp W (P ⊗ₘ 𝟙 (w ⊗ T)) (assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).inv), h]
  calc
    _ = 𝟙 _ ⊗≫
        ((tensorLeftComp W Kn₁' G).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ c₁.inv) ≫ (tensorLeftComp W G Kn₁).inv ≫
            (𝟙 W ⊗ₘ G) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ u₁.inv) ≫
              (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (slotIso ω T).inv))) ▷
          (𝟙 W ⊗ₘ ((P ⊗ₘ 𝟙 (w ⊗ T)) ≫ assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ⊗≫
        (𝟙 W ⊗ₘ G) ◁ (tensorLeftComp W (assocInv x w T ≫ (Z₀ ⊗ₘ 𝟙 T) ≫ assoc x w T)
            ((P ⊗ₘ 𝟙 (w ⊗ T)) ≫ assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ⊗≫
        (𝟙 W ⊗ₘ G) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (slotBoxSinkFuse Z₀ P F T).hom) := by
      bicategory
    _ = 𝟙 _ ⊗≫
        (((tensorLeftComp W Kn₁' G).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ c₁.inv) ≫ (tensorLeftComp W G Kn₁).inv ≫
            (𝟙 W ⊗ₘ G) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ u₁.inv) ≫
              (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (slotIso ω T).inv))) ▷
          (𝟙 W ⊗ₘ ((P ⊗ₘ 𝟙 (w ⊗ T)) ≫ assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≫
          ((𝟙 W ⊗ₘ G) ≫ (𝟙 W ⊗ₘ (assocInv x w T ≫ (Z₀ ⊗ₘ 𝟙 T) ≫ assoc x w T))) ◁
            ((tensorLeftComp W (P ⊗ₘ 𝟙 (w ⊗ T)) (assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).inv ≫
              (tensorLeftComp W (P ⊗ₘ 𝟙 (w ⊗ T)) (assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom)) ⊗≫
        (𝟙 W ⊗ₘ G) ◁ (tensorLeftComp W (assocInv x w T ≫ (Z₀ ⊗ₘ 𝟙 T) ≫ assoc x w T)
            ((P ⊗ₘ 𝟙 (w ⊗ T)) ≫ assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ⊗≫
        (𝟙 W ⊗ₘ G) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (slotBoxSinkFuse Z₀ P F T).hom) := by
      rw [Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
    _ = 𝟙 _ ⊗≫
        (((𝟙 W ⊗ₘ Kn₁') ≫ (𝟙 W ⊗ₘ G)) ◁
            (tensorLeftComp W (P ⊗ₘ 𝟙 (w ⊗ T)) (assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).inv ≫
          ((tensorLeftComp W Kn₁' G).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ c₁.inv) ≫ (tensorLeftComp W G Kn₁).inv ≫
            (𝟙 W ⊗ₘ G) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ u₁.inv) ≫
              (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (slotIso ω T).inv))) ▷
          ((𝟙 W ⊗ₘ (P ⊗ₘ 𝟙 (w ⊗ T))) ≫ (𝟙 W ⊗ₘ (assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))) ⊗≫
        ((𝟙 W ⊗ₘ G) ≫ (𝟙 W ⊗ₘ (assocInv x w T ≫ (Z₀ ⊗ₘ 𝟙 T) ≫ assoc x w T))) ◁
          (tensorLeftComp W (P ⊗ₘ 𝟙 (w ⊗ T)) (assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ⊗≫
        (𝟙 W ⊗ₘ G) ◁ (tensorLeftComp W (assocInv x w T ≫ (Z₀ ⊗ₘ 𝟙 T) ≫ assoc x w T)
            ((P ⊗ₘ 𝟙 (w ⊗ T)) ≫ assocInv x w T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)).hom ⊗≫
        (𝟙 W ⊗ₘ G) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (slotBoxSinkFuse Z₀ P F T).hom) := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      bicategory

end

end Cattrace
