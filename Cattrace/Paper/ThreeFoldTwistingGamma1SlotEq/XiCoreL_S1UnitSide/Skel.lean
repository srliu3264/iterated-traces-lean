import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Paste
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.HoleFree

/-! # `XiCoreL_S1UnitSide.Skel`: the letter skeleton read forwards, and its calculus for the unit side (G1)

Support for `xcLS1_unitSide` (G1 worker ab2520c9, 2026-10-30; prefix `xcLS1_u`). The unit side is the mirror image of the transport (T):
G4's bricks of moves 46–52 and the cell `xcLS1_uCell` are both INVERSES of letter skeletons `xcLS1_tlift_skel` (the landed Lift module), so
the assembly of (U) is the assembly of a450e's (T) on the inverted cells. Generic, on abstract 1- and 2-cells of a bicategory:
* `xcLS1_u_cell_shape_eq_skel`: the shape of `xcLS1_uCell` is the inverse of a skeleton with the identity merge at the end station;
* `xcLS1_u_sbp_skel`: `sinkBottomPast F g` is a skeleton (from `HoleFree.xcLS1_t_holeFree_sq`; merges and fired bookkeeping trivial);
* `xcLS1_u_slide_shape_eq_skel`: the shape of the slide (`Slide.xcLS1_u_slide_sq`), inverted, is a skeleton whose fired letter is the erased
  slide word, followed by the bookkeeping of that word to the identity and the right unitor;
* `xcLS1_u_stair_symm_shape`: the staircase of (U) inverted is the `squarePaste` of the slide's skeleton with the bricks, followed by that
  bookkeeping whiskered (the triangle);
* `xcLS1_u_skel_trans_wl`: a left whiskering after a skeleton folds into its fired bookkeeping;
* `xcLS1_u_skel_assemble`: two skeletons with the same ends agree when their pair-grouping cells, their squares and their fired cells are
  related by reshaping isos (a450e's `xcLS1_t_skel_assemble'`, unlanded, restated here);
* `xcLS1_u_sp_rebr`: `squarePaste` of two bookkeeping cells on composites is the bookkeeping cell of the pasted composites (a450e's
  `xcLS1_t_sp_rebr`, unlanded, restated here). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

variable {X₀ X₁ X₁' X₀' X₀'' Y S₁ E₁ : B}

/-- **The shape of the unit-side cell is the inverse of a skeleton** (abstract data): the cell's sink form at the end station moved by the
naturality of `α`, its expanded `squarePaste 𝕋 𝔼`, and the identity merge at the end station. `r'` and `rE'` are the cell's own bookkeeping
cells (the skeleton carries their inverses). -/
theorem xcLS1_u_cell_shape_eq_skel {c : X₀ ⟶ X₁} {AIn₁ : X₁ ⟶ X₁'} {s' : X₁' ⟶ Y} {AIn₀ : X₀ ⟶ X₀''} {tσ : X₀'' ⟶ X₁'}
    {r' : AIn₀ ≫ tσ ≅ c ≫ AIn₁} {hE₁ : X₁' ⟶ E₁} {hE₂ : E₁ ⟶ Y} {σend : hE₁ ≫ hE₂ ≅ s'} {hS₁ : X₀'' ⟶ S₁} {hS₂ : S₁ ⟶ X₀'}
    {tI : S₁ ⟶ E₁} {tE : X₀' ⟶ Y} {𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁} {𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂} {S : X₀'' ⟶ X₀'} {σstart : hS₁ ≫ hS₂ ≅ S}
    {c' : X₀' ⟶ Y} {rE' : c' ≅ tE} {Cstart : X₀ ⟶ X₀'} {Mstart : AIn₀ ≫ S ≅ Cstart} :
    whiskerRightIso Mstart.symm c' ≪≫ α_ AIn₀ S c' ≪≫
        whiskerLeftIso AIn₀ (whiskerLeftIso S rE' ≪≫ whiskerRightIso σstart.symm tE ≪≫ α_ hS₁ hS₂ tE ≪≫ whiskerLeftIso hS₁ 𝔼 ≪≫
          (α_ hS₁ tI hE₂).symm ≪≫ whiskerRightIso 𝕋 hE₂ ≪≫ α_ tσ hE₁ hE₂) ≪≫
        (α_ AIn₀ tσ (hE₁ ≫ hE₂)).symm ≪≫ whiskerLeftIso (AIn₀ ≫ tσ) σend ≪≫ whiskerRightIso r' s' ≪≫ α_ c AIn₁ s' =
      (xcLS1_tlift_skel c AIn₁ s' (Iso.refl _) AIn₀ tσ r'.symm hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' rE'.symm Mstart).symm := by
  unfold xcLS1_tlift_skel
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, whiskerLeft_id, Category.comp_id, Category.assoc, whiskerLeft_comp]
  rw [associator_inv_naturality_right_assoc]


/-- **The shape of the slide, inverted, is a skeleton** (abstract data): the slide's inner chain `σstart⁻¹ ≪≫ ρ⁻¹ ≪≫ (bookkeeping of the erased
word) ≪≫ squarePaste 𝕋 𝔼 ≪≫ σend` inverted is the skeleton whose fired letter is the erased word `tE` itself (trivial fired bookkeeping),
followed by that bookkeeping to the identity, whiskered, and the right unitor. -/
theorem xcLS1_u_slide_shape_eq_skel {c : X₀ ⟶ X₁} {AIn₁ : X₁ ⟶ X₁'} {s' : X₁' ⟶ X₀'} {AIn₀ : X₀ ⟶ X₀''} {tσ : X₀'' ⟶ X₁'}
    {r' : AIn₀ ≫ tσ ≅ c ≫ AIn₁} {hE₁ : X₁' ⟶ E₁} {hE₂ : E₁ ⟶ X₀'} {σend : hE₁ ≫ hE₂ ≅ s'} {hS₁ : X₀'' ⟶ S₁} {hS₂ : S₁ ⟶ X₀'}
    {tI : S₁ ⟶ E₁} {tE : X₀' ⟶ X₀'} {𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁} {𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂} {S : X₀'' ⟶ X₀'} {σstart : hS₁ ≫ hS₂ ≅ S}
    {rE' : 𝟙 X₀' ≅ tE} {Cstart : X₀ ⟶ X₀'} {Mstart : AIn₀ ≫ S ≅ Cstart} :
    (Mstart.symm ≪≫ whiskerLeftIso AIn₀ (σstart.symm ≪≫ (ρ_ (hS₁ ≫ hS₂)).symm ≪≫ whiskerLeftIso (hS₁ ≫ hS₂) rE' ≪≫
          squarePaste 𝕋 𝔼 ≪≫ whiskerLeftIso tσ σend) ≪≫ (α_ AIn₀ tσ s').symm ≪≫ whiskerRightIso r' s' ≪≫ α_ c AIn₁ s').symm =
      xcLS1_tlift_skel c AIn₁ s' (Iso.refl _) AIn₀ tσ r'.symm hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart tE (Iso.refl tE) Mstart ≪≫
        whiskerLeftIso Cstart rE'.symm ≪≫ ρ_ Cstart := by
  unfold xcLS1_tlift_skel
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeft_id, Category.comp_id, Category.id_comp, Category.assoc,
    whiskerLeft_comp]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    ← associator_inv_naturality_right_assoc, rightUnitor_comp AIn₀ (hS₁ ≫ hS₂)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- A left whiskering after a skeleton folds into its fired bookkeeping. -/
theorem xcLS1_u_skel_trans_wl (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y) {Cend : X₁ ⟶ Y} (Mend : AIn₁ ≫ s' ≅ Cend)
    (AIn₀ : X₀ ⟶ X₀'') (tσ : X₀'' ⟶ X₁') (r : c ≫ AIn₁ ≅ AIn₀ ≫ tσ) (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y) (σend : hE₁ ≫ hE₂ ≅ s')
    (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') (tI : S₁ ⟶ E₁) (tE : X₀' ⟶ Y) (𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁) (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂)
    (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) (c' : X₀' ⟶ Y) (rE : tE ≅ c') {Cstart : X₀ ⟶ X₀'} (Mstart : AIn₀ ≫ S ≅ Cstart)
    {c'' : X₀' ⟶ Y} (e : c' ≅ c'') :
    xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ tσ r hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' rE Mstart ≪≫ whiskerLeftIso Cstart e =
      xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ tσ r hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c'' (rE ≪≫ e) Mstart := by
  unfold xcLS1_tlift_skel
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]

/-- **The staircase of (U), inverted**: `wr b₁ tail ≪≫ α_ ≪≫ wl f₁' N ≪≫ α⁻¹` with the slide `b₁⁻¹ = K ≪≫ wl C₀ e ≪≫ ρ_ C₀` is the
`squarePaste` of `K` with `N⁻¹`, followed by `e` whiskered and the left unitor (the triangle). -/
theorem xcLS1_u_stair_symm_shape {P Q R T U : B} {C0 : P ⟶ Q} {f1' : P ⟶ T} {C1 : T ⟶ Q} {tail : Q ⟶ R} {tail' : T ⟶ U} {C7 : U ⟶ R}
    {tE₁ : Q ⟶ Q} (b1 : C0 ≅ f1' ≫ C1) (K : f1' ≫ C1 ≅ C0 ≫ tE₁) (e : tE₁ ≅ 𝟙 Q)
    (hb : b1.symm = K ≪≫ whiskerLeftIso C0 e ≪≫ ρ_ C0) (N : C1 ≫ tail ≅ tail' ≫ C7) :
    (whiskerRightIso b1 tail ≪≫ α_ f1' C1 tail ≪≫ whiskerLeftIso f1' N ≪≫ (α_ f1' tail' C7).symm).symm =
      squarePaste K N.symm ≪≫ whiskerLeftIso C0 (whiskerRightIso e tail ≪≫ λ_ tail) := by
  rw [← Iso.symm_symm_eq b1, hb]
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← associator_naturality_middle_assoc, triangle_assoc_comp_left]

end Generic

section Assemble

variable {B : Type u} [Bicategory.{w, v} B]

/-- The inner part of the assembly: the reshaping isos of the station's square move out and the fired reshaping iso cancels (two whisker
exchanges). After a450e's `xcLS1_t_hf0_inner'` (unlanded). -/
theorem xcLS1_u_hf0_inner {X₂ X₃ Y₂ Y₃ : B} {ℓ ℓg : X₃ ⟶ X₂} {H' S : X₂ ⟶ Y₂} {H S₀ : X₃ ⟶ Y₃} {ℓE ℓgE ℓgE' : Y₃ ⟶ Y₂}
    (ρX : ℓ ≅ ℓg) (ρE : ℓE ≅ ℓgE) (rEg : ℓgE ≅ ℓgE') (σ' : H' ≅ S) (σ : H ≅ S₀) (SP : H ≫ ℓgE ≅ ℓg ≫ H') :
    whiskerLeftIso ℓ σ'.symm ≪≫ (whiskerLeftIso H ρE ≪≫ SP ≪≫ whiskerRightIso ρX.symm H').symm ≪≫
        whiskerRightIso σ ℓE ≪≫ whiskerLeftIso S₀ ρE ≪≫ whiskerLeftIso S₀ rEg =
      whiskerRightIso ρX S ≪≫ (whiskerLeftIso ℓg σ'.symm ≪≫ SP.symm ≪≫ whiskerRightIso σ ℓgE ≪≫ whiskerLeftIso S₀ rEg) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]
  slice_lhs 1 2 => rw [whisker_exchange]
  slice_lhs 4 5 => rw [whisker_exchange]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc]

/-- **The assembly on the skeleton**: the skeleton with the station data `ρ`, `squarePaste 𝕋 𝔼`, `rE` equals the skeleton with the reshaped
data `κ`, `squarePaste 𝕋g 𝔼g`, `rEg`, given the kappa identity `hκ`, the reshaping `hSP` of the square and the fired identity `hE`. After
a450e's `xcLS1_t_skel_assemble'` (unlanded). -/
theorem xcLS1_u_skel_assemble {X₀ X₁ X₁' X₀' X₀'' Y S₁ E₁ : B} (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y) {Cend : X₁ ⟶ Y}
    (Mend : AIn₁ ≫ s' ≅ Cend) (AIn₀ : X₀ ⟶ X₀'') {ℓ ℓg : X₀'' ⟶ X₁'} (ρ : c ≫ AIn₁ ≅ AIn₀ ≫ ℓ) (κ : c ≫ AIn₁ ≅ AIn₀ ≫ ℓg) (ρX : ℓ ≅ ℓg)
    (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y) (σend : hE₁ ≫ hE₂ ≅ s') (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') {tI tIg : S₁ ⟶ E₁} {tE tEg : X₀' ⟶ Y}
    (𝕋 : hS₁ ≫ tI ≅ ℓ ≫ hE₁) (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂) (𝕋g : hS₁ ≫ tIg ≅ ℓg ≫ hE₁) (𝔼g : hS₂ ≫ tEg ≅ tIg ≫ hE₂)
    (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) (c' : X₀' ⟶ Y) (rE : tE ≅ c') (ρE : tE ≅ tEg) (rEg : tEg ≅ c') {Cstart : X₀ ⟶ X₀'}
    (Mstart : AIn₀ ≫ S ≅ Cstart) (hκ : ρ ≪≫ whiskerLeftIso AIn₀ ρX = κ)
    (hSP : squarePaste 𝕋 𝔼 = whiskerLeftIso (hS₁ ≫ hS₂) ρE ≪≫ squarePaste 𝕋g 𝔼g ≪≫ whiskerRightIso ρX.symm (hE₁ ≫ hE₂))
    (hE : ρE ≪≫ rEg = rE) :
    xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ ℓ ρ hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' rE Mstart =
      xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ ℓg κ hE₁ hE₂ σend hS₁ hS₂ tIg tEg 𝕋g 𝔼g S σstart c' rEg Mstart := by
  subst hκ hE
  unfold xcLS1_tlift_skel
  rw [hSP, whiskerLeftIso_trans' S ρE rEg, xcLS1_u_hf0_inner]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    associator_naturality_middle_assoc]

/-- `xcLS1_u_skel_assemble` with the reshaping iso of the square given separately (`ρX'`, equal to `ρX`): the two are the same
bookkeeping cell written on the pair as one strand and on the ten strands, whose equation is checked once. -/
theorem xcLS1_u_skel_assemble' {X₀ X₁ X₁' X₀' X₀'' Y S₁ E₁ : B} (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y) {Cend : X₁ ⟶ Y}
    (Mend : AIn₁ ≫ s' ≅ Cend) (AIn₀ : X₀ ⟶ X₀'') {ℓ ℓg : X₀'' ⟶ X₁'} (ρ : c ≫ AIn₁ ≅ AIn₀ ≫ ℓ) (κ : c ≫ AIn₁ ≅ AIn₀ ≫ ℓg) (ρX ρX' : ℓ ≅ ℓg)
    (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y) (σend : hE₁ ≫ hE₂ ≅ s') (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') {tI tIg : S₁ ⟶ E₁} {tE tEg : X₀' ⟶ Y}
    (𝕋 : hS₁ ≫ tI ≅ ℓ ≫ hE₁) (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂) (𝕋g : hS₁ ≫ tIg ≅ ℓg ≫ hE₁) (𝔼g : hS₂ ≫ tEg ≅ tIg ≫ hE₂)
    (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) (c' : X₀' ⟶ Y) (rE : tE ≅ c') (ρE : tE ≅ tEg) (rEg : tEg ≅ c') {Cstart : X₀ ⟶ X₀'}
    (Mstart : AIn₀ ≫ S ≅ Cstart) (hκ : ρ ≪≫ whiskerLeftIso AIn₀ ρX = κ)
    (hSP : squarePaste 𝕋 𝔼 = whiskerLeftIso (hS₁ ≫ hS₂) ρE ≪≫ squarePaste 𝕋g 𝔼g ≪≫ whiskerRightIso ρX'.symm (hE₁ ≫ hE₂))
    (hX : ρX' = ρX) (hE : ρE ≪≫ rEg = rE) :
    xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ ℓ ρ hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' rE Mstart =
      xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ ℓg κ hE₁ hE₂ σend hS₁ hS₂ tIg tEg 𝕋g 𝔼g S σstart c' rEg Mstart := by
  subst hX
  exact xcLS1_u_skel_assemble c AIn₁ s' Mend AIn₀ ρ κ ρX' hE₁ hE₂ σend hS₁ hS₂ 𝕋 𝔼 𝕋g 𝔼g S σstart c' rE ρE rEg Mstart hκ hSP hE

end Assemble

section Paste

variable {B : Type u} [Bicategory.{w, v} B]

/-- `xcLS1_t_skel_paste` for two skeletons with trivial fired bookkeeping: the pasted fired bookkeeping is trivial. -/
theorem xcLS1_u_skel_paste_refl₂ {X₀ X₁ X₂ X₀'' X₁' X₂' S₁ E₁ E₂ X₀' Y₁ Y₂ : B}
    (c₁ : X₀ ⟶ X₁) (c₂ : X₁ ⟶ X₂) (AIn₀ : X₀ ⟶ X₀'') (AIn₁ : X₁ ⟶ X₁') (AIn₂ : X₂ ⟶ X₂') (tσ₁ : X₀'' ⟶ X₁') (tσ₂ : X₁' ⟶ X₂')
    (r₁ : c₁ ≫ AIn₁ ≅ AIn₀ ≫ tσ₁) (r₂ : c₂ ≫ AIn₂ ≅ AIn₁ ≫ tσ₂)
    (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y₁) (hE'₁ : X₂' ⟶ E₂) (hE'₂ : E₂ ⟶ Y₂)
    (tI₁ : S₁ ⟶ E₁) (tE₁ : X₀' ⟶ Y₁) (tI₂ : E₁ ⟶ E₂) (tE₂ : Y₁ ⟶ Y₂)
    (𝕋₁ : hS₁ ≫ tI₁ ≅ tσ₁ ≫ hE₁) (𝔼₁ : hS₂ ≫ tE₁ ≅ tI₁ ≫ hE₂) (𝕋₂ : hE₁ ≫ tI₂ ≅ tσ₂ ≫ hE'₁) (𝔼₂ : hE₂ ≫ tE₂ ≅ tI₂ ≫ hE'₂)
    (S₀ : X₀'' ⟶ X₀') (s₁' : X₁' ⟶ Y₁) (s₂' : X₂' ⟶ Y₂) (σ₀ : hS₁ ≫ hS₂ ≅ S₀) (σ₁ : hE₁ ≫ hE₂ ≅ s₁') (σ₂ : hE'₁ ≫ hE'₂ ≅ s₂')
    {C₀ : X₀ ⟶ X₀'} {C₁ : X₁ ⟶ Y₁} {C₂ : X₂ ⟶ Y₂} (M₀ : AIn₀ ≫ S₀ ≅ C₀) (M₁ : AIn₁ ≫ s₁' ≅ C₁) (M₂ : AIn₂ ≫ s₂' ≅ C₂) :
    squarePaste (xcLS1_tlift_skel c₁ AIn₁ s₁' M₁ AIn₀ tσ₁ r₁ hE₁ hE₂ σ₁ hS₁ hS₂ tI₁ tE₁ 𝕋₁ 𝔼₁ S₀ σ₀ tE₁ (Iso.refl tE₁) M₀)
        (xcLS1_tlift_skel c₂ AIn₂ s₂' M₂ AIn₁ tσ₂ r₂ hE'₁ hE'₂ σ₂ hE₁ hE₂ tI₂ tE₂ 𝕋₂ 𝔼₂ s₁' σ₁ tE₂ (Iso.refl tE₂) M₁) =
      xcLS1_tlift_skel (c₁ ≫ c₂) AIn₂ s₂' M₂ AIn₀ (tσ₁ ≫ tσ₂) (squarePaste r₁ r₂) hE'₁ hE'₂ σ₂ hS₁ hS₂ (tI₁ ≫ tI₂) (tE₁ ≫ tE₂)
        (compNat 𝕋₁ 𝕋₂) (compNat 𝔼₁ 𝔼₂) S₀ σ₀ (tE₁ ≫ tE₂) (Iso.refl _) M₀ := by
  rw [xcLS1_t_skel_paste, whiskerRightIso_refl', whiskerLeftIso_refl', Iso.refl_trans]

/-- **Seven letter skeletons with trivial fired bookkeeping pasted** (`xcLS1_u_skel_paste_refl₂` six times, on abstract data): the
right-nested `squarePaste` of seven consecutive skeletons is the skeleton of the composite letter, with trivial fired bookkeeping. -/
theorem xcLS1_u_skel_paste7_refl {X0 P0 H0 F0 X1 P1 H1 F1 X2 P2 H2 F2 X3 P3 H3 F3 X4 P4 H4 F4 X5 P5 H5 F5 X6 P6 H6 F6 X7 P7 H7 F7 : B}
    (AIn0 : X0 ⟶ P0) (h0a : P0 ⟶ H0) (h0b : H0 ⟶ F0) (S0 : P0 ⟶ F0) (σ0 : h0a ≫ h0b ≅ S0) {C0 : X0 ⟶ F0} (M0 : AIn0 ≫ S0 ≅ C0)
    (AIn1 : X1 ⟶ P1) (h1a : P1 ⟶ H1) (h1b : H1 ⟶ F1) (S1 : P1 ⟶ F1) (σ1 : h1a ≫ h1b ≅ S1) {C1 : X1 ⟶ F1} (M1 : AIn1 ≫ S1 ≅ C1)
    (AIn2 : X2 ⟶ P2) (h2a : P2 ⟶ H2) (h2b : H2 ⟶ F2) (S2 : P2 ⟶ F2) (σ2 : h2a ≫ h2b ≅ S2) {C2 : X2 ⟶ F2} (M2 : AIn2 ≫ S2 ≅ C2)
    (AIn3 : X3 ⟶ P3) (h3a : P3 ⟶ H3) (h3b : H3 ⟶ F3) (S3 : P3 ⟶ F3) (σ3 : h3a ≫ h3b ≅ S3) {C3 : X3 ⟶ F3} (M3 : AIn3 ≫ S3 ≅ C3)
    (AIn4 : X4 ⟶ P4) (h4a : P4 ⟶ H4) (h4b : H4 ⟶ F4) (S4 : P4 ⟶ F4) (σ4 : h4a ≫ h4b ≅ S4) {C4 : X4 ⟶ F4} (M4 : AIn4 ≫ S4 ≅ C4)
    (AIn5 : X5 ⟶ P5) (h5a : P5 ⟶ H5) (h5b : H5 ⟶ F5) (S5 : P5 ⟶ F5) (σ5 : h5a ≫ h5b ≅ S5) {C5 : X5 ⟶ F5} (M5 : AIn5 ≫ S5 ≅ C5)
    (AIn6 : X6 ⟶ P6) (h6a : P6 ⟶ H6) (h6b : H6 ⟶ F6) (S6 : P6 ⟶ F6) (σ6 : h6a ≫ h6b ≅ S6) {C6 : X6 ⟶ F6} (M6 : AIn6 ≫ S6 ≅ C6)
    (AIn7 : X7 ⟶ P7) (h7a : P7 ⟶ H7) (h7b : H7 ⟶ F7) (S7 : P7 ⟶ F7) (σ7 : h7a ≫ h7b ≅ S7) {C7 : X7 ⟶ F7} (M7 : AIn7 ≫ S7 ≅ C7)
    (c1 : X0 ⟶ X1) (tσ1 : P0 ⟶ P1) (r1 : c1 ≫ AIn1 ≅ AIn0 ≫ tσ1) (tI1 : H0 ⟶ H1) (tE1 : F0 ⟶ F1) (𝕋1 : h0a ≫ tI1 ≅ tσ1 ≫ h1a) (𝔼1 : h0b ≫ tE1 ≅ tI1 ≫ h1b)
    (c2 : X1 ⟶ X2) (tσ2 : P1 ⟶ P2) (r2 : c2 ≫ AIn2 ≅ AIn1 ≫ tσ2) (tI2 : H1 ⟶ H2) (tE2 : F1 ⟶ F2) (𝕋2 : h1a ≫ tI2 ≅ tσ2 ≫ h2a) (𝔼2 : h1b ≫ tE2 ≅ tI2 ≫ h2b)
    (c3 : X2 ⟶ X3) (tσ3 : P2 ⟶ P3) (r3 : c3 ≫ AIn3 ≅ AIn2 ≫ tσ3) (tI3 : H2 ⟶ H3) (tE3 : F2 ⟶ F3) (𝕋3 : h2a ≫ tI3 ≅ tσ3 ≫ h3a) (𝔼3 : h2b ≫ tE3 ≅ tI3 ≫ h3b)
    (c4 : X3 ⟶ X4) (tσ4 : P3 ⟶ P4) (r4 : c4 ≫ AIn4 ≅ AIn3 ≫ tσ4) (tI4 : H3 ⟶ H4) (tE4 : F3 ⟶ F4) (𝕋4 : h3a ≫ tI4 ≅ tσ4 ≫ h4a) (𝔼4 : h3b ≫ tE4 ≅ tI4 ≫ h4b)
    (c5 : X4 ⟶ X5) (tσ5 : P4 ⟶ P5) (r5 : c5 ≫ AIn5 ≅ AIn4 ≫ tσ5) (tI5 : H4 ⟶ H5) (tE5 : F4 ⟶ F5) (𝕋5 : h4a ≫ tI5 ≅ tσ5 ≫ h5a) (𝔼5 : h4b ≫ tE5 ≅ tI5 ≫ h5b)
    (c6 : X5 ⟶ X6) (tσ6 : P5 ⟶ P6) (r6 : c6 ≫ AIn6 ≅ AIn5 ≫ tσ6) (tI6 : H5 ⟶ H6) (tE6 : F5 ⟶ F6) (𝕋6 : h5a ≫ tI6 ≅ tσ6 ≫ h6a) (𝔼6 : h5b ≫ tE6 ≅ tI6 ≫ h6b)
    (c7 : X6 ⟶ X7) (tσ7 : P6 ⟶ P7) (r7 : c7 ≫ AIn7 ≅ AIn6 ≫ tσ7) (tI7 : H6 ⟶ H7) (tE7 : F6 ⟶ F7) (𝕋7 : h6a ≫ tI7 ≅ tσ7 ≫ h7a) (𝔼7 : h6b ≫ tE7 ≅ tI7 ≫ h7b) :
    squarePaste (xcLS1_tlift_skel c1 AIn1 S1 M1 AIn0 tσ1 r1 h1a h1b σ1 h0a h0b tI1 tE1 𝕋1 𝔼1 S0 σ0 tE1 (Iso.refl tE1) M0) (squarePaste (xcLS1_tlift_skel c2 AIn2 S2 M2 AIn1 tσ2 r2 h2a h2b σ2 h1a h1b tI2 tE2 𝕋2 𝔼2 S1 σ1 tE2 (Iso.refl tE2) M1) (squarePaste (xcLS1_tlift_skel c3 AIn3 S3 M3 AIn2 tσ3 r3 h3a h3b σ3 h2a h2b tI3 tE3 𝕋3 𝔼3 S2 σ2 tE3 (Iso.refl tE3) M2) (squarePaste (xcLS1_tlift_skel c4 AIn4 S4 M4 AIn3 tσ4 r4 h4a h4b σ4 h3a h3b tI4 tE4 𝕋4 𝔼4 S3 σ3 tE4 (Iso.refl tE4) M3) (squarePaste (xcLS1_tlift_skel c5 AIn5 S5 M5 AIn4 tσ5 r5 h5a h5b σ5 h4a h4b tI5 tE5 𝕋5 𝔼5 S4 σ4 tE5 (Iso.refl tE5) M4) (squarePaste (xcLS1_tlift_skel c6 AIn6 S6 M6 AIn5 tσ6 r6 h6a h6b σ6 h5a h5b tI6 tE6 𝕋6 𝔼6 S5 σ5 tE6 (Iso.refl tE6) M5) (xcLS1_tlift_skel c7 AIn7 S7 M7 AIn6 tσ7 r7 h7a h7b σ7 h6a h6b tI7 tE7 𝕋7 𝔼7 S6 σ6 tE7 (Iso.refl tE7) M6)))))) =
      xcLS1_tlift_skel (c1 ≫ (c2 ≫ (c3 ≫ (c4 ≫ (c5 ≫ (c6 ≫ c7)))))) AIn7 S7 M7 AIn0 (tσ1 ≫ (tσ2 ≫ (tσ3 ≫ (tσ4 ≫ (tσ5 ≫ (tσ6 ≫ tσ7)))))) (squarePaste r1 (squarePaste r2 (squarePaste r3 (squarePaste r4 (squarePaste r5 (squarePaste r6 r7)))))) h7a h7b σ7 h0a h0b (tI1 ≫ (tI2 ≫ (tI3 ≫ (tI4 ≫ (tI5 ≫ (tI6 ≫ tI7)))))) (tE1 ≫ (tE2 ≫ (tE3 ≫ (tE4 ≫ (tE5 ≫ (tE6 ≫ tE7)))))) (compNat 𝕋1 (compNat 𝕋2 (compNat 𝕋3 (compNat 𝕋4 (compNat 𝕋5 (compNat 𝕋6 𝕋7)))))) (compNat 𝔼1 (compNat 𝔼2 (compNat 𝔼3 (compNat 𝔼4 (compNat 𝔼5 (compNat 𝔼6 𝔼7)))))) S0 σ0 (tE1 ≫ (tE2 ≫ (tE3 ≫ (tE4 ≫ (tE5 ≫ (tE6 ≫ tE7)))))) (Iso.refl _) M0 := by
  simp only [xcLS1_u_skel_paste_refl₂]

/-- `xcLS1_u_skel_trans_wl` for a trivial fired bookkeeping. -/
theorem xcLS1_u_skel_trans_wl_refl {X₀ X₁ X₁' X₀' X₀'' Y S₁ E₁ : B} (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y) {Cend : X₁ ⟶ Y}
    (Mend : AIn₁ ≫ s' ≅ Cend) (AIn₀ : X₀ ⟶ X₀'') (tσ : X₀'' ⟶ X₁') (r : c ≫ AIn₁ ≅ AIn₀ ≫ tσ) (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y)
    (σend : hE₁ ≫ hE₂ ≅ s') (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') (tI : S₁ ⟶ E₁) (tE : X₀' ⟶ Y) (𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁)
    (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂) (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) {Cstart : X₀ ⟶ X₀'} (Mstart : AIn₀ ≫ S ≅ Cstart)
    {c'' : X₀' ⟶ Y} (e : tE ≅ c'') :
    xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ tσ r hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart tE (Iso.refl tE) Mstart ≪≫
        whiskerLeftIso Cstart e =
      xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ tσ r hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c'' e Mstart := by
  rw [xcLS1_u_skel_trans_wl, Iso.refl_trans]

/-- The six bricks of (U) as a right-nested `compNat` of their inverses, inverted, is their right-nested `squarePaste`. -/
theorem xcLS1_u_compNat6_symm {X₁ X₂ X₃ X₄ X₅ X₆ X₇ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ : B} {C₁ : X₁ ⟶ Y₁} {C₂ : X₂ ⟶ Y₂} {C₃ : X₃ ⟶ Y₃}
    {C₄ : X₄ ⟶ Y₄} {C₅ : X₅ ⟶ Y₅} {C₆ : X₆ ⟶ Y₆} {C₇ : X₇ ⟶ Y₇} {a₂ : X₁ ⟶ X₂} {a₃ : X₂ ⟶ X₃} {a₄ : X₃ ⟶ X₄} {a₅ : X₄ ⟶ X₅}
    {a₆ : X₅ ⟶ X₆} {a₇ : X₆ ⟶ X₇} {g₂ : Y₁ ⟶ Y₂} {g₃ : Y₂ ⟶ Y₃} {g₄ : Y₃ ⟶ Y₄} {g₅ : Y₄ ⟶ Y₅} {g₆ : Y₅ ⟶ Y₆} {g₇ : Y₆ ⟶ Y₇}
    (m₂ : a₂ ≫ C₂ ≅ C₁ ≫ g₂) (m₃ : a₃ ≫ C₃ ≅ C₂ ≫ g₃) (m₄ : a₄ ≫ C₄ ≅ C₃ ≫ g₄) (m₅ : a₅ ≫ C₅ ≅ C₄ ≫ g₅)
    (m₆ : a₆ ≫ C₆ ≅ C₅ ≫ g₆) (m₇ : a₇ ≫ C₇ ≅ C₆ ≫ g₇) :
    (compNat m₂.symm (compNat m₃.symm (compNat m₄.symm (compNat m₅.symm (compNat m₆.symm m₇.symm))))).symm =
      squarePaste m₂ (squarePaste m₃ (squarePaste m₄ (squarePaste m₅ (squarePaste m₆ m₇)))) := by
  simp only [compNat_symm_eq_squarePaste, Iso.symm_symm_eq]

/-- **The staircase of (U), inverted**, with its six bricks: `xcLS1_u_stair_symm_shape` and `xcLS1_u_compNat6_symm`. -/
theorem xcLS1_u_stair_symm_shape6 {P Q T X₂ X₃ X₄ X₅ X₆ X₇ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ : B} {C0 : P ⟶ Q} {f1' : P ⟶ T} {C1 : T ⟶ Q}
    {tE₁ : Q ⟶ Q} (b1 : C0 ≅ f1' ≫ C1) (K : f1' ≫ C1 ≅ C0 ≫ tE₁) (e : tE₁ ≅ 𝟙 Q)
    (hb : b1.symm = K ≪≫ whiskerLeftIso C0 e ≪≫ ρ_ C0)
    {C₂ : X₂ ⟶ Y₂} {C₃ : X₃ ⟶ Y₃} {C₄ : X₄ ⟶ Y₄} {C₅ : X₅ ⟶ Y₅} {C₆ : X₆ ⟶ Y₆} {C₇ : X₇ ⟶ Y₇} {a₂ : T ⟶ X₂} {a₃ : X₂ ⟶ X₃}
    {a₄ : X₃ ⟶ X₄} {a₅ : X₄ ⟶ X₅} {a₆ : X₅ ⟶ X₆} {a₇ : X₆ ⟶ X₇} {g₂ : Q ⟶ Y₂} {g₃ : Y₂ ⟶ Y₃} {g₄ : Y₃ ⟶ Y₄} {g₅ : Y₄ ⟶ Y₅}
    {g₆ : Y₅ ⟶ Y₆} {g₇ : Y₆ ⟶ Y₇} (m₂ : a₂ ≫ C₂ ≅ C1 ≫ g₂) (m₃ : a₃ ≫ C₃ ≅ C₂ ≫ g₃) (m₄ : a₄ ≫ C₄ ≅ C₃ ≫ g₄)
    (m₅ : a₅ ≫ C₅ ≅ C₄ ≫ g₅) (m₆ : a₆ ≫ C₆ ≅ C₅ ≫ g₆) (m₇ : a₇ ≫ C₇ ≅ C₆ ≫ g₇) :
    (whiskerRightIso b1 (g₂ ≫ (g₃ ≫ (g₄ ≫ (g₅ ≫ (g₆ ≫ g₇))))) ≪≫ α_ f1' C1 _ ≪≫
        whiskerLeftIso f1' (compNat m₂.symm (compNat m₃.symm (compNat m₄.symm (compNat m₅.symm (compNat m₆.symm m₇.symm))))) ≪≫
        (α_ f1' (a₂ ≫ (a₃ ≫ (a₄ ≫ (a₅ ≫ (a₆ ≫ a₇))))) C₇).symm).symm =
      squarePaste K (squarePaste m₂ (squarePaste m₃ (squarePaste m₄ (squarePaste m₅ (squarePaste m₆ m₇))))) ≪≫
        whiskerLeftIso C0 (whiskerRightIso e _ ≪≫ λ_ _) := by
  rw [xcLS1_u_stair_symm_shape b1 K e hb, xcLS1_u_compNat6_symm]

end Paste

section Rebr

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The braids of the pasted composites, from those of the two squares. -/
theorem xcLS1_u_br_paste {s t r m m' q : Obj B} {a : Word s t} {b : Word t r} {c : Word s m} {d : Word m r} {e : Word t q} {f : Word q m'}
    {g : Word r m'} (h₁ : (a.comp b).braids = (c.comp d).braids) (h₂ : (e.comp f).braids = (b.comp g).braids) :
    ((a.comp e).comp f).braids = (c.comp (d.comp g)).braids := by
  simp only [Word.braids, Word.braidsAux] at h₁ h₂ ⊢
  rw [List.append_assoc, h₂, ← List.append_assoc, h₁, List.append_assoc]

/-- `squarePaste` of two bookkeeping cells on composites is the bookkeeping cell of the pasted composites (`Cell.compAssoc` for the
associators, `rebr_compL`, `rebr_compR`, `rebr_trans`). After a450e's `xcLS1_t_sp_rebr` (unlanded). -/
theorem xcLS1_u_sp_rebr {s t r m m' q : Obj B} (a : Word s t) (b : Word t r) (c : Word s m) (d : Word m r) (e : Word t q) (f : Word q m')
    (g : Word r m') (h₁ : (a.comp b).braids = (c.comp d).braids) (h₂ : (e.comp f).braids = (b.comp g).braids) :
    squarePaste (rebr (a.comp b) (c.comp d) h₁) (rebr (e.comp f) (b.comp g) h₂) =
      rebr ((a.comp e).comp f) (c.comp (d.comp g)) (xcLS1_u_br_paste h₁ h₂) := by
  have hα₁ : (α_ a.eval e.eval f.eval : ((a.comp e).comp f).eval ≅ (a.comp (e.comp f)).eval) =
      rebr ((a.comp e).comp f) (a.comp (e.comp f)) (by simp only [Word.braids, Word.braidsAux, List.append_assoc]) :=
    (rebr_eq_cell (Cell.compAssoc a e f) _).symm
  have hα₂ : ((α_ a.eval b.eval g.eval).symm : (a.comp (b.comp g)).eval ≅ ((a.comp b).comp g).eval) =
      rebr (a.comp (b.comp g)) ((a.comp b).comp g) (by simp only [Word.braids, Word.braidsAux, List.append_assoc]) := by
    rw [← rebr_symm _ _ (by simp only [Word.braids, Word.braidsAux, List.append_assoc])]
    exact congrArg Iso.symm (rebr_eq_cell (Cell.compAssoc a b g) _).symm
  have hα₃ : (α_ c.eval d.eval g.eval : ((c.comp d).comp g).eval ≅ (c.comp (d.comp g)).eval) =
      rebr ((c.comp d).comp g) (c.comp (d.comp g)) (by simp only [Word.braids, Word.braidsAux, List.append_assoc]) :=
    (rebr_eq_cell (Cell.compAssoc c d g) _).symm
  have h₁' : Word.braidsAux [] a ++ Word.braidsAux [] b = Word.braidsAux [] c ++ Word.braidsAux [] d := by
    simpa only [Word.braids, Word.braidsAux] using h₁
  have h₂' : Word.braidsAux [] e ++ Word.braidsAux [] f = Word.braidsAux [] b ++ Word.braidsAux [] g := by
    simpa only [Word.braids, Word.braidsAux] using h₂
  unfold squarePaste
  erw [hα₁, hα₂, hα₃, ← rebr_compL a (e.comp f) (b.comp g) h₂ (by simp only [Word.braids, Word.braidsAux, h₂']),
    ← rebr_compR (a.comp b) (c.comp d) g h₁ (by simp only [Word.braids, Word.braidsAux, h₁']), rebr_trans, rebr_trans, rebr_trans,
    rebr_trans]

end Rebr

section Brick

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **G4's brick is a skeleton**: the sink carried past a letter `g` that does not touch the pair (`sinkBottomPast F g`, the inverse of a brick
of (U)) is the letter skeleton with the pair-grouping square `κ⁻` (`slotKappaInv`), the hole-free transport square (the sink's whisker of the
unit swap) and its erase square (`L`'s naturality), the sink forms `xcLS1_tSinkBr`, the identity merges and the trivial fired bookkeeping
(`HoleFree.xcLS1_t_holeFree_sq`). Generic in the letter and the unit constraints `ι`, `ι'` of the idle strands at its two stations. -/
theorem xcLS1_u_sbp_skel {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R' : B} (g : R ⟶ R') {e : R ⟶ R} {e' : R' ⟶ R'}
    (ι : e ≅ 𝟙 R) (ι' : e' ≅ 𝟙 R') :
    sinkBottomPast F g =
      xcLS1_tlift_skel (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (assocInv y₁ y₂ R') ((F ⊗ₘ 𝟙 R') ≫ lunit R') (Iso.refl _) (assocInv y₁ y₂ R)
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ g) (slotKappaInv y₁ y₂ g) (F ⊗ₘ e') ((𝟙 (unitObj B) ⊗ₘ e') ≫ lunit R') (xcLS1_tSinkBr F e' ι')
        (F ⊗ₘ e) ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit R) (𝟙 (unitObj B) ⊗ₘ g) g (whiskerNatLeft F (unitSwapIso ι ι' g))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat g).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso ι ι' g)) _ ≪≫ α_ _ _ _)
        ((F ⊗ₘ 𝟙 R) ≫ lunit R) (xcLS1_tSinkBr F e ι) g (Iso.refl g) (Iso.refl _) := by
  rw [xcLS1_t_holeFree_sq F g ι ι']
  simp only [xcLS1_tlift_skel, Iso.refl_symm, whiskerLeftIso_refl', whiskerRightIso_refl', Iso.refl_trans, Iso.trans_refl]

end Brick

end TwoDualizableData

end Cattrace
