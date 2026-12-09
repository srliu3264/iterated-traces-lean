import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_B7_Defs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.HoleFree
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-! # B7 handoff (G3 worker af404, 2026-10-27): what is proved towards `xcLS1_tw_B7_sq`, and what remains

Proved: the `S₇` half (`T₇`, `E₇` are HoleFree's square at the idle letter; `sinkBottomPast F (U_W ⊗ a)` with `S₇` inside), the idle unit
`c : e_Y ≅ U_Y` (`c_eq`), the idle-unit naturalities of `assocNat` and `Word.eraseTensR`, the `map₂`-of-`⊗` bookkeeping, the pasting of
conjugated squares (`squarePaste_conj`), (I-a) the extraction of the idle unit from `squarePaste T₆ E₆` (`mate_idle`, via `E₆_idle`),
`assocInvNat` as the vertical mate of `assocNat` (`assocInvNat_symm_eq_vmate`), and Lemma I (`mate`) from (I-a) and (I-b).
(I-b) the mate identity at `U_Y` (`mate₀`) through the `vmate` calculus, and the vertical-mate reading of `E₁core` (`E₁core_symm_eq_vmate`,
proved by the B7 taker 2026-10-27 11:10Z via `E₆₀_symm_eq`, `eraseTriL_symm_eq_vmate`, `vmate_compNat`). No `sorry`.
Lemma II (the `y`-strand bookkeeping) is not stated here. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
noncomputable section

section N
variable {X X' Y Y' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') {e : Z ⟶ Z} (c : e ≅ 𝟙 Z)

/-- `map₂` of `⊗` on two idle-left 2-cells composes in the right factor. -/
theorem xcLS1_tw_B7_map₂_idL_comp {X X' Y Y' : B} (f : X ⟶ X') {u v w : Y ⟶ Y'} (c₁ : u ⟶ v) (c₂ : v ⟶ w) :
    (tensorFun B).map₂ ((𝟙 f ×ₘ c₁ : (f ×ₘ u) ⟶ (f ×ₘ v))) ≫ (tensorFun B).map₂ ((𝟙 f ×ₘ c₂ : (f ×ₘ v) ⟶ (f ×ₘ w))) =
      (tensorFun B).map₂ ((𝟙 f ×ₘ (c₁ ≫ c₂) : (f ×ₘ u) ⟶ (f ×ₘ w))) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- `map₂` of `⊗` at the idle pair is the identity. -/
theorem xcLS1_tw_B7_map₂_idL_id {X X' Y Y' : B} (f : X ⟶ X') (u : Y ⟶ Y') :
    (tensorFun B).map₂ ((𝟙 f ×ₘ 𝟙 u : (f ×ₘ u) ⟶ (f ×ₘ u))) = 𝟙 (f ⊗ₘ u) := by
  rw [show (𝟙 f ×ₘ 𝟙 u : (f, u) ⟶ (f, u)) = 𝟙 (f, u) from rfl, PrelaxFunctor.map₂_id]

/-- `a_{(f,g,e)}` at an idle `e ≅ U_Z` is `a_{(f,g,U_Z)}` conjugated by the unit constraint on the two legs. -/
theorem xcLS1_tw_B7_assocNat_idle :
    assocNat f g e =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ⊗ₘ g)) c)) (assoc X' Y' Z) ≪≫ assocNat f g (𝟙 Z) ≪≫
        whiskerLeftIso (assoc X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) c)))).symm := by
  have h := assocNat_natural₃ f g c.hom
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← Category.assoc, h, Category.assoc, ← whiskerLeft_comp, xcLS1_tw_B7_map₂_idL_comp, xcLS1_tw_B7_map₂_idL_comp,
    Iso.hom_inv_id, xcLS1_tw_B7_map₂_idL_id, xcLS1_tw_B7_map₂_idL_id, whiskerLeft_id, Category.comp_id]

/-- `Word.eraseTensR a b` at an idle `e ≅ U_Z` is the one at `U_Z` conjugated by the unit constraint on the two legs. -/
theorem xcLS1_tw_B7_eraseTensR_idle {P Q R : B} (a : P ⟶ Q) (b : Q ⟶ R) :
    Word.eraseTensR a b e =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (a ≫ b)) c) ≪≫ Word.eraseTensR a b (𝟙 Z) ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl a) c)).symm (b ⊗ₘ 𝟙 Z) := by
  have hw := (tensorFun B).map₂_whisker_right ((𝟙 a ×ₘ c.inv : (a ×ₘ 𝟙 Z) ⟶ (a ×ₘ e))) (b ×ₘ 𝟙 Z)
  rw [← Category.assoc, Iso.eq_comp_inv] at hw
  ext
  simp only [Word.eraseTensR, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, Category.assoc]
  rw [← hw, ← Category.assoc, ← Category.assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext (by simp) ?_
  show (ρ_ e).inv = (c.hom ≫ (ρ_ (𝟙 Z)).inv) ≫ c.inv ▷ 𝟙 Z
  rw [rightUnitor_inv_naturality, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

end N

section Conj
variable {X X' X'' Y Y' Y'' : B} {a a₁ : X ⟶ X'} {b b₁ : X' ⟶ X''} {a' a₁' : Y ⟶ Y'} {b' b₁' : Y' ⟶ Y''}
  {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''}

omit [SymmetricMonoidalBicategory B] in
/-- Pasting two squares whose legs are conjugated: the conjugations leave as legs of the pasted square. -/
theorem xcLS1_tw_B7_squarePaste_conj (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') (p : a₁ ≅ a) (q : b₁ ≅ b)
    (p' : a' ≅ a₁') (q' : b' ≅ b₁') :
    squarePaste (whiskerRightIso p w' ≪≫ σ ≪≫ whiskerLeftIso w p') (whiskerRightIso q w'' ≪≫ τ ≪≫ whiskerLeftIso w' q') =
      whiskerRightIso (whiskerRightIso p b₁ ≪≫ whiskerLeftIso a q) w'' ≪≫ squarePaste σ τ ≪≫
        whiskerLeftIso w (whiskerRightIso p' b' ≪≫ whiskerLeftIso a₁' q') := by
  ext
  simp only [squarePaste, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  rw [associator_inv_naturality_right_assoc a₁ w' q'.hom, whisker_exchange_assoc (p.hom ▷ w') q'.hom,
    whisker_exchange_assoc σ.hom q'.hom, whisker_exchange_assoc (w ◁ p'.hom) q'.hom, associator_naturality_right w a₁' q'.hom,
    associator_naturality_middle_assoc w p'.hom b', associator_naturality_middle_assoc a q.hom w'',
    associator_naturality_left_assoc p.hom b₁ w'', ← whisker_exchange_assoc p.hom (q.hom ▷ w''), ← whisker_exchange_assoc p.hom τ.hom,
    associator_inv_naturality_left_assoc p.hom w' b']
end Conj

section Mate
variable {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')

/-- **`a•_{(f,g,h)}` is the vertical mate of `a_{(f,g,h)}`** along the counit of `a_{X,Y,Z}` and the unit of `a_{X',Y',Z'}`
(`assocUnit_isModif`, the left triangle); the general form of `slotKappaInv_symm_eq_vmate`. -/
theorem xcLS1_tw_B7_assocInvNat_symm_eq_vmate :
    (assocInvNat f g h).symm = vmate (assocCounit X Y Z) (assocUnit X' Y' Z') (assocNat f g h).symm := by
  have hT : (assocUnit X Y Z).hom ▷ assoc X Y Z ⊗≫ assoc X Y Z ◁ (assocCounit X Y Z).hom =
      (λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv :=
    ((assocEquiv B).app (X, Y, Z)).left_triangle_hom
  apply eq_vmate_of_whiskerLeft _ (assocUnit X Y Z) hT
  have hk := (assocUnit_isModif f g h).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at hk
  have hk' : assoc X Y Z ◁ (assocInvNat f g h).hom =
      (α_ _ _ _).inv ≫ (assocNat f g h).inv ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom ≫
        ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫
      (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom), ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [hk]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.symm_hom, Iso.symm_inv]
  rw [← cancel_epi (assoc X Y Z ◁ (assocInvNat f g h).hom), whiskerLeft_hom_inv, hk']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
end Mate

section Unmate
variable {P P' S : B} {e : P ⟶ P'} {e' : P' ⟶ P}

omit [SymmetricMonoidalBicategory B] in
/-- **Un-mating along an adjoint equivalence with trivial second leg.** For `n : e ≫ s ≅ t ≫ 𝟙`, `n⁻¹` is the vertical mate of `n` along
`εe`, `(λ_ 𝟙)⁻¹` carried back across `e ⊣ e'` by the unit `ηe`. Source: `vmate_hom` (VerticalMate), the left triangle `hT`.
Proof. `ext`; `vmate_hom`; the `𝟙 S` bookkeeping (`ρ`, `◁ (λ_ 𝟙).inv`, `▷ 𝟙`) is coherence; `whisker_exchange` moves `ηe ▷ _` next to `_ ◁ εe`
across `e' ◁ n.inv`, `hT` turns `ηe ▷ e ≫ α ≫ e ◁ εe` into `λ ≫ ρ⁻¹`, and the remaining structural cells cancel (`bicategory`). -/
theorem xcLS1_tw_B7_unmate (εe : e' ≫ e ≅ 𝟙 P') (ηe : 𝟙 P ≅ e ≫ e')
    (hT : ηe.hom ▷ e ≫ (α_ _ _ _).hom ≫ e ◁ εe.hom = (λ_ e).hom ≫ (ρ_ e).inv) {s : P' ⟶ S} {t : P ⟶ S}
    (n : e ≫ s ≅ t ≫ 𝟙 S) :
    n.symm = ρ_ t ≪≫ (λ_ t).symm ≪≫ whiskerRightIso ηe t ≪≫ α_ e e' t ≪≫
      whiskerLeftIso e (vmate εe (λ_ (𝟙 S)).symm n ≪≫ ρ_ s) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, vmate_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  symm
  calc _ = 𝟙 _ ⊗≫ (ηe.hom ▷ (t ≫ 𝟙 S) ≫ (e ≫ e') ◁ n.inv) ⊗≫ e ◁ (εe.hom ▷ s) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 P ◁ n.inv ≫ ηe.hom ▷ (e ≫ s)) ⊗≫ e ◁ (εe.hom ▷ s) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ 𝟙 P ◁ n.inv ⊗≫ (ηe.hom ▷ e ≫ (α_ _ _ _).hom ≫ e ◁ εe.hom) ▷ s ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 P ◁ n.inv ⊗≫ ((λ_ e).hom ≫ (ρ_ e).inv) ▷ s ⊗≫ 𝟙 _ := by
        rw [hT]
    _ = n.inv := by
        bicategory
end Unmate

section TriL
variable (W Y : B)

/-- **`eraseTriL⁻¹` is the vertical mate of `leftTwoUnitor⁻¹`** (each followed by the right unitor) along the counit of `a_{I,W,Y}`:
the two readings of the left 2-unitor at `a•` and at `a`. Source: `Word.eraseTriL`'s definition, `vmate_hom`; coherence. -/
theorem xcLS1_tw_B7_eraseTriL_symm_eq_vmate :
    (Word.eraseTriL W Y).symm ≪≫ (ρ_ (lunit (W ⊗ Y))).symm =
      vmate (assocCounit (unitObj B) W Y) (λ_ (𝟙 (W ⊗ Y))).symm
        ((leftTwoUnitor W Y).symm ≪≫ (ρ_ (lunit W ⊗ₘ 𝟙 Y)).symm) := by
  ext
  simp only [vmate_hom, Word.eraseTriL, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory
end TriL

section B7
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B)

/-- `T₇` is the sink's whisker of the unit swap of the idle letter. -/
theorem xcLS1_tw_B7_T₇_eq :
    xcLS1_tw_B7_T₇ F Z₁ Z₂ W T =
      whiskerNatLeft F (unitSwapIso (xcLS1_tw_B7_ι₆ Z₁ Z₂ W T) (xcLS1_tw_B7_ι₇ Z₁ Z₂ W T) (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)) := by
  rw [xcLS1_tw_B7_T₇, assocNat_box (Iso.refl _) (Iso.refl _) (Iso.refl _), whiskerNatLeft_unitSwapIso]


/-- `E₇` is the erase square of the idle letter in HoleFree's form. -/
theorem xcLS1_tw_B7_E₇_eq :
    xcLS1_tw_B7_E₇ Z₁ Z₂ W T =
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B))
          (unitSwapIso (xcLS1_tw_B7_ι₆ Z₁ Z₂ W T) (xcLS1_tw_B7_ι₇ Z₁ Z₂ W T) (𝟙 W ⊗ₘ assoc Z₁ Z₂ T))) _ ≪≫ α_ _ _ _) := by
  rw [xcLS1_tw_B7_E₇, assocNat_box (Iso.refl _) (Iso.refl _) (Iso.refl _), whiskerNatLeft_unitSwapIso]


/-- `sinkBottomPast F (U_W ⊗ a)` with `S₇` inside (HoleFree). -/
theorem xcLS1_tw_B7_sbp :
    sinkBottomPast F (𝟙 W ⊗ₘ assoc Z₁ Z₂ T) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (slotKappaInv y₁ y₂ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assocInv y₁ y₂ (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T)))
        (whiskerLeftIso _ (xcLS1_tSinkBr F (𝟙 W ⊗ₘ xcLS1_tw_B7_eR Z₁ Z₂ T) (xcLS1_tw_B7_ι₇ Z₁ Z₂ W T)).symm ≪≫
          (squarePaste (xcLS1_tw_B7_T₇ F Z₁ Z₂ W T) (xcLS1_tw_B7_E₇ Z₁ Z₂ W T)).symm ≪≫
          whiskerRightIso (xcLS1_tSinkBr F (𝟙 W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) (xcLS1_tw_B7_ι₆ Z₁ Z₂ W T)) _) ≪≫
      (α_ _ _ _).symm := by
  rw [xcLS1_tw_B7_T₇_eq, xcLS1_tw_B7_E₇_eq]
  exact xcLS1_t_holeFree_sq F (𝟙 W ⊗ₘ assoc Z₁ Z₂ T) (xcLS1_tw_B7_ι₆ Z₁ Z₂ W T) (xcLS1_tw_B7_ι₇ Z₁ Z₂ W T)

theorem xcLS1_tw_B7_c_eq (Z₁ Z₂ T : B) :
    (tensorIdLeft Z₁ Z₂ (𝟙 T) ≪≫ (tensorFun B).mapId (Z₁ ⊗ Z₂, T)) =
      xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T)) := by
  ext
  simp only [tensorIdLeft, xcLS1_tιTens, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  have e : (tensorFun B).map₂ (𝟙 (𝟙 Z₁) ×ₘ 𝟙 (𝟙 Z₂)) = 𝟙 ((tensorFun B).map (𝟙 Z₁ ×ₘ 𝟙 Z₂)) := by
    rw [← PrelaxFunctor.map₂_id]; rfl
  rw [e, Category.id_comp]

/-- The idle unit of the bundle station as the statement's `ιTens`-nest. -/
abbrev xcLS1_tw_B7_c : xcLS1_tw_B7_eY Z₁ Z₂ T ≅ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T) :=
  xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T))

/-- The a•-letter's pasted square (zam's `core_eq` form) at the rest `Y = (Z₁ ⊗ Z₂) ⊗ T`. -/
abbrev xcLS1_tw_B7_S₁ := squarePaste (assocInvNat F (𝟙 W) (𝟙 ((Z₁ ⊗ Z₂) ⊗ T))) (xcLS1_tw_E₁core W ((Z₁ ⊗ Z₂) ⊗ T))

/-- The idle-unit conversion on the `(y₁ y₂) ⊗ W` side: `h'_e ≅ h'`. -/
abbrev xcLS1_tw_B7_cL :
    ((F ⊗ₘ 𝟙 W) ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) ≫ (xcLS1_tw_B7_ℓ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) ≅
      ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T)) ≫ (xcLS1_tw_B7_ℓ W ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T)) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (F ⊗ₘ 𝟙 W)) (xcLS1_tw_B7_c Z₁ Z₂ T))) _ ≪≫
    whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (xcLS1_tw_B7_ℓ W)) (xcLS1_tw_B7_c Z₁ Z₂ T)))

/-- The idle-unit conversion on the `(y₁ y₂) ⊗ (W ⊗ Y)` side: `h ≅ h_e`. -/
abbrev xcLS1_tw_B7_cR :
    (F ⊗ₘ (𝟙 W ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T))) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T))) ≫ lunit (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T))) ≅
      (F ⊗ₘ (𝟙 W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T)) ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T)) ≫ lunit (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T))) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F)
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (xcLS1_tw_B7_c Z₁ Z₂ T))))).symm _ ≪≫
    whiskerLeftIso _ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B)))
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (xcLS1_tw_B7_c Z₁ Z₂ T))))).symm _)

/-- `E₆` at the idle rest `U_Y` (`xcLS1_tw_B7_E₆` with `e_Y := U_Y`). -/
abbrev xcLS1_tw_B7_E₆₀ :=
  ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) (𝟙 ((Z₁ ⊗ Z₂) ⊗ T)) ≪≫
    whiskerLeftIso _ (leftTwoUnitor W ((Z₁ ⊗ Z₂) ⊗ T)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 W) (𝟙 ((Z₁ ⊗ Z₂) ⊗ T))) _ ≪≫ α_ _ _ _

/-- `E₆` at the idle rest `e_Y` is `E₆₀` conjugated by the idle unit on its two legs. -/
theorem xcLS1_tw_B7_E₆_idle :
    xcLS1_tw_B7_E₆ Z₁ Z₂ W T =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (xcLS1_tw_B7_ℓ W)) (xcLS1_tw_B7_c Z₁ Z₂ T))) (𝟙 _) ≪≫
        xcLS1_tw_B7_E₆₀ Z₁ Z₂ W T ≪≫
        whiskerLeftIso (assoc (unitObj B) W ((Z₁ ⊗ Z₂) ⊗ T))
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B)))
            ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (xcLS1_tw_B7_c Z₁ Z₂ T))))).symm (lunit (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T)))) := by
  simp only [xcLS1_tw_B7_E₆, xcLS1_tw_B7_E₆₀]
  rw [xcLS1_tw_B7_assocNat_idle (𝟙 (unitObj B)) (𝟙 W) (xcLS1_tw_B7_c Z₁ Z₂ T),
    xcLS1_tw_B7_eraseTensR_idle (xcLS1_tw_B7_c Z₁ Z₂ T) (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W)]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight]
  rw [rightUnitor_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.id_comp, associator_naturality_middle]

/-- **(I-a) The idle unit leaves the pasted square.** Source: `xcLS1_tw_B7_assocNat_idle`, `xcLS1_tw_B7_eraseTensR_idle` (this file),
`whisker_exchange`. Proof. `T₆ = assocNat F U_W e_Y` and the two `assocNat`s and the `eraseTensR` inside `E₆` are their `U_Y`-versions
conjugated by `c` on both legs (the two idle lemmas, `rw` at the `Iso` level before `ext`). Inside `squarePaste` (`α ≪≫ a ◁ E₆ ≪≫ α⁻¹ ≪≫
T₆ ▷ b' ≪≫ α`), the `c⁻¹ ▷ (L_W ⊗ U_Y)` leaving `eraseTensR` and the `c ▷ a` entering `assocNat U_I U_W` meet across `_ ◁ leftTwoUnitor` and
`α⁻¹` and cancel (`whisker_exchange`, `Iso.inv_hom_id`); the front `c` of `eraseTensR` (under `a ◁`) and the front `c ▷ a` of `T₆` (under
`▷ b'`, moved to the front by `whisker_exchange` past `a ◁ E₆`) are `cL ▷ U`; the back `a ◁ c⁻¹` of `assocNat U_I U_W` (under `a ◁`, moved
past `T₆ ▷ b'` by `whisker_exchange`) and the back `a ◁ c⁻¹` of `T₆` are `assoc ◁ cR`. -/
theorem xcLS1_tw_B7_mate_idle :
    squarePaste (xcLS1_tw_B7_T₆ F Z₁ Z₂ W T) (xcLS1_tw_B7_E₆ Z₁ Z₂ W T) =
      whiskerRightIso (xcLS1_tw_B7_cL F Z₁ Z₂ W T) (𝟙 _) ≪≫
        squarePaste (assocNat F (𝟙 W) (𝟙 ((Z₁ ⊗ Z₂) ⊗ T))) (xcLS1_tw_B7_E₆₀ Z₁ Z₂ W T) ≪≫
        whiskerLeftIso (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T)) (xcLS1_tw_B7_cR F Z₁ Z₂ W T) := by
  simp only [xcLS1_tw_B7_T₆]
  rw [xcLS1_tw_B7_assocNat_idle F (𝟙 W) (xcLS1_tw_B7_c Z₁ Z₂ T), xcLS1_tw_B7_E₆_idle, xcLS1_tw_B7_squarePaste_conj]

/-- `E₆₀⁻¹` is the pasting (`compNat`) of `a_{(U_I,U_W,U_Y)}⁻¹` with `leftTwoUnitor⁻¹` (right unitor appended), followed by `eraseTensR⁻¹`
on the strand (`rightUnitor_inv_naturality`, `rightUnitor_comp_inv`). -/
theorem xcLS1_tw_B7_E₆₀_symm_eq :
    (xcLS1_tw_B7_E₆₀ Z₁ Z₂ W T).symm =
      compNat (assocNat (𝟙 (unitObj B)) (𝟙 W) (𝟙 ((Z₁ ⊗ Z₂) ⊗ T))).symm
          ((leftTwoUnitor W ((Z₁ ⊗ Z₂) ⊗ T)).symm ≪≫ (ρ_ (lunit W ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T))).symm) ≪≫
        whiskerRightIso (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) (𝟙 ((Z₁ ⊗ Z₂) ⊗ T))).symm
          (𝟙 (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T))) := by
  ext
  simp only [xcLS1_tw_B7_E₆₀, compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  rw [rightUnitor_inv_naturality, rightUnitor_comp_inv]
  simp only [Category.assoc, whiskerLeft_comp]

/-- **`E₁core` is the vertical mate of `E₆₀`** along the counit of `a_{I,W,Y}` (the erase squares of the `a•`-letter and of the
`a`-letter at `U_Y`). Source: `Word.eraseTriL`'s definition (`λ⁻¹ ≪≫ (assocCounit I W Y)⁻¹ ▷ _ ≪≫ α ≪≫ _ ◁ (leftTwoUnitor W Y)⁻¹`),
`xcLS1_tw_B7_assocInvNat_symm_eq_vmate` at `(U_I, U_W, U_Y)`, `xcLS1_tw_B7_unmate`, `eq_vmate_of_whiskerLeft`, `vmate_hom`,
`assoc_left_triangle I W Y`. PROVED by route (B) below (`xcLS1_tw_B7_E₆₀_symm_eq`, `vmate_trans_whiskerRightIso`, `vmate_compNat`,
`xcLS1_tw_B7_assocInvNat_symm_eq_vmate`, `xcLS1_tw_B7_eraseTriL_symm_eq_vmate`, then `rightUnitor_comp_inv`). Two routes were proposed. (A) Direct: `eq_vmate_of_whiskerLeft _ (assocUnit I W Y) hT`; unfold `E₁core`, `E₆₀`, `eraseTriL`,
write `(assocInvNat U_I U_W U_Y).inv` by the mate lemma and `vmate_hom`: the hypothesis is `a ◁ [a• ◁ eraseTensR ; (B ◁ η ; (a• ◁ assocNat) ▷ a• ;
ε ▷ _) ; M ◁ (a• ◁ leftTwoUnitor ; α⁻¹ ; ε ▷ λ ; λ) ; ρ⁻¹] = α⁻¹ ≫ η⁻¹ ▷ _ ≫ λ ≫ ρ⁻¹ ≫ _ ◁ (λ_ 𝟙)⁻¹ ≫ α⁻¹ ≫ [ρ ; eraseTensR ; B ◁ leftTwoUnitor ;
α⁻¹ ; assocNat ▷ λ ; α] ▷ 𝟙 ≫ α` (atoms `eraseTensR`, `leftTwoUnitor`, `assocNat U_I U_W U_Y` once on each side; `η`, `ε`, `ε` on the left,
`η⁻¹` on the right): `whisker_exchange` to bring `η` next to the first `ε` around `assocNat`, the left triangle twice, coherence.
(B) Through the un-mating lemma: `E₆₀ = ρ ≪≫ λ⁻¹ ≪≫ assocUnit ▷ _ ≪≫ α ≪≫ a ◁ (E₁core.symm ≪≫ ρ)` (`E₆₀` is the un-mate of `E₁core`; the
same atoms), then `xcLS1_tw_B7_unmate` for `n := E₆₀.symm` and the injectivity of `a ◁ _` (`Bicategory.leftCancel_whiskerLeft` or
`vmate_injective`). Alternatively decompose `E₆₀.symm` as `compNat (assocNat U_I U_W U_Y).symm (leftTwoUnitor.symm ≪≫ ρ⁻¹)` followed by
`eraseTensR.symm ▷ 𝟙` and use `vmate_compNat`, `eraseTriL.symm = vmate ε (λ_ 𝟙).symm (leftTwoUnitor.symm ≪≫ ρ⁻¹)` (by `ext; simp [vmate_hom,
Word.eraseTriL]; bicategory`) and the `vmate_*_whiskerLeftIso/whiskerRightIso` lemmas. -/
theorem xcLS1_tw_B7_E₁core_symm_eq_vmate :
    (xcLS1_tw_E₁core W ((Z₁ ⊗ Z₂) ⊗ T)).symm =
      vmate (assocCounit (unitObj B) W ((Z₁ ⊗ Z₂) ⊗ T)) (λ_ (𝟙 (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T)))).symm
        (xcLS1_tw_B7_E₆₀ Z₁ Z₂ W T).symm := by
  rw [xcLS1_tw_B7_E₆₀_symm_eq, vmate_trans_whiskerRightIso,
    vmate_compNat _ _ (assocUnit (unitObj B) W ((Z₁ ⊗ Z₂) ⊗ T)) (assocCounit (unitObj B) W ((Z₁ ⊗ Z₂) ⊗ T))
      ((assocEquiv B).app (unitObj B, W, (Z₁ ⊗ Z₂) ⊗ T)).left_triangle_hom,
    ← xcLS1_tw_B7_assocInvNat_symm_eq_vmate, ← xcLS1_tw_B7_eraseTriL_symm_eq_vmate, Iso.symm_symm_eq]
  ext
  simp only [xcLS1_tw_E₁core, compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
  rw [rightUnitor_comp_inv]

/-- **(I-b) The mate at `U_Y`.** The pasted square of `assocNat F U_W U_Y` with the erase square `E₆₀` is the pasted square `S₁` of
`assocInvNat F U_W U_Y` with `E₁core` (zam's `core_eq` form), inverted and carried across `assoc ⊣ assocInv` by `assocUnit`.
Source: the vertical-mate calculus (`Cattrace.Bicategory.VerticalMate`: `vmate`, `vmate_compNat`, `eq_vmate_of_whiskerLeft`,
`vmate_inv`), `squarePaste_eq_compNat_symm` (Unnest), `xcLS1_tw_B7_assocInvNat_symm_eq_vmate` (this file), `Word.eraseTriL`'s
definition (`λ⁻¹ ≪≫ (assocCounit I W Y)⁻¹ ▷ _ ≪≫ α ≪≫ _ ◁ (leftTwoUnitor W Y)⁻¹`), `assoc_left_triangle`.
Proof plan. (1) `squarePaste A E₆₀ = (compNat A.symm E₆₀.symm).symm` and `S₁ = (compNat A*.symm E₁.symm).symm`
(`squarePaste_eq_compNat_symm`), `A* := assocInvNat F U_W U_Y`, `E₁ := xcLS1_tw_E₁core W Y`. (2) `A*.symm = vmate (assocCounit (y₁⊗y₂) W Y)
(assocUnit I W Y) A.symm` (`xcLS1_tw_B7_assocInvNat_symm_eq_vmate`). (3) `E₁.symm = vmate (assocCounit I W Y) (λ_ (𝟙 _)).symm E₆₀.symm`
— the one new identification: by `eq_vmate_of_whiskerLeft _ (assocUnit I W Y) (left triangle)` its hypothesis is an equation between
`assoc I W Y ◁ E₁.symm.hom` (unfold `E₁core`, `eraseTriL`; `assocInvNat U_I U_W U_Y` by `assocInvNat_inv_eq` or by (2) at `(U_I, U_W, U_Y)`)
and the `vmate` formula on `E₆₀` (`eraseTensR`, `leftTwoUnitor`, `assocNat U_I U_W U_Y`): the atoms match one to one and the rest is the
left triangle of `a_{I,W,Y}` plus coherence. (4) `vmate_compNat` with `η₁ := assocUnit I W Y`, `ε₁ := assocCounit I W Y`,
`hT := assoc_left_triangle I W Y` turns `compNat A*.symm E₁.symm` into `vmate (assocCounit (y₁⊗y₂) W Y) (λ_ (𝟙 _)).symm (compNat A.symm
E₆₀.symm)`, so `S₁.symm = vmate ε η (squarePaste A E₆₀).symm`. (5) The statement is then the un-mating identity for `n := (squarePaste A E₆₀).symm
: assoc ≫ Y₀ ≅ X₀ ≫ 𝟙`: `n.symm = ρ ≪≫ λ⁻¹ ≪≫ assocUnit ▷ X₀ ≪≫ α ≪≫ assoc ◁ (vmate ε (λ_ 𝟙).symm n ≪≫ ρ)`, from `vmate_hom`, the left
triangle `assoc_left_triangle (y₁⊗y₂) W Y` and coherence (`bicategory` after the one `whisker_exchange`). -/
theorem xcLS1_tw_B7_mate₀ :
    squarePaste (assocNat F (𝟙 W) (𝟙 ((Z₁ ⊗ Z₂) ⊗ T))) (xcLS1_tw_B7_E₆₀ Z₁ Z₂ W T) =
      ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (assocUnit (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T)) ((xcLS1_tw_B7_S₁ F Z₁ Z₂ W T).symm ≪≫ ρ_ _) := by
  have hS : (xcLS1_tw_B7_S₁ F Z₁ Z₂ W T).symm =
      vmate (assocCounit (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T)) (λ_ (𝟙 (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T)))).symm
        (squarePaste (assocNat F (𝟙 W) (𝟙 ((Z₁ ⊗ Z₂) ⊗ T))) (xcLS1_tw_B7_E₆₀ Z₁ Z₂ W T)).symm := by
    rw [xcLS1_tw_B7_S₁, squarePaste_eq_compNat_symm, squarePaste_eq_compNat_symm, Iso.symm_symm_eq, Iso.symm_symm_eq,
      xcLS1_tw_B7_assocInvNat_symm_eq_vmate, xcLS1_tw_B7_E₁core_symm_eq_vmate,
      ← vmate_compNat _ _ (assocUnit (unitObj B) W ((Z₁ ⊗ Z₂) ⊗ T)) (assocCounit (unitObj B) W ((Z₁ ⊗ Z₂) ⊗ T))
        (((assocEquiv B).app (unitObj B, W, (Z₁ ⊗ Z₂) ⊗ T)).left_triangle_hom)]
  have h := xcLS1_tw_B7_unmate (assocCounit (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T)) (assocUnit (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T))
    (assoc_left_triangle _ _ _) (squarePaste (assocNat F (𝟙 W) (𝟙 ((Z₁ ⊗ Z₂) ⊗ T))) (xcLS1_tw_B7_E₆₀ Z₁ Z₂ W T)).symm
  rw [Iso.symm_symm_eq] at h
  rw [h, hS]

set_option maxHeartbeats 4000000 in
/-- **Lemma I (the mate), from (I-a) and (I-b):** the naturality of `ρ`, `λ`, `assocUnit ▷ _` and `α` moves `cL` inside. -/
theorem xcLS1_tw_B7_mate :
    squarePaste (xcLS1_tw_B7_T₆ F Z₁ Z₂ W T) (xcLS1_tw_B7_E₆ Z₁ Z₂ W T) =
      ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (assocUnit (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T))
        (whiskerLeftIso _ (xcLS1_tw_B7_cL F Z₁ Z₂ W T) ≪≫ (xcLS1_tw_B7_S₁ F Z₁ Z₂ W T).symm ≪≫ ρ_ _ ≪≫ xcLS1_tw_B7_cR F Z₁ Z₂ W T) := by
  rw [xcLS1_tw_B7_mate_idle, xcLS1_tw_B7_mate₀]
  generalize xcLS1_tw_B7_cL F Z₁ Z₂ W T = cL'
  generalize xcLS1_tw_B7_cR F Z₁ Z₂ W T = cR'
  generalize xcLS1_tw_B7_S₁ F Z₁ Z₂ W T = S'
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  rw [rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]

end B7
end
end TwoDualizableData
end Cattrace
