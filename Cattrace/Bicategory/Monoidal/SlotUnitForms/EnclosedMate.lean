import Cattrace.Bicategory.Monoidal.SlotUnitForms.EnclosedCore

/-! # The enclosed slide: the mate identity of a letter at the rest `T`

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the part `EnclosedCore`). The explicit forms of the
bookkeeping cells of the enclosed slide (`enclosedSlideOverTRebr_eq`, `enclosedCancel_eq`), the generic letter-block
identity at a rest `U` (`letterBlock`), the compatibility of the block interchange with a counit of the rest
(`blockInterchange_mate_counit`), and the mate identity `LetterMate` of a letter at the rest `T`: G4's forward move of
the pair letter across `a₃` equals, under `enclosedCancel`, the letter lemma's nest pass backwards across `nest_T`. It
holds for the box letter (`letterMate_box`) and for the opened letter `slotEvents` (`letterMate_slotEvents`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

noncomputable section

section Mate

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The bookkeeping of `enclosedSlideOverT` is a composite of associators (`rebr_eq_cell` at the formal rebracketing
cell: three `compAssoc` backwards, one forwards). -/
theorem enclosedSlideOverTRebr_eq (x y₁ y₂ w Z T : B) :
    enclosedSlideOverTRebr x y₁ y₂ w Z T =
      (α_ ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w (Z ⊗ T)) ≫ assocInv y₁ (y₂ ⊗ w) (Z ⊗ T))) ≫
            assocInv x (y₁ ⊗ (y₂ ⊗ w)) (Z ⊗ T))
          (assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z T ≫ (braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z ⊗ₘ 𝟙 T) ≫
            assoc Z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T)
          (𝟙 Z ⊗ₘ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫
            (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))))).symm ≪≫
        whiskerRightIso (α_ ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w (Z ⊗ T)) ≫ assocInv y₁ (y₂ ⊗ w) (Z ⊗ T))) ≫
            assocInv x (y₁ ⊗ (y₂ ⊗ w)) (Z ⊗ T))
          (assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z T)
          ((braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z ⊗ₘ 𝟙 T) ≫ assoc Z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T)).symm
          (𝟙 Z ⊗ₘ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫
            (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))))) ≪≫
        whiskerRightIso (α_ (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w (Z ⊗ T)) ≫ assocInv y₁ (y₂ ⊗ w) (Z ⊗ T))) ≫
            assocInv x (y₁ ⊗ (y₂ ⊗ w)) (Z ⊗ T)) ≫ assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z T)
          (braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z ⊗ₘ 𝟙 T) (assoc Z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T)).symm
          (𝟙 Z ⊗ₘ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫
            (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))))) ≪≫
        α_ ((((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w (Z ⊗ T)) ≫ assocInv y₁ (y₂ ⊗ w) (Z ⊗ T))) ≫
            assocInv x (y₁ ⊗ (y₂ ⊗ w)) (Z ⊗ T)) ≫ assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z T) ≫
            (braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) Z ⊗ₘ 𝟙 T))
          (assoc Z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T)
          (𝟙 Z ⊗ₘ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫
            (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))))) := by
  let oZT : Obj B := (Obj.atom Z).tensor (Obj.atom T)
  let oY : Obj B := (Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom w))
  let N := Word.whiskerL (Obj.atom x) ((Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom w) oZT)).comp
    (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom w)) oZT))
  let aI := Word.assocInv (Obj.atom x) oY oZT
  let aI' := Word.assocInv ((Obj.atom x).tensor oY) (Obj.atom Z) (Obj.atom T)
  let br := (Word.braid ((Obj.atom x).tensor oY) (Obj.atom Z)).whiskerR (Obj.atom T)
  let as := Word.assoc (Obj.atom Z) ((Obj.atom x).tensor oY) (Obj.atom T)
  let W := Word.whiskerL (Obj.atom Z) ((Word.assoc (Obj.atom x) oY (Obj.atom T)).comp (Word.whiskerL (Obj.atom x)
    ((Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom w)) (Obj.atom T)).comp
      (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom w) (Obj.atom T))))))
  have hc := rebr_eq_cell (Cell.trans (Cell.symm (Cell.compAssoc (N.comp aI) (aI'.comp (br.comp as)) W))
    (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc (N.comp aI) aI' (br.comp as))) W)
      (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc ((N.comp aI).comp aI') br as)) W)
        (Cell.compAssoc (((N.comp aI).comp aI').comp br) as W)))) rfl
  simp only [Cell.eval, Word.eval, Obj.eval, Iso.trans_assoc] at hc
  exact hc

/-- **Opening a letter and passing it to the pair level**: the unfuse `slotSinkFuse⁻¹` of `K ⊙ F` at the rest `U`, the
unnest `υ'` of the letter and the unnest pass `unnestPass υ'` reduce to the tensorator `(K ⊙ F) ⊗ U_U ≅ (K ⊗ U_U) ⊙ (F ⊗ U_U)`
(the unnest cancels, the unit `η_a` of the fuse against the unit of the pass). -/
theorem slotSinkFuse_symm_unnestPass {x w U : B} {K : x ⊗ w ⟶ x ⊗ w} {Kn : x ⊗ (w ⊗ U) ⟶ x ⊗ (w ⊗ U)}
    (υ' : assocInv x w U ≫ (K ⊗ₘ 𝟙 U) ≫ assoc x w U ≅ Kn) (F : x ⊗ w ⟶ unitObj B) :
    (slotSinkFuse K F U).symm ≪≫ whiskerRightIso υ' (assocInv x w U ≫ (F ⊗ₘ 𝟙 U) ≫ lunit U) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (unnestPass υ') ((F ⊗ₘ 𝟙 U) ≫ lunit U) ≪≫ α_ _ _ _ =
      whiskerLeftIso (assocInv x w U) (whiskerRightIso (tensorRightComp K F U).symm (lunit U) ≪≫ α_ _ _ _) := by
  ext
  simp only [slotSinkFuse, unnestPass, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ assocInv x w U ◁ ((tensorRightComp K F U).inv ▷ lunit U) ⊗≫
          (assocInv x w U ≫ (K ⊗ₘ 𝟙 U)) ◁ ((assocUnit x w U).hom ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          ((υ'.hom ▷ assocInv x w U ≫ υ'.inv ▷ assocInv x w U) ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          (assocInv x w U ◁ ((K ⊗ₘ 𝟙 U) ◁ (assocUnit x w U).inv)) ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assocInv x w U ◁ ((tensorRightComp K F U).inv ▷ lunit U) ⊗≫
          ((assocInv x w U ◁ ((K ⊗ₘ 𝟙 U) ◁ (assocUnit x w U).hom)) ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U) ≫
            (assocInv x w U ◁ ((K ⊗ₘ 𝟙 U) ◁ (assocUnit x w U).inv)) ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫ 𝟙 _ := by
        simp only [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
        bicategory
    _ = _ := by
        simp only [← comp_whiskerRight, ← whiskerLeft_comp, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory

set_option maxHeartbeats 1000000 in
/-- **The letter block at the rest `U`** (G4's unfuse, unnest, carry and the nest pass of a letter, in the E1 form): for a
letter `L` with the carry `carry` past rest morphisms, the unnest `unnest`, and the letter lemma `hL` at `U`, the block
"unfuse `L w ⊙ F`, unnest, carry the nested letter past `E_6`, the enclosed block of `F`, the nest pass" equals the enclosed
block of `L w ⊙ F` followed by the prefix swap `prefixSwap (carry E₀) F` whiskered by `U_U`. -/
theorem letterBlock {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (F : x ⊗ w ⟶ unitObj B) (U : B)
    (L : (X : B) → (x ⊗ X ⟶ x ⊗ X))
    (carry : ∀ {X X' : B} (G : X ⟶ X'), (𝟙 x ⊗ₘ G) ≫ L X' ≅ L X ≫ (𝟙 x ⊗ₘ G))
    (unnest : ∀ (V U : B), assocInv x V U ≫ (L V ⊗ₘ 𝟙 U) ≫ assoc x V U ≅ L (V ⊗ U))
    (hL : (α_ _ _ _).symm ≪≫
        whiskerRightIso (carry (sinkAtF F₁ (w ⊗ U))) (assocInv x w U) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (L (y₁ ⊗ (y₂ ⊗ (w ⊗ U)))) (enclosedNest (x := x) (w := w) F₁ U) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso
          (compNat (carry ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)).symm
            (unnestPass (unnest (y₁ ⊗ (y₂ ⊗ w)) U)))
          ((𝟙 x ⊗ₘ sinkAtF F₁ w) ⊗ₘ 𝟙 U) ≪≫ α_ _ _ _ =
      whiskerLeftIso (𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ U)) (unnestPass (unnest w U)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (enclosedNest (x := x) (w := w) F₁ U) (L w ⊗ₘ 𝟙 U) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫
            assocInv x (y₁ ⊗ (y₂ ⊗ w)) U)
          (trComp₂₂ (carry (sinkAtF F₁ w)) U)) :
    whiskerLeftIso (𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ U))
        ((slotSinkFuse (L w) F U).symm ≪≫ whiskerRightIso (unnest w U) (sinkAtF F U)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (carry (sinkAtF F₁ (w ⊗ U))) (sinkAtF F U) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (L (y₁ ⊗ (y₂ ⊗ (w ⊗ U)))) (enclosedBlock F₁ F U) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso
        (compNat (carry ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)).symm
          (unnestPass (unnest (y₁ ⊗ (y₂ ⊗ w)) U)))
        ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 U) ≫ lunit U) ≪≫ α_ _ _ _ =
    enclosedBlock F₁ (L w ≫ F) U ≪≫
      whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫
          assocInv x (y₁ ⊗ (y₂ ⊗ w)) U)
        (whiskerRightIso (trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) U ≪≫
          (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) U).symm) (lunit U) ≪≫ α_ _ _ _) := by
  have hP : enclosedBlock F₁ (L w ≫ F) U ≪≫
      whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫
          assocInv x (y₁ ⊗ (y₂ ⊗ w)) U)
        (whiskerRightIso (trWhisk (prefixSwap (carry (sinkAtF F₁ w)) F) U ≪≫
          (tensorRightComp (L (y₁ ⊗ (y₂ ⊗ w))) ((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) U).symm) (lunit U) ≪≫ α_ _ _ _) =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (enclosedNest F₁ U) (((L w ≫ F) ⊗ₘ 𝟙 U) ≫ lunit U) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫
            assocInv x (y₁ ⊗ (y₂ ⊗ w)) U)
          ((α_ _ _ _).symm ≪≫
            whiskerRightIso
              (whiskerLeftIso ((𝟙 x ⊗ₘ sinkAtF F₁ w) ⊗ₘ 𝟙 U) (tensorRightComp (L w) F U).symm ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso (trComp₂₂ (carry (sinkAtF F₁ w)) U) (F ⊗ₘ 𝟙 U) ≪≫ α_ _ _ _ ≪≫
                whiskerLeftIso (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 U) (tensorRightComp (𝟙 x ⊗ₘ sinkAtF F₁ w) F U))
              (lunit U))) ≪≫
        whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫
          assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) (α_ _ _ _) := by
    rw [whiskerLeftIso_trans', ← Iso.trans_assoc, enclosedBlock_prefix F₁ (carry (sinkAtF F₁ w)) F U]
  rw [hP, enclosedBlock_eq_nest]
  have hO := congrArg Iso.hom (slotSinkFuse_symm_unnestPass (unnest w U) F)
  have hL' := congrArg Iso.hom hL
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hO hL'
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ U)) ◁ ((slotSinkFuse (L w) F U).inv ≫ (unnest w U).hom ▷ sinkAtF F U) ⊗≫
          (carry (sinkAtF F₁ (w ⊗ U))).hom ▷ sinkAtF F U ⊗≫
          L (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ◁ ((enclosedNest F₁ U).hom ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          ((L (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ≫
              ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U)) ◁
              ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 x ⊗ₘ sinkAtF F₁ w) F U).hom ▷ lunit U) ≫
            (compNat (carry ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)).symm
              (unnestPass (unnest (y₁ ⊗ (y₂ ⊗ w)) U))).hom ▷ ((((𝟙 x ⊗ₘ sinkAtF F₁ w) ≫ F) ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ U)) ◁ ((slotSinkFuse (L w) F U).inv ≫ (unnest w U).hom ▷ sinkAtF F U) ⊗≫
          (carry (sinkAtF F₁ (w ⊗ U))).hom ▷ sinkAtF F U ⊗≫
          L (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ◁ ((enclosedNest F₁ U).hom ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          ((compNat (carry ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)).symm
              (unnestPass (unnest (y₁ ⊗ (y₂ ⊗ w)) U))).hom ▷
              (((𝟙 x ⊗ₘ sinkAtF F₁ w) ⊗ₘ 𝟙 U) ≫ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ≫
            (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
                (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 U)) ◁
              ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 x ⊗ₘ sinkAtF F₁ w) F U).hom ▷ lunit U)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ U)) ◁ ((slotSinkFuse (L w) F U).inv ≫ (unnest w U).hom ▷ sinkAtF F U) ⊗≫
          ((α_ _ _ _).inv ≫ (carry (sinkAtF F₁ (w ⊗ U))).hom ▷ assocInv x w U ≫ (α_ _ _ _).hom ≫
            L (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ◁ (enclosedNest F₁ U).hom ≫ (α_ _ _ _).inv ≫
            (compNat (carry ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)).symm
              (unnestPass (unnest (y₁ ⊗ (y₂ ⊗ w)) U))).hom ▷ ((𝟙 x ⊗ₘ sinkAtF F₁ w) ⊗ₘ 𝟙 U) ≫
            (α_ _ _ _).hom) ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U) ⊗≫
          (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
              (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 U)) ◁
            ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 x ⊗ₘ sinkAtF F₁ w) F U).hom ▷ lunit U) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ U)) ◁ ((slotSinkFuse (L w) F U).inv ≫ (unnest w U).hom ▷ sinkAtF F U) ⊗≫
          ((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ U)) ◁ (unnestPass (unnest w U)).hom ≫ (α_ _ _ _).inv ≫
            (enclosedNest F₁ U).hom ▷ (L w ⊗ₘ 𝟙 U) ≫ (α_ _ _ _).hom ≫
            ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ◁
              (trComp₂₂ (carry (sinkAtF F₁ w)) U).hom) ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U) ⊗≫
          (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
              (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 U)) ◁
            ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 x ⊗ₘ sinkAtF F₁ w) F U).hom ▷ lunit U) ⊗≫ 𝟙 _ := by
        rw [hL']
    _ = 𝟙 _ ⊗≫ (𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ U)) ◁ ((slotSinkFuse (L w) F U).inv ≫ (unnest w U).hom ▷ sinkAtF F U ≫
            (α_ _ _ _).inv ≫ (unnestPass (unnest w U)).hom ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U) ≫ (α_ _ _ _).hom) ⊗≫
          (enclosedNest F₁ U).hom ▷ ((L w ⊗ₘ 𝟙 U) ≫ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ◁
            ((trComp₂₂ (carry (sinkAtF F₁ w)) U).hom ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
              (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 U)) ◁
            ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 x ⊗ₘ sinkAtF F₁ w) F U).hom ▷ lunit U) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ U)) ◁ (assocInv x w U ◁
            ((tensorRightComp (L w) F U).inv ▷ lunit U ≫ (α_ _ _ _).hom)) ⊗≫
          (enclosedNest F₁ U).hom ▷ ((L w ⊗ₘ 𝟙 U) ≫ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ◁
            ((trComp₂₂ (carry (sinkAtF F₁ w)) U).hom ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
              (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 U)) ◁
            ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 x ⊗ₘ sinkAtF F₁ w) F U).hom ▷ lunit U) ⊗≫ 𝟙 _ := by
        rw [hO]
    _ = 𝟙 _ ⊗≫ (((𝟙 x ⊗ₘ sinkAtF F₁ (w ⊗ U)) ≫ assocInv x w U) ◁
              ((tensorRightComp (L w) F U).inv ▷ lunit U ≫ (α_ _ _ _).hom) ≫
            (enclosedNest F₁ U).hom ▷ ((L w ⊗ₘ 𝟙 U) ≫ ((F ⊗ₘ 𝟙 U) ≫ lunit U))) ⊗≫
          ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ◁
            ((trComp₂₂ (carry (sinkAtF F₁ w)) U).hom ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
              (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 U)) ◁
            ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 x ⊗ₘ sinkAtF F₁ w) F U).hom ▷ lunit U) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((enclosedNest F₁ U).hom ▷ (((L w ≫ F) ⊗ₘ 𝟙 U) ≫ lunit U) ≫
            (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
              ((𝟙 x ⊗ₘ sinkAtF F₁ w) ⊗ₘ 𝟙 U)) ◁ ((tensorRightComp (L w) F U).inv ▷ lunit U ≫ (α_ _ _ _).hom)) ⊗≫
          ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ◁
            ((trComp₂₂ (carry (sinkAtF F₁ w)) U).hom ▷ ((F ⊗ₘ 𝟙 U) ≫ lunit U)) ⊗≫
          (((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
              (L (y₁ ⊗ (y₂ ⊗ w)) ⊗ₘ 𝟙 U)) ◁
            ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 x ⊗ₘ sinkAtF F₁ w) F U).hom ▷ lunit U) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- `enclosedCancel` (the counit `a₃ ⊙ nest_T ≅ U` of the re-nesting at the rest `T`) as explicit cells
(`rebr_eq_cell` at the formal cell: regroup, merge the two `U_x ⊗ −` whiskers, inside merge the two `U_{y₁} ⊗ −`
whiskers, cancel `a_{y₂,w,T} ⊙ a•`, `a_{y₁,y₂⊗w,T} ⊙ a•`, `a_{x,Y,T} ⊙ a•` by `assocUnit` backwards). -/
theorem enclosedCancel_eq (x y₁ y₂ w T : B) :
    enclosedCancel x y₁ y₂ w T =
      α_ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T) (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))
          ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫
        whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T)
          ((α_ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))
              (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)).symm ≪≫
            whiskerRightIso (tensorLeftComp x (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))
                ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫
            whiskerRightIso (tlWhisk x
                (α_ (assoc y₁ (y₂ ⊗ w) T) (𝟙 y₁ ⊗ₘ assoc y₂ w T)
                    ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T) ≪≫
                  whiskerLeftIso (assoc y₁ (y₂ ⊗ w) T)
                    ((α_ (𝟙 y₁ ⊗ₘ assoc y₂ w T) (𝟙 y₁ ⊗ₘ assocInv y₂ w T) (assocInv y₁ (y₂ ⊗ w) T)).symm ≪≫
                      whiskerRightIso (tensorLeftComp y₁ (assoc y₂ w T) (assocInv y₂ w T)) (assocInv y₁ (y₂ ⊗ w) T) ≪≫
                      whiskerRightIso (tlWhisk y₁ (assocUnit y₂ w T).symm) (assocInv y₁ (y₂ ⊗ w) T) ≪≫
                      whiskerRightIso ((tensorFun B).mapId (y₁, (y₂ ⊗ w) ⊗ T)) (assocInv y₁ (y₂ ⊗ w) T) ≪≫
                      λ_ (assocInv y₁ (y₂ ⊗ w) T)) ≪≫
                  (assocUnit y₁ (y₂ ⊗ w) T).symm))
              (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫
            whiskerRightIso ((tensorFun B).mapId (x, (y₁ ⊗ (y₂ ⊗ w)) ⊗ T)) (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫
            λ_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)) ≪≫
        (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).symm := by
  unfold enclosedCancel
  let oY : Obj B := (Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom w))
  let oYW : Obj B := (Obj.atom y₂).tensor (Obj.atom w)
  let A₁ := Word.assoc (Obj.atom x) oY (Obj.atom T)
  let A₂ := Word.assocInv (Obj.atom x) oY (Obj.atom T)
  let B₁ := Word.assoc (Obj.atom y₁) oYW (Obj.atom T)
  let B₂ := Word.assocInv (Obj.atom y₁) oYW (Obj.atom T)
  let C₁ := Word.assoc (Obj.atom y₂) (Obj.atom w) (Obj.atom T)
  let C₂ := Word.assocInv (Obj.atom y₂) (Obj.atom w) (Obj.atom T)
  let P := B₁.comp (Word.whiskerL (Obj.atom y₁) C₁)
  let Q := (Word.whiskerL (Obj.atom y₁) C₂).comp B₂
  let X := Word.whiskerL (Obj.atom x) P
  let Y := Word.whiskerL (Obj.atom x) Q
  have hc := rebr_eq_cell (Cell.trans (Cell.compAssoc A₁ X (Y.comp A₂))
    (Cell.trans (Cell.compL A₁ (Cell.trans (Cell.symm (Cell.compAssoc X Y A₂))
      (Cell.trans (Cell.compR (Cell.whiskerLComp (Obj.atom x) P Q) A₂)
        (Cell.trans (Cell.compR (Cell.whiskerL (Obj.atom x)
          (Cell.trans (Cell.compAssoc B₁ (Word.whiskerL (Obj.atom y₁) C₁) Q)
            (Cell.trans (Cell.compL B₁ (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom y₁) C₁)
                (Word.whiskerL (Obj.atom y₁) C₂) B₂))
              (Cell.trans (Cell.compR (Cell.whiskerLComp (Obj.atom y₁) C₁ C₂) B₂)
                (Cell.trans (Cell.compR (Cell.whiskerL (Obj.atom y₁)
                    (Cell.symm (Cell.assocUnit (Obj.atom y₂) (Obj.atom w) (Obj.atom T)))) B₂)
                  (Cell.trans (Cell.compR (Cell.whiskerLId (Obj.atom y₁) (oYW.tensor (Obj.atom T))) B₂)
                    (Cell.idComp B₂))))))
              (Cell.symm (Cell.assocUnit (Obj.atom y₁) oYW (Obj.atom T)))))) A₂)
          (Cell.trans (Cell.compR (Cell.whiskerLId (Obj.atom x) (oY.tensor (Obj.atom T))) A₂)
            (Cell.idComp A₂))))))
      (Cell.symm (Cell.assocUnit (Obj.atom x) oY (Obj.atom T))))) rfl
  simp only [Cell.eval, Word.eval, Obj.eval] at hc
  exact hc

/-- **The block interchange is compatible with a counit of the rest**: for `θ : g₁ ⊙ g₂ ≅ U_Y`, the interchange of `f` past
`g₁` then past `g₂` (`squarePaste`), followed by `U_X' ⊗ θ` closed by the unit constraint, is `U_X ⊗ θ` closed by the unit
constraint followed by the unitors (`blockInterchange_comp_right`, `blockInterchange_natural_right`,
`blockInterchange_id_right_hom`). -/
theorem blockInterchange_mate_counit {X X' Y Y' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y) (θ : g₁ ≫ g₂ ≅ 𝟙 Y) :
    ((tensorLeftComp X g₁ g₂).hom ≫ (tlWhisk X θ).hom ≫ ((tensorFun B).mapId (X, Y)).hom) ▷ (f ⊗ₘ 𝟙 Y) ≫
        (λ_ (f ⊗ₘ 𝟙 Y)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 Y)).inv =
      (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ ((tensorLeftComp X' g₁ g₂).hom ≫ (tlWhisk X' θ).hom ≫ ((tensorFun B).mapId (X', Y)).hom) := by
  have hc := congrArg Iso.hom (blockInterchange_comp_right f g₁ g₂)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hc
  have hn := blockInterchange_natural_right f θ.hom
  have hi := blockInterchange_id_right_hom f (Y := Y)
  rw [hi] at hn
  simp only [tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  have hsq : (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' g₁ g₂).hom =
      (tensorLeftComp X g₁ g₂).hom ▷ (f ⊗ₘ 𝟙 Y) ≫ (blockInterchange f (g₁ ≫ g₂)).hom := by
    rw [hc, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [← cancel_mono ((f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).inv)]
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  rw [show (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).hom ≫
      (f ⊗ₘ 𝟙 Y) ◁ ((tensorLeftComp X' g₁ g₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ.hom)) =
      (tensorLeftComp X g₁ g₂).hom ▷ (f ⊗ₘ 𝟙 Y) ≫ (blockInterchange f (g₁ ≫ g₂)).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ.hom) from by
    rw [whiskerLeft_comp, ← Category.assoc, hsq, Category.assoc]]
  rw [← hn]

/-- **The mate identity of a letter at the rest `T`** (statement shape): moving the letter `K' ⊗ U_T` of the pair forward
across `a₃ = a ⊙ (U_x ⊗ e'_r)` (G4's T-side: the `Y`-unnest `υ'` after the unit, then the carry `κ'` past `e'_r`) is, under
the counit `enclosedCancel`, the inverse of the nest pass `ν_T` backwards across `nest_T = (U_x ⊗ e_r) ⊙ a•` (the letter
lemma's form). -/
def LetterMate {x y₁ y₂ w T : B} (K' : x ⊗ (y₁ ⊗ (y₂ ⊗ w)) ⟶ x ⊗ (y₁ ⊗ (y₂ ⊗ w)))
    {LYT : x ⊗ ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T) ⟶ x ⊗ ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T)}
    {LnT : x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ T))) ⟶ x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ T)))}
    (υ' : assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (K' ⊗ₘ 𝟙 T) ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≅ LYT)
    (κ' : LYT ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≅
      (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ LnT)
    (κT : LnT ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≅
      (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ LYT) : Prop :=
  (ρ_ (K' ⊗ₘ 𝟙 T)).symm ≪≫ whiskerLeftIso (K' ⊗ₘ 𝟙 T) (enclosedCancel x y₁ y₂ w T).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso
        (compNat ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T)
            ((K' ⊗ₘ 𝟙 T) ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T) υ') κ')
        ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫
      α_ _ _ _ =
    (λ_ (K' ⊗ₘ 𝟙 T)).symm ≪≫ whiskerRightIso (enclosedCancel x y₁ y₂ w T).symm (K' ⊗ₘ 𝟙 T) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))))
        (compNat κT (unnestPass υ')).symm

/-- The inverse of a pasting of two squares. -/
theorem compNat_inv_hom {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    (compNat n₁ n₂).inv = (α_ _ _ _).hom ≫ t₁ ◁ n₂.inv ≫ (α_ _ _ _).inv ≫ n₁.inv ▷ s₂ ≫ (α_ _ _ _).hom := by
  simp [compNat]

/-- **The counit of the pair letters at the rest `T`**: `(U_x ⊗ e'_r) ⊙ (U_x ⊗ e_r) ≅ U` by merging the two
`U_x ⊗ −` whiskers, cancelling inside the two associator pairs (`assocUnit` backwards) and closing by the unit
constraint of `U_x ⊗ −`. `enclosedCancel` is this counit conjugated by `assocUnit` (`enclosedCancel_eq_counit`). -/
def enclosedCounit (x y₁ y₂ w T : B) : (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≅ 𝟙 (x ⊗ ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T)) :=
  tensorLeftComp x (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)) ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T) ≪≫ tlWhisk x (α_ (assoc y₁ (y₂ ⊗ w) T) (𝟙 y₁ ⊗ₘ assoc y₂ w T) ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T) ≪≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ w) T)
          ((α_ (𝟙 y₁ ⊗ₘ assoc y₂ w T) (𝟙 y₁ ⊗ₘ assocInv y₂ w T) (assocInv y₁ (y₂ ⊗ w) T)).symm ≪≫
            whiskerRightIso (tensorLeftComp y₁ (assoc y₂ w T) (assocInv y₂ w T)) (assocInv y₁ (y₂ ⊗ w) T) ≪≫
            whiskerRightIso (tlWhisk y₁ (assocUnit y₂ w T).symm) (assocInv y₁ (y₂ ⊗ w) T) ≪≫
            whiskerRightIso ((tensorFun B).mapId (y₁, (y₂ ⊗ w) ⊗ T)) (assocInv y₁ (y₂ ⊗ w) T) ≪≫
            λ_ (assocInv y₁ (y₂ ⊗ w) T)) ≪≫
        (assocUnit y₁ (y₂ ⊗ w) T).symm) ≪≫ (tensorFun B).mapId (x, (y₁ ⊗ (y₂ ⊗ w)) ⊗ T)

/-- `enclosedCancel_eq` through `enclosedCounit`. -/
theorem enclosedCancel_eq_counit (x y₁ y₂ w T : B) :
    enclosedCancel x y₁ y₂ w T =
      α_ _ _ _ ≪≫ whiskerLeftIso (assoc x (y₁ ⊗ (y₂ ⊗ w)) T)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (enclosedCounit x y₁ y₂ w T) (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≪≫ λ_ _) ≪≫ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).symm := by
  rw [enclosedCancel_eq]
  ext
  simp only [enclosedCounit, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]

/-- **The mate hypothesis of a letter at the rest `T`**: for a letter `L_{Y⊗T}`, `L_{Yn T}` with carries `κ'` past
`U_x ⊗ e'_r` and `κT` past `U_x ⊗ e_r`, inserting `enclosedCounit⁻¹` on the left of `L_{Y⊗T}` and crossing
`U_x ⊗ e_r` backwards (`κT⁻¹`) equals inserting it on the right and crossing `U_x ⊗ e'_r` forwards (`κ'`). It holds for
the box letter by `blockInterchange_mate_counit` (`mateHyp_box`) and is stable under conjugating the letter by
isomorphisms (`mateHyp_conj`). -/
def MateHyp {x y₁ y₂ w T : B} {LYT : x ⊗ ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T) ⟶ x ⊗ ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T)}
    {LnT : x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ T))) ⟶ x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ T)))}
    (κ' : LYT ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≅ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ LnT) (κT : LnT ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≅ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ LYT) : Prop :=
  (λ_ LYT).inv ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ LYT ≫ (α_ _ _ _).hom ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ κT.inv =
    (ρ_ LYT).inv ≫ LYT ◁ (enclosedCounit x y₁ y₂ w T).inv ≫ (α_ _ _ _).inv ≫ κ'.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ (α_ _ _ _).hom

set_option maxHeartbeats 1000000 in
/-- **The mate identity from the mate hypothesis**: both sides of `LetterMate` are the unit insertions `assocUnit`
(left and right of `K' ⊗ U_T`), `enclosedCounit⁻¹`, the unnest `υ'` and one carry; the two orders agree by
`whisker_exchange` and `MateHyp`. -/
theorem letterMate_of_mateHyp {x y₁ y₂ w T : B} (K' : x ⊗ (y₁ ⊗ (y₂ ⊗ w)) ⟶ x ⊗ (y₁ ⊗ (y₂ ⊗ w)))
    {LYT : x ⊗ ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T) ⟶ x ⊗ ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T)}
    {LnT : x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ T))) ⟶ x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ T)))}
    (υ' : assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (K' ⊗ₘ 𝟙 T) ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≅ LYT)
    (κ' : LYT ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≅ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ LnT) (κT : LnT ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≅ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ LYT) (hM : MateHyp κ' κT) :
    LetterMate K' υ' κ' κT := by
  unfold MateHyp at hM
  unfold LetterMate
  rw [enclosedCancel_eq_counit]
  ext
  simp only [unnestPass, compNat_hom, compNat_inv_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫
          (𝟙 _ ◁ ((K' ⊗ₘ 𝟙 T) ◁ ((assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ ((λ_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)).inv ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T))) ≫ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ▷ ((K' ⊗ₘ 𝟙 T) ≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (((𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)))) ⊗≫
          assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ υ'.hom ▷ (((𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ⊗≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ κ'.hom ▷ ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ▷ ((K' ⊗ₘ 𝟙 T) ≫ 𝟙 _) ≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ◁ ((K' ⊗ₘ 𝟙 T) ◁ ((assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ ((λ_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)).inv ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)))) ⊗≫
          assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ υ'.hom ▷ (((𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ⊗≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ κ'.hom ▷ ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ((K' ⊗ₘ 𝟙 T) ◁ ((assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ ((λ_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)).inv ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)))]
    _ = 𝟙 _ ⊗≫ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ▷ (K' ⊗ₘ 𝟙 T) ⊗≫ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (K' ⊗ₘ 𝟙 T)) ◁ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ⊗≫
          ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ ((K' ⊗ₘ 𝟙 T) ≫ assoc x (y₁ ⊗ (y₂ ⊗ w)) T))) ◁ ((λ_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)).inv ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≫
            (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ υ'.hom) ▷ (((𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)) ⊗≫
          assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ κ'.hom ▷ ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ▷ (K' ⊗ₘ 𝟙 T) ⊗≫ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (K' ⊗ₘ 𝟙 T)) ◁ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ⊗≫
          ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ υ'.hom) ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ LYT) ◁ ((λ_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)).inv ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)) ⊗≫
          assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ κ'.hom ▷ ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ υ'.hom) ((λ_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)).inv ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)]
    _ = 𝟙 _ ⊗≫ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ▷ (K' ⊗ₘ 𝟙 T) ⊗≫ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (K' ⊗ₘ 𝟙 T)) ◁ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ υ'.hom) ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ⊗≫
          assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ (((ρ_ LYT).inv ≫ LYT ◁ (enclosedCounit x y₁ y₂ w T).inv ≫ (α_ LYT (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))).inv ≫ κ'.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫
            (α_ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) LnT (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))).hom) ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ▷ (K' ⊗ₘ 𝟙 T) ⊗≫ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (K' ⊗ₘ 𝟙 T)) ◁ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ⊗≫ (assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ υ'.hom) ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ⊗≫
          assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ (((λ_ LYT).inv ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ LYT ≫ (α_ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) LYT).hom ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ κT.inv) ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ⊗≫ 𝟙 _ := by
        rw [← hM]
    _ = 𝟙 _ ⊗≫ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ▷ (K' ⊗ₘ 𝟙 T) ⊗≫
          assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ (𝟙 _ ◁ ((assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (K' ⊗ₘ 𝟙 T)) ◁ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ≫ (α_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (K' ⊗ₘ 𝟙 T)) (assoc x (y₁ ⊗ (y₂ ⊗ w)) T) (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)).inv ≫ (α_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) (K' ⊗ₘ 𝟙 T) (assoc x (y₁ ⊗ (y₂ ⊗ w)) T)).hom ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ υ'.hom ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ (LYT ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)) ⊗≫
          assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ ((𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ κT.inv) ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ▷ (K' ⊗ₘ 𝟙 T) ⊗≫
          assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ ((enclosedCounit x y₁ y₂ w T).inv ▷ ((assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (K' ⊗ₘ 𝟙 T)) ≫ 𝟙 _) ≫ ((𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ◁ ((assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (K' ⊗ₘ 𝟙 T)) ◁ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ≫ (α_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (K' ⊗ₘ 𝟙 T)) (assoc x (y₁ ⊗ (y₂ ⊗ w)) T) (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)).inv ≫ (α_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) (K' ⊗ₘ 𝟙 T) (assoc x (y₁ ⊗ (y₂ ⊗ w)) T)).hom ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ υ'.hom ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)) ⊗≫
          assoc x (y₁ ⊗ (y₂ ⊗ w)) T ◁ ((𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ κT.inv) ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (enclosedCounit x y₁ y₂ w T).inv ((assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (K' ⊗ₘ 𝟙 T)) ◁ (assocUnit x (y₁ ⊗ (y₂ ⊗ w)) T).hom ≫ (α_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (K' ⊗ₘ 𝟙 T)) (assoc x (y₁ ⊗ (y₂ ⊗ w)) T) (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)).inv ≫ (α_ (assocInv x (y₁ ⊗ (y₂ ⊗ w)) T) (K' ⊗ₘ 𝟙 T) (assoc x (y₁ ⊗ (y₂ ⊗ w)) T)).hom ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T ≫ υ'.hom ▷ assocInv x (y₁ ⊗ (y₂ ⊗ w)) T)]
    _ = _ := by
        bicategory

/-- **The mate hypothesis for the box letter** `P ⊗ U_Y`: `blockInterchange_mate_counit` at the counit `enclosedCounit`. -/
theorem mateHyp_box {x y₁ y₂ w T : B} (P : x ⟶ x) :
    MateHyp (T := T) (blockInterchange P (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).symm (blockInterchange P ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)).symm := by
  unfold MateHyp
  simp only [Iso.symm_hom, Iso.symm_inv]
  have h := blockInterchange_mate_counit P (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)) ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T) (α_ (assoc y₁ (y₂ ⊗ w) T) (𝟙 y₁ ⊗ₘ assoc y₂ w T) ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T) ≪≫
        whiskerLeftIso (assoc y₁ (y₂ ⊗ w) T)
          ((α_ (𝟙 y₁ ⊗ₘ assoc y₂ w T) (𝟙 y₁ ⊗ₘ assocInv y₂ w T) (assocInv y₁ (y₂ ⊗ w) T)).symm ≪≫
            whiskerRightIso (tensorLeftComp y₁ (assoc y₂ w T) (assocInv y₂ w T)) (assocInv y₁ (y₂ ⊗ w) T) ≪≫
            whiskerRightIso (tlWhisk y₁ (assocUnit y₂ w T).symm) (assocInv y₁ (y₂ ⊗ w) T) ≪≫
            whiskerRightIso ((tensorFun B).mapId (y₁, (y₂ ⊗ w) ⊗ T)) (assocInv y₁ (y₂ ⊗ w) T) ≪≫
            λ_ (assocInv y₁ (y₂ ⊗ w) T)) ≪≫
        (assocUnit y₁ (y₂ ⊗ w) T).symm)
  rw [squarePaste_hom] at h
  simp only [Category.assoc] at h
  rw [← cancel_mono ((α_ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ (w ⊗ T)))) (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))).inv ≫ (blockInterchange P (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ (α_ (P ⊗ₘ 𝟙 ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T)) (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))).hom ≫
    (P ⊗ₘ 𝟙 ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T)) ◁ (enclosedCounit x y₁ y₂ w T).hom)]
  simp only [enclosedCounit, Iso.trans_hom, Category.assoc]
  rw [← h]
  simp only [Iso.trans_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom,
    Category.comp_id]

/-- **The mate hypothesis is stable under conjugating the letter** by `φ : P_{Y⊗T} ≅ L_{Y⊗T}`,
`ψ : P_{Yn T} ≅ L_{Yn T}` (two `whisker_exchange`s of `enclosedCounit⁻¹` with `φ⁻¹`). -/
theorem mateHyp_conj {x y₁ y₂ w T : B} {PT LYT : x ⊗ ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T) ⟶ x ⊗ ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T)}
    {Pn LnT : x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ T))) ⟶ x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ T)))}
    {κ' : PT ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≅ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ Pn} {κT : Pn ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≅ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ PT} (h : MateHyp κ' κT) (φ : PT ≅ LYT) (ψ : Pn ≅ LnT) :
    MateHyp (whiskerRightIso φ.symm (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≪≫ κ' ≪≫ whiskerLeftIso (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ψ)
      (whiskerRightIso ψ.symm (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≪≫ κT ≪≫ whiskerLeftIso (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) φ) := by
  unfold MateHyp at h ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ ((enclosedCounit x y₁ y₂ w T).inv ▷ LYT ≫ ((𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ◁ φ.inv) ⊗≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ κT.inv ⊗≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ (ψ.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ φ.inv ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ PT) ⊗≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ κT.inv ⊗≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ (ψ.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (enclosedCounit x y₁ y₂ w T).inv φ.inv]
    _ = φ.inv ⊗≫ ((λ_ PT).inv ≫ (enclosedCounit x y₁ y₂ w T).inv ▷ PT ≫ (α_ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) PT).hom ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ κT.inv) ⊗≫
          (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ (ψ.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = φ.inv ⊗≫ ((ρ_ PT).inv ≫ PT ◁ (enclosedCounit x y₁ y₂ w T).inv ≫ (α_ PT (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))).inv ≫ κ'.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ≫ (α_ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) Pn (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))).hom) ⊗≫
          (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ (ψ.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = 𝟙 _ ⊗≫ (φ.inv ▷ 𝟙 _ ≫ PT ◁ (enclosedCounit x y₁ y₂ w T).inv) ⊗≫ κ'.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ⊗≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ (ψ.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (LYT ◁ (enclosedCounit x y₁ y₂ w T).inv ≫ φ.inv ▷ ((𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ≫ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)))) ⊗≫ κ'.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)) ⊗≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))) ◁ (ψ.hom ▷ (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange φ.inv (enclosedCounit x y₁ y₂ w T).inv]
    _ = _ := by
        bicategory

/-- **The mate identity for the box letter** `P ⊗ U_Y`. -/
theorem letterMate_box {x y₁ y₂ w T : B} (P : x ⟶ x) :
    LetterMate (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ w))) (slotBoxLower (y₂ := (y₁ ⊗ (y₂ ⊗ w))) P T) (blockInterchange P (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).symm (blockInterchange P ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)).symm :=
  letterMate_of_mateHyp _ _ _ _ (mateHyp_box P)

namespace TwoDualizableData

variable {A : B}

/-- The carry of the opened letter as an isomorphism: the block interchange of `T*_A` past `G` conjugated by the opened
triangle at both rests (`slotEventsCarry_hom`). -/
theorem slotEventsCarry_eq_conj (d : TwoDualizableData A) {R R' : B} (G : R ⟶ R') :
    d.slotEventsCarry G =
      whiskerLeftIso (𝟙 A ⊗ₘ G) (d.upperTriangleOpen R').symm ≪≫ blockInterchange d.TStar G ≪≫
        whiskerRightIso (d.upperTriangleOpen R) (𝟙 A ⊗ₘ G) := by
  ext
  simp only [slotEventsCarry_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]

/-- **The mate hypothesis for the opened letter** `slotEvents`: `mateHyp_box` at `T*_A`, conjugated by the opened
triangles at the rests `Y ⊗ T` and `Yn T` (`mateHyp_conj`). -/
theorem mateHyp_slotEvents (d : TwoDualizableData A) (y₁ y₂ w T : B) :
    MateHyp (d.slotEventsCarry (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).symm
      (d.slotEventsCarry ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)).symm := by
  have h := mateHyp_conj (mateHyp_box (y₁ := y₁) (y₂ := y₂) (w := w) (T := T) d.TStar)
    (d.upperTriangleOpen ((y₁ ⊗ (y₂ ⊗ w)) ⊗ T)) (d.upperTriangleOpen (y₁ ⊗ (y₂ ⊗ (w ⊗ T))))
  unfold MateHyp at h ⊢
  simp only [slotEventsCarry_eq_conj, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight] at h ⊢
  exact h

/-- **The mate identity for the opened letter** `slotEvents` at the pair `Y = y₁ ⊗ (y₂ ⊗ w)` and the rest `T`. -/
theorem letterMate_slotEvents (d : TwoDualizableData A) (y₁ y₂ w T : B) :
    LetterMate (d.slotEvents (y₁ ⊗ (y₂ ⊗ w))) (slotEventsUnnestY d (y₁ ⊗ (y₂ ⊗ w)) T)
      (d.slotEventsCarry (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T))).symm
      (d.slotEventsCarry ((𝟙 y₁ ⊗ₘ assocInv y₂ w T) ≫ assocInv y₁ (y₂ ⊗ w) T)).symm :=
  letterMate_of_mateHyp _ _ _ _ (d.mateHyp_slotEvents y₁ y₂ w T)

end TwoDualizableData

end Mate

end

end Cattrace
