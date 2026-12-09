import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideNatural
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxOverTNest

/-! # The enclosed slide of a sink with a prefix

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the parts `SlideNatural`, `BoxOverTNest`). For
G4's step-28 square: the slot block `K = Zs ⊙ (P ⊗ U)` in front of the sink `F` of the pair `(x, w)`, enclosing the sink
`F₁` of the pair `(y₁, y₂)`, slides over the strand `Z` (`enclosedSlideOverT F₁ (K ⊙ F) Z T`). The library's cell slides
the fused sink `G₀ ⊙ (K ⊙ F)`; G4's cells carry `K` past the enclosed sink `G₀ = U_x ⊗ (a• ⊙ (F₁ ⊗ U_w) ⊙ L_w)` first
(`γ : G₀ ⊙ K ≅ K' ⊙ G₀`), slide `G₀ ⊙ F`, pass `K'` across the crossing and carry it back.

* `sinkSlideUpBlockT_swapPrefix`: the swap law `sinkSlideUpBlockT_natural` at `a• ; γ ▷ F ; a`, as an equation of isos;
* `sinkSlideUpBlockT_prefix`: with `sinkSlideUpBlockT_comp`, the slide of `G₀ ⊙ (K ⊙ F)` is `γ`, the pass of `K'`
  (`corePass K'`), the slide of `G₀ ⊙ F`, and `γ⁻¹` under `U_Z ⊗ −`. -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

noncomputable section

section GenericPrefix

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- A pseudofunctor on the swap `a• ; γ ▷ f ; a : g₀ ≫ (k ≫ f) ≅ k' ≫ (g₀ ≫ f)` of a prefix: with the composition
constraints, it is the lift of `γ` whiskered by `F f`, between the constraints at `(k, f)` and `(g₀, f)`. -/
theorem Pseudofunctor.map₂_prefixSwap {X Y₀ Z : C} {g₀ : X ⟶ Y₀} {k : Y₀ ⟶ Y₀} {k' : X ⟶ X} (γ : g₀ ≫ k ≅ k' ≫ g₀)
    (f : Y₀ ⟶ Z) :
    (F.mapComp g₀ (k ≫ f)).inv ≫ F.map₂ ((α_ g₀ k f).inv ≫ γ.hom ▷ f ≫ (α_ k' g₀ f).hom) ≫
        (F.mapComp k' (g₀ ≫ f)).hom =
      F.map g₀ ◁ (F.mapComp k f).hom ≫ (α_ _ _ _).inv ≫
        ((F.mapComp g₀ k).inv ≫ F.map₂ γ.hom ≫ (F.mapComp k' g₀).hom) ▷ F.map f ≫ (α_ _ _ _).hom ≫
        F.map k' ◁ (F.mapComp g₀ f).inv := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight, Iso.inv_hom_id,
    Category.comp_id]

end GenericPrefix

section Prefix

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The swap of the prefix `K` of a sink `G₀ ⊙ (K ⊙ F)` with the letter `G₀` in front, as a 2-cell of sinks. -/
abbrev prefixSwap {X Y₀ : B} {G₀ : X ⟶ Y₀} {K : Y₀ ⟶ Y₀} {K' : X ⟶ X} (γ : G₀ ≫ K ≅ K' ≫ G₀) (F : Y₀ ⟶ unitObj B) :
    G₀ ≫ (K ≫ F) ≅ K' ≫ (G₀ ≫ F) :=
  (α_ G₀ K F).symm ≪≫ whiskerRightIso γ F ≪≫ α_ K' G₀ F

/-- **The swap law of the block slide at a prefix**: for `γ : G₀ ⊙ K ≅ K' ⊙ G₀`, the slide of the sink `G₀ ⊙ (K ⊙ F)` and
that of `K' ⊙ (G₀ ⊙ F)` are conjugate by the swap on the way in and, under `U_Z ⊗ −`, on the way out
(`sinkSlideUpBlockT_natural` at `a• ; γ ▷ F ; a`). -/
theorem sinkSlideUpBlockT_swapPrefix {X Y₀ : B} {G₀ : X ⟶ Y₀} {K : Y₀ ⟶ Y₀} {K' : X ⟶ X} (γ : G₀ ≫ K ≅ K' ≫ G₀)
    (F : Y₀ ⟶ unitObj B) (Z T : B) :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (prefixSwap γ F) (Iso.refl (𝟙 (Z ⊗ T))))) (lunit (Z ⊗ T)) ≪≫
        sinkSlideUpBlockT (K' ≫ (G₀ ≫ F)) Z T =
      sinkSlideUpBlockT (G₀ ≫ (K ≫ F)) Z T ≪≫
        whiskerLeftIso (assocInv X Z T ≫ (braid X Z ⊗ₘ 𝟙 T) ≫ assoc Z X T)
          (tlWhisk Z (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (prefixSwap γ F) (Iso.refl (𝟙 T))))
            (lunit T))) := by
  ext
  simp only [prefixSwap, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tlWhisk,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact sinkSlideUpBlockT_natural _ Z T

/-- **The slide of a sink with a prefix**: the slide of `G₀ ⊙ (K ⊙ F)` is the swap `γ`, the pass of `K'` across the crossing
(`corePass K'`, with the tensorators of `sinkSlideUpBlockT_comp`), the slide of `G₀ ⊙ F`, and `γ⁻¹` under `U_Z ⊗ −`. -/
theorem sinkSlideUpBlockT_prefix {X Y₀ : B} {G₀ : X ⟶ Y₀} {K : Y₀ ⟶ Y₀} {K' : X ⟶ X} (γ : G₀ ≫ K ≅ K' ≫ G₀)
    (F : Y₀ ⟶ unitObj B) (Z T : B) :
    sinkSlideUpBlockT (G₀ ≫ (K ≫ F)) Z T =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (prefixSwap γ F) (Iso.refl (𝟙 (Z ⊗ T))))) (lunit (Z ⊗ T)) ≪≫
        whiskerRightIso (tensorRightComp K' (G₀ ≫ F) (Z ⊗ T)).symm (lunit (Z ⊗ T)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (K' ⊗ₘ 𝟙 (Z ⊗ T)) (sinkSlideUpBlockT (G₀ ≫ F) Z T) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (corePass K' Z T).symm (𝟙 Z ⊗ₘ (((G₀ ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv X Z T ≫ (braid X Z ⊗ₘ 𝟙 T) ≫ assoc Z X T)
          (tensorLeftComp Z (K' ⊗ₘ 𝟙 T) (((G₀ ≫ F) ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫
            tlWhisk Z ((α_ _ _ _).symm ≪≫ whiskerRightIso (tensorRightComp K' (G₀ ≫ F) T) (lunit T))) ≪≫
        whiskerLeftIso (assocInv X Z T ≫ (braid X Z ⊗ₘ 𝟙 T) ≫ assoc Z X T)
          (tlWhisk Z (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (prefixSwap γ F) (Iso.refl (𝟙 T))))
            (lunit T))).symm := by
  have h : sinkSlideUpBlockT (G₀ ≫ (K ≫ F)) Z T =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (prefixSwap γ F) (Iso.refl (𝟙 (Z ⊗ T))))) (lunit (Z ⊗ T)) ≪≫
        sinkSlideUpBlockT (K' ≫ (G₀ ≫ F)) Z T ≪≫
        whiskerLeftIso (assocInv X Z T ≫ (braid X Z ⊗ₘ 𝟙 T) ≫ assoc Z X T)
          (tlWhisk Z (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (prefixSwap γ F) (Iso.refl (𝟙 T))))
            (lunit T))).symm := by
    rw [← Iso.trans_assoc, sinkSlideUpBlockT_swapPrefix γ F Z T]
    simp only [Iso.trans_assoc, ← whiskerLeftIso_trans', Iso.self_symm_id, whiskerLeftIso_refl', Iso.trans_refl]
  rw [h, sinkSlideUpBlockT_comp K' (G₀ ≫ F) Z T]
  simp only [Iso.trans_assoc]

/-- `− ⊗ U_U` on the swap of a prefix: `trComp₂₂ (prefixSwap γ F) U` is the fuse of `(K, F)`, the lift `trComp₂₂ γ U` of the
swap whiskered by `F ⊗ U`, and the fuse of `(G₀, F)` (`Pseudofunctor.map₂_prefixSwap` at `tensorRight U`). -/
theorem trComp₂₂_prefixSwap {X Y₀ : B} {G₀ : X ⟶ Y₀} {K : Y₀ ⟶ Y₀} {K' : X ⟶ X} (γ : G₀ ≫ K ≅ K' ≫ G₀)
    (F : Y₀ ⟶ unitObj B) (U : B) :
    trComp₂₂ (prefixSwap γ F) U =
      whiskerLeftIso (G₀ ⊗ₘ 𝟙 U) (tensorRightComp K F U).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (trComp₂₂ γ U) (F ⊗ₘ 𝟙 U) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (K' ⊗ₘ 𝟙 U) (tensorRightComp G₀ F U) := by
  have h := Pseudofunctor.map₂_prefixSwap (tensorRight U) γ F
  simp only [tensorRight_map, tensorRight_map₂, tensorRight_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  ext
  simp only [trComp₂₂, trWhisk, prefixSwap, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact h

end Prefix

section Enclosed

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The nesting of the enclosed sink: the sink `F₁` at the rest `w ⊗ U` under `U_x`, followed by `a•_{x,w,U}`, is the
re-nesting of the five strands and the rest-free enclosed sink `G₀ = U_x ⊗ (a• ⊙ (F₁ ⊗ U_w) ⊙ L_w)` tensored with `U_U`
(the first two pieces of `enclosedBlock`). -/
def enclosedNest {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (U : B) :
    (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ U) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ U)) ≫ lunit (w ⊗ U))) ≫ assocInv x w U ≅
      ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
        ((𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) ⊗ₘ 𝟙 U) :=
  whiskerRightIso (tlWhisk x (sinkRegroup F₁ w U) ≪≫ (tensorLeftComp x _ _).symm) (assocInv x w U) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U))
      (assocInvNat (𝟙 x) (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w) (𝟙 U)) ≪≫ (α_ _ _ _).symm

/-- `enclosedBlock` is the nesting `enclosedNest` followed by the fuse of the two sinks. -/
theorem enclosedBlock_eq_nest {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (F₂ : x ⊗ w ⟶ unitObj B) (U : B) :
    enclosedBlock F₁ F₂ U =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (enclosedNest F₁ U) ((F₂ ⊗ₘ 𝟙 U) ≫ lunit U) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U)
          ((α_ _ _ _).symm ≪≫
            whiskerRightIso (tensorRightComp (𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) F₂ U) (lunit U)) := by
  ext
  simp only [enclosedBlock, enclosedNest, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Enclosed

section EnclosedPrefix

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The enclosed block of a sink with a prefix, swapped**: `enclosedBlock F₁ (K ⊙ F) U` followed by the swap
`trWhisk (prefixSwap γ F) U` and the unfuse of `(K', G₀ ⊙ F)` is the nesting `enclosedNest`, the unfuse of `(K, F)`, the
lift `trComp₂₂ γ U` of the swap, and the fuse of `(G₀, F)`. -/
theorem enclosedBlock_prefix {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) {K : x ⊗ w ⟶ x ⊗ w}
    {K' : x ⊗ (y₁ ⊗ (y₂ ⊗ w)) ⟶ x ⊗ (y₁ ⊗ (y₂ ⊗ w))}
    (γ : (𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) ≫ K ≅
      K' ≫ (𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)))
    (F : x ⊗ w ⟶ unitObj B) (U : B) :
    enclosedBlock F₁ (K ≫ F) U ≪≫
        whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U)
          (whiskerRightIso (trWhisk (prefixSwap γ F) U ≪≫
            (tensorRightComp K' ((𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) ≫ F) U).symm) (lunit U)) =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (enclosedNest F₁ U) (((K ≫ F) ⊗ₘ 𝟙 U) ≫ lunit U) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U)
          ((α_ _ _ _).symm ≪≫
            whiskerRightIso
              (whiskerLeftIso ((𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) ⊗ₘ 𝟙 U)
                  (tensorRightComp K F U).symm ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso (trComp₂₂ γ U) (F ⊗ₘ 𝟙 U) ≪≫ α_ _ _ _ ≪≫
                whiskerLeftIso (K' ⊗ₘ 𝟙 U)
                  (tensorRightComp (𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) F U))
              (lunit U)) := by
  rw [enclosedBlock_eq_nest, ← trComp₂₂_prefixSwap, trComp₂₂]
  simp only [Iso.trans_assoc, ← whiskerLeftIso_trans', ← whiskerRightIso_trans']

end EnclosedPrefix

section Strand

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **The interchange at a strand-tensored letter**: the interchange of `S` with `E ⊗ U_T` followed by the naturality of
`a•` at `(U_W, E, U_T)` is the naturality of `a•` at `(U_Z, E, U_T)` followed by the interchange of `S` with `E` tensored
with `U_T`, modulo the unit constraint `tensorIdRight S` and the naturality of `a•` at `(S, U, U_T)` on both sides
(`tensorIdRight_isModif_mid`, `assocInvNat_mid_isModif`): the box's carry at the rest `r ⊗ T` is the rest-free carry
`⊗ U_T` after regrouping. -/
theorem blockInterchange_strand_isModif {Z W : B} (S : Z ⟶ W) {r r' : B} (E : r ⟶ r') (T : B) :
    IsModif (compNat (blockInterchange S (E ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 W) E (𝟙 T)))
      (compNat (assocInvNat (𝟙 Z) E (𝟙 T)) (whiskerNatRight (blockInterchange S E) (𝟙 T)))
      ((tensorIdRight S r' T).inv ▷ assocInv W r' T ≫ (assocInvNat S (𝟙 r') (𝟙 T)).hom)
      ((tensorIdRight S r T).inv ▷ assocInv W r T ≫ (assocInvNat S (𝟙 r) (𝟙 T)).hom) :=
  ((tensorIdRight_isModif_mid S E T).symm.whiskerRight (assocInvNat (𝟙 W) E (𝟙 T))).comp
    (assocInvNat_mid_isModif S E T)

end Strand

end

end Cattrace
