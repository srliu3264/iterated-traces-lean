import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RS.Core.Chain
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Paper
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.Gray.TensorRightCasts
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide

/-!
# `rcrRS_squares`, core IV: the two insertions of `T*`, `T`

The hand inserts `T*` before `N` and `T` after it in L-coordinates (`rcl1AStep1`, `rcl1AStep2`, on the slot `U_{A*} ⊗ (N ⊗ U)`
before the crossing); conn' inserts them in R-coordinates after `Σ_R` (`△* ⊗ U`, `△ ⊗ U` opened by `upperTriangleOpen`,
`lowerTriangleOpen`). Both are, up to casts, the one 2-cell `ins ⊗ 𝟙` with `ins = λ⁻¹ ; △* ▷ N ; ρ⁻¹ ; (T* ⊙ N) ◁ △ ; α`
(`rsIns`): on the left through the (F)-law `id_tensor_map₂_whiskerRight_braid` and the strand reassociation `assocSource_eq`
(`rs_insL`), on the right factor by factor (`rs_insR₁`, `rs_insR₂`), with `rs_W_split` splitting the common cell into its five
pieces (three of them casts, `rs_isCast_J₁`, `rs_isCast_J₃`, `rs_isCast_J₅`).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.RSCore
open TwoDualizableData MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory Cattrace.CastConj
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
noncomputable section

/-! ### Generic helpers -/

theorem rs_map₂_comp_fst {X X' Y Y' : B} {a b c : X ⟶ X'} (f : a ⟶ b) (g : b ⟶ c) (h : Y ⟶ Y') :
    ((tensorFun B).map₂ ((f ≫ g) ×ₘ 𝟙 h) : a ⊗ₘ h ⟶ c ⊗ₘ h) =
      (tensorFun B).map₂ (f ×ₘ 𝟙 h) ≫ (tensorFun B).map₂ (g ×ₘ 𝟙 h) := by
  rw [← (tensorFun B).map₂_comp]; congr 1; exact Prod.ext rfl (Category.comp_id _).symm
theorem rs_map₂_comp_snd {X X' Y Y' : B} (h : X ⟶ X') {a b c : Y ⟶ Y'} (f : a ⟶ b) (g : b ⟶ c) :
    ((tensorFun B).map₂ (𝟙 h ×ₘ (f ≫ g)) : h ⊗ₘ a ⟶ h ⊗ₘ c) =
      (tensorFun B).map₂ (𝟙 h ×ₘ f) ≫ (tensorFun B).map₂ (𝟙 h ×ₘ g) := by
  rw [← (tensorFun B).map₂_comp]; congr 1; exact Prod.ext (Category.comp_id _).symm rfl
theorem rs_isCast_map₂_fst {X X' Y Y' : B} {a b : X ⟶ X'} {κ : a ⟶ b} (hκ : IsCast κ) (h : Y ⟶ Y') :
    IsCast ((tensorFun B).map₂ (κ ×ₘ 𝟙 h) : a ⊗ₘ h ⟶ b ⊗ₘ h) := by
  obtain ⟨p, rfl⟩ := hκ; subst p; exact IsCast.map₂ _ ⟨rfl, rfl⟩
theorem rs_isCast_map₂_snd {X X' Y Y' : B} (h : X ⟶ X') {a b : Y ⟶ Y'} {κ : a ⟶ b} (hκ : IsCast κ) :
    IsCast ((tensorFun B).map₂ (𝟙 h ×ₘ κ) : h ⊗ₘ a ⟶ h ⊗ₘ b) := by
  obtain ⟨p, rfl⟩ := hκ; subst p; exact IsCast.map₂ _ ⟨rfl, rfl⟩

/-- `CastConj` passes through `𝟙 h ⊗ −` on 2-cells. -/
theorem rs_castConj_map₂_snd {X X' Y Y' : B} (h : X ⟶ X') {a b a' b' : Y ⟶ Y'} {W : a ⟶ b} {θ : a' ⟶ b'} (hc : CastConj W θ) :
    CastConj ((tensorFun B).map₂ (𝟙 h ×ₘ W) : h ⊗ₘ a ⟶ h ⊗ₘ b) ((tensorFun B).map₂ (𝟙 h ×ₘ θ) : h ⊗ₘ a' ⟶ h ⊗ₘ b') := by
  obtain ⟨p, q, e⟩ := hc; subst e
  rw [rs_map₂_comp_snd, rs_map₂_comp_snd]
  exact CastConj.comp_left (rs_isCast_map₂_snd _ (IsCast.eqToHom _))
    (CastConj.comp_right (CastConj.refl _) (rs_isCast_map₂_snd _ (IsCast.eqToHom _)))
/-- `CastConj` passes through `− ⊗ 𝟙 h` on 2-cells. -/
theorem rs_castConj_map₂_fst {X X' Y Y' : B} {a b a' b' : X ⟶ X'} {W : a ⟶ b} {θ : a' ⟶ b'} (hc : CastConj W θ) (h : Y ⟶ Y') :
    CastConj ((tensorFun B).map₂ (W ×ₘ 𝟙 h) : a ⊗ₘ h ⟶ b ⊗ₘ h) ((tensorFun B).map₂ (θ ×ₘ 𝟙 h) : a' ⊗ₘ h ⟶ b' ⊗ₘ h) := by
  obtain ⟨p, q, e⟩ := hc; subst e
  rw [rs_map₂_comp_fst, rs_map₂_comp_fst]
  exact CastConj.comp_left (rs_isCast_map₂_fst (IsCast.eqToHom _) _)
    (CastConj.comp_right (CastConj.refl _) (rs_isCast_map₂_fst (IsCast.eqToHom _) _))

/-- `𝟙 x ⊗ (θ ▷ h)` against `(𝟙 x ⊗ θ) ▷ (𝟙 x ⊗ h)` (`tensorLeft_map₂_whiskerRight`). -/
theorem rs_tl_whiskerRight (x : B) {Y Z W : B} {f f' : Y ⟶ Z} (η : f ⟶ f') (h : Z ⟶ W) :
    CastConj ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (η ▷ h)) : 𝟙 x ⊗ₘ (f ≫ h) ⟶ 𝟙 x ⊗ₘ (f' ≫ h))
      (((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ η) : 𝟙 x ⊗ₘ f ⟶ 𝟙 x ⊗ₘ f') ▷ (𝟙 x ⊗ₘ h)) := by
  refine CastConj.congr_eqToHom (CastConj.refl _) (p := (id_tensorHom_comp x f h).symm) (q := (id_tensorHom_comp x f' h)) ?_
  rw [tensorLeft_map₂_whiskerRight]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
/-- `𝟙 x ⊗ (a ◁ η)` against `(𝟙 x ⊗ a) ◁ (𝟙 x ⊗ η)`. -/
theorem rs_tl_whiskerLeft (x : B) {Y Z W : B} (a : Y ⟶ Z) {g g' : Z ⟶ W} (η : g ⟶ g') :
    CastConj ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (a ◁ η)) : 𝟙 x ⊗ₘ (a ≫ g) ⟶ 𝟙 x ⊗ₘ (a ≫ g'))
      ((𝟙 x ⊗ₘ a) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ η) : 𝟙 x ⊗ₘ g ⟶ 𝟙 x ⊗ₘ g')) := by
  refine CastConj.congr_eqToHom (CastConj.refl _) (p := (id_tensorHom_comp x a g).symm) (q := (id_tensorHom_comp x a g')) ?_
  rw [tensorLeft_map₂_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
/-- `(θ ▷ h) ⊗ 𝟙 Z` against `(θ ⊗ 𝟙 Z) ▷ (h ⊗ 𝟙 Z)` (`tensorRight_map₂_whiskerRight`). -/
theorem rs_tr_whiskerRight {X Y W : B} {f g : X ⟶ Y} (η : f ⟶ g) (h : Y ⟶ W) (Z : B) :
    CastConj ((tensorFun B).map₂ ((η ▷ h) ×ₘ 𝟙 (𝟙 Z)) : (f ≫ h) ⊗ₘ 𝟙 Z ⟶ (g ≫ h) ⊗ₘ 𝟙 Z)
      (((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z)) : f ⊗ₘ 𝟙 Z ⟶ g ⊗ₘ 𝟙 Z) ▷ (h ⊗ₘ 𝟙 Z)) := by
  refine CastConj.congr_eqToHom (CastConj.refl _) (p := (comp_tensorHom_id f h Z).symm) (q := (comp_tensorHom_id g h Z)) ?_
  rw [tensorRight_map₂_whiskerRight]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
/-- `(a ◁ η) ⊗ 𝟙 Z` against `(a ⊗ 𝟙 Z) ◁ (η ⊗ 𝟙 Z)`. -/
theorem rs_tr_whiskerLeft {X Y W : B} (a : X ⟶ Y) {g g' : Y ⟶ W} (η : g ⟶ g') (Z : B) :
    CastConj ((tensorFun B).map₂ ((a ◁ η) ×ₘ 𝟙 (𝟙 Z)) : (a ≫ g) ⊗ₘ 𝟙 Z ⟶ (a ≫ g') ⊗ₘ 𝟙 Z)
      ((a ⊗ₘ 𝟙 Z) ◁ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Z)) : g ⊗ₘ 𝟙 Z ⟶ g' ⊗ₘ 𝟙 Z)) := by
  refine CastConj.congr_eqToHom (CastConj.refl _) (p := (comp_tensorHom_id a g Z).symm) (q := (comp_tensorHom_id a g' Z)) ?_
  rw [tensorRight_map₂_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

section Brick
variable (d : TwoDualizableData A) (N : A ⟶ A)

/-- The slot insertion `ins : N ⟶ T* ⊙ N ⊙ T`. -/
abbrev rsIns : N ⟶ d.TStar ≫ N ≫ d.T :=
  (λ_ N).inv ≫ d.triangleStarIso.hom ▷ N ≫ (ρ_ (d.TStar ≫ N)).inv ≫ (d.TStar ≫ N) ◁ d.triangle.hom ≫ (α_ d.TStar N d.T).hom

theorem rs_J_split (Z : B) : ((tensorFun B).map₂ (rsIns d N ×ₘ 𝟙 (𝟙 Z)) : N ⊗ₘ 𝟙 Z ⟶ (d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 Z) =
    ((tensorFun B).map₂ ((λ_ N).inv ×ₘ 𝟙 (𝟙 Z)) : N ⊗ₘ 𝟙 Z ⟶ (𝟙 A ≫ N) ⊗ₘ 𝟙 Z) ≫
      ((tensorFun B).map₂ ((d.triangleStarIso.hom ▷ N) ×ₘ 𝟙 (𝟙 Z)) : (𝟙 A ≫ N) ⊗ₘ 𝟙 Z ⟶ (d.TStar ≫ N) ⊗ₘ 𝟙 Z) ≫
      ((tensorFun B).map₂ ((ρ_ (d.TStar ≫ N)).inv ×ₘ 𝟙 (𝟙 Z)) : (d.TStar ≫ N) ⊗ₘ 𝟙 Z ⟶ ((d.TStar ≫ N) ≫ 𝟙 A) ⊗ₘ 𝟙 Z) ≫
      ((tensorFun B).map₂ (((d.TStar ≫ N) ◁ d.triangle.hom) ×ₘ 𝟙 (𝟙 Z)) :
        ((d.TStar ≫ N) ≫ 𝟙 A) ⊗ₘ 𝟙 Z ⟶ ((d.TStar ≫ N) ≫ d.T) ⊗ₘ 𝟙 Z) ≫
      ((tensorFun B).map₂ ((α_ d.TStar N d.T).hom ×ₘ 𝟙 (𝟙 Z)) : ((d.TStar ≫ N) ≫ d.T) ⊗ₘ 𝟙 Z ⟶ (d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 Z) := by
  rw [← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- The engine's two insertion cells (`rcl1AStep1`, `rcl1AStep2`) as one 2-cell on the slot `N₀`. -/
abbrev rsIns₀ : (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ⟶
    (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A))) :=
  (λ_ _).inv ≫ (tlIso d.dual (trIso d.triangleStarIso.symm (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, d.dual ⊗ A)) ≪≫
      (tensorFun B).mapId (d.dual, A ⊗ (d.dual ⊗ A))).inv ▷ _ ≫
    _ ◁ ((ρ_ _).inv ≫ _ ◁ (tlIso d.dual (trIso d.triangle.symm (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, d.dual ⊗ A)) ≪≫
      (tensorFun B).mapId (d.dual, A ⊗ (d.dual ⊗ A))).inv)

/-- The bare insertion of `T*` under `A*`: `𝟙 ⊗ (△* ⊗ 𝟙)`. -/
abbrev rsTS' : 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ A)) ⟶ 𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A)) :=
  (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).map₂ (d.triangleStarIso.hom ×ₘ 𝟙 (𝟙 (d.dual ⊗ A))) :
    𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ A) ⟶ d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A)))
abbrev rsTT' : 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ A)) ⟶ 𝟙 d.dual ⊗ₘ (d.T ⊗ₘ 𝟙 (d.dual ⊗ A)) :=
  (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 (d.dual ⊗ A))) :
    𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ A) ⟶ d.T ⊗ₘ 𝟙 (d.dual ⊗ A)))

theorem rs_hTN : (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) =
    𝟙 d.dual ⊗ₘ ((d.TStar ≫ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) := by
  rw [comp_tensorHom_id d.TStar N (d.dual ⊗ A), id_tensorHom_comp]
theorem rs_hN0 : (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) =
    ((𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≫
      (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ A))) := by
  rw [id_tensorHom_id, id_tensorHom_id, Category.comp_id]

/-- The common bare form: insert `T*` on the slot, then `T` after `N`. -/
abbrev rsWins :=
  rsTS' d ▷ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ eqToHom (rs_hN0 d N) ≫
    ((𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A)))) ◁ rsTT' d

/-- (ii-a) the engine's slot 2-cell is the bare form. -/
theorem rs_ins₀_bare : CastConj (rsWins d N) (rsIns₀ d N) := by
  have eS : (tlIso d.dual (trIso d.triangleStarIso.symm (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, d.dual ⊗ A)) ≪≫
      (tensorFun B).mapId (d.dual, A ⊗ (d.dual ⊗ A))).inv =
      ((tensorFun B).mapId (d.dual, A ⊗ (d.dual ⊗ A))).inv ≫
        ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).mapId (A, d.dual ⊗ A)).inv) :
          𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A)) ⟶ 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ rsTS' d := by
    rw [← rs_map₂_comp_snd]; rfl
  have eT : (tlIso d.dual (trIso d.triangle.symm (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, d.dual ⊗ A)) ≪≫
      (tensorFun B).mapId (d.dual, A ⊗ (d.dual ⊗ A))).inv =
      ((tensorFun B).mapId (d.dual, A ⊗ (d.dual ⊗ A))).inv ≫
        ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).mapId (A, d.dual ⊗ A)).inv) :
          𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A)) ⟶ 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ rsTT' d := by
    rw [← rs_map₂_comp_snd]; rfl
  have c₁ : IsCast ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).mapId (A, d.dual ⊗ A)).inv) :
      𝟙 d.dual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ A)) ⟶ 𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 (d.dual ⊗ A))) :=
    rs_isCast_map₂_snd _ (isCast_mapId _).inv
  simp only [rsIns₀, eS, eT, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  refine CastConj.comp_left (IsCastIso.leftUnitor _).inv ?_
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_mapId _).inv _) ?_
  refine CastConj.comp_left (IsCast.whiskerRight c₁ _) ?_
  refine CastConj.comp (CastConj.refl _) ?_
  refine CastConj.cast_left (IsCast.eqToHom _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.rightUnitor _).inv) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_mapId _).inv)) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ c₁)) ?_
  exact CastConj.whiskerLeft_whiskerLeft _ _ _

/-- (ii-b) the mid insertion `𝟙 ⊗ (ins ⊗ 𝟙)` is the bare form. -/
theorem rs_insMid_bare : CastConj (rsWins d N)
    ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).map₂ (rsIns d N ×ₘ 𝟙 (𝟙 (d.dual ⊗ A))) :
        N ⊗ₘ 𝟙 (d.dual ⊗ A) ⟶ (d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ A))) :
      𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A)) ⟶ 𝟙 d.dual ⊗ₘ ((d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ A))) := by
  rw [rs_J_split, rs_map₂_comp_snd, rs_map₂_comp_snd, rs_map₂_comp_snd, rs_map₂_comp_snd]
  have h₂ : CastConj (rsTS' d ▷ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A))))
      ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).map₂ ((d.triangleStarIso.hom ▷ N) ×ₘ 𝟙 (𝟙 (d.dual ⊗ A))) :
        (𝟙 A ≫ N) ⊗ₘ 𝟙 (d.dual ⊗ A) ⟶ (d.TStar ≫ N) ⊗ₘ 𝟙 (d.dual ⊗ A))) :
        𝟙 d.dual ⊗ₘ ((𝟙 A ≫ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) ⟶ 𝟙 d.dual ⊗ₘ ((d.TStar ≫ N) ⊗ₘ 𝟙 (d.dual ⊗ A))) :=
    CastConj.trans (rs_castConj_map₂_snd _ (rs_tr_whiskerRight d.triangleStarIso.hom N (d.dual ⊗ A)).symm)
      (rs_tl_whiskerRight d.dual _ (N ⊗ₘ 𝟙 (d.dual ⊗ A))).symm
  have h₄ : CastConj ((𝟙 d.dual ⊗ₘ ((d.TStar ≫ N) ⊗ₘ 𝟙 (d.dual ⊗ A))) ◁ rsTT' d)
      ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).map₂ (((d.TStar ≫ N) ◁ d.triangle.hom) ×ₘ 𝟙 (𝟙 (d.dual ⊗ A))) :
        ((d.TStar ≫ N) ≫ 𝟙 A) ⊗ₘ 𝟙 (d.dual ⊗ A) ⟶ ((d.TStar ≫ N) ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ A))) :
        𝟙 d.dual ⊗ₘ (((d.TStar ≫ N) ≫ 𝟙 A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ⟶ 𝟙 d.dual ⊗ₘ (((d.TStar ≫ N) ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ A))) :=
    CastConj.trans (rs_castConj_map₂_snd _ (rs_tr_whiskerLeft (d.TStar ≫ N) d.triangle.hom (d.dual ⊗ A)).symm)
      (rs_tl_whiskerLeft d.dual ((d.TStar ≫ N) ⊗ₘ 𝟙 (d.dual ⊗ A)) _).symm
  have h₄' : CastConj (((𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A)))) ◁ rsTT' d)
      ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((tensorFun B).map₂ (((d.TStar ≫ N) ◁ d.triangle.hom) ×ₘ 𝟙 (𝟙 (d.dual ⊗ A))) :
        ((d.TStar ≫ N) ≫ 𝟙 A) ⊗ₘ 𝟙 (d.dual ⊗ A) ⟶ ((d.TStar ≫ N) ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ A))) :
        𝟙 d.dual ⊗ₘ (((d.TStar ≫ N) ≫ 𝟙 A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ⟶ 𝟙 d.dual ⊗ₘ (((d.TStar ≫ N) ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ A))) :=
    CastConj.trans h₄ (CastConj.whiskerLeft_congr (rs_hTN d N) (CastConj.refl _))
  refine CastConj.comp_left (rs_isCast_map₂_snd _ (rs_isCast_map₂_fst (IsCastIso.leftUnitor N).inv _)) ?_
  refine CastConj.comp h₂ ?_
  refine CastConj.cast_left (IsCast.eqToHom _) ?_
  refine CastConj.comp_left (rs_isCast_map₂_snd _ (rs_isCast_map₂_fst (IsCastIso.rightUnitor _).inv _)) ?_
  exact CastConj.comp_right h₄' (rs_isCast_map₂_snd _ (rs_isCast_map₂_fst (IsCastIso.associator _ _ _) _))


/-- (i) the two insertion steps are the one slot 2-cell, whiskered (a coherence identity: the atoms in the same order). -/
theorem rs_ins_merge (M P : A ⟶ A) :
    (rcl1AStep1 d M N P).hom ≫ (rcl1AStep2 d M N P).hom =
      d.evDual ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁ (rsIns₀ d N ▷
        ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫
          (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫
          (braid A d.dual) ≫ d.ev) ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom)) := by
  simp only [rcl1AStep1, rcl1AStep2, rsIns₀, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  generalize (tlIso d.dual (trIso d.triangleStarIso.symm (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, d.dual ⊗ A)) ≪≫
    (tensorFun B).mapId (d.dual, A ⊗ (d.dual ⊗ A))).inv = x
  generalize (tlIso d.dual (trIso d.triangle.symm (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, d.dual ⊗ A)) ≪≫
    (tensorFun B).mapId (d.dual, A ⊗ (d.dual ⊗ A))).inv = y
  bicategory

end Brick

/-! ### Generic HEq helpers for the left transport -/

/-- Strand reassociation of a first-slot 2-cell: `(φ ⊗ 𝟙 S) ⊗ 𝟙 T` is `φ ⊗ 𝟙 (S ⊗ T)` (`assocSource_eq`). -/
theorem rs_heq_tr₂ {X X' : B} {a a' : X ⟶ X'} (φ : a ⟶ a') (S T : B) :
    HEq ((tensorFun B).map₂ (((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 S)) : a ⊗ₘ 𝟙 S ⟶ a' ⊗ₘ 𝟙 S) ×ₘ 𝟙 (𝟙 T)) :
          (a ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 T ⟶ (a' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 T)
      ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (S ⊗ T))) : a ⊗ₘ 𝟙 (S ⊗ T) ⟶ a' ⊗ₘ 𝟙 (S ⊗ T)) := by
  have h := Pseudofunctor.map₂_congr_heq (IsGrayMonoid.assocSource_eq (B := B)) (X := (X, S, T)) (Y := (X', S, T))
    (φ ×ₘ (𝟙 (𝟙 S) ×ₘ 𝟙 (𝟙 T)))
  have key : ∀ {b b' : S ⊗ T ⟶ S ⊗ T} (hh : b = b'),
      HEq ((tensorFun B).map₂ (φ ×ₘ 𝟙 b) : a ⊗ₘ b ⟶ a' ⊗ₘ b) ((tensorFun B).map₂ (φ ×ₘ 𝟙 b') : a ⊗ₘ b' ⟶ a' ⊗ₘ b') := by
    intro b b' hh; subst hh; rfl
  have e2 : ((tensorFun B).map₂ (φ ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 S) ×ₘ 𝟙 (𝟙 T))) : a ⊗ₘ (𝟙 S ⊗ₘ 𝟙 T) ⟶ a' ⊗ₘ (𝟙 S ⊗ₘ 𝟙 T)) =
      (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 S ⊗ₘ 𝟙 T)) := by
    rw [show (𝟙 (𝟙 S) ×ₘ 𝟙 (𝟙 T) : (𝟙 S ×ₘ 𝟙 T) ⟶ (𝟙 S ×ₘ 𝟙 T)) = 𝟙 (𝟙 S ×ₘ 𝟙 T) from rfl, PrelaxFunctor.map₂_id]
  exact h.trans ((heq_of_eq e2).trans (key (id_tensorHom_id S T)))

/-- The identity strand of a first-slot 2-cell over equal objects. -/
theorem rs_heq_tr_obj {X X' : B} {a a' : X ⟶ X'} (φ : a ⟶ a') {S S' : B} (hS : S = S') :
    HEq ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 S)) : a ⊗ₘ 𝟙 S ⟶ a' ⊗ₘ 𝟙 S)
      ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 S')) : a ⊗ₘ 𝟙 S' ⟶ a' ⊗ₘ 𝟙 S') := by
  subst hS; rfl

omit [SymmetricMonoidalBicategory B] in
/-- Conjugation of 2-cells over equal 1-cells is `HEq` (in the hom category). -/
theorem rs_heq_of_eq_conj₂ {X Y : B} {f g f' g' : X ⟶ Y} (hf : f' = f) (hg : g = g') {θ : f ⟶ g} {θ' : f' ⟶ g'}
    (h : θ' = eqToHom hf ≫ θ ≫ eqToHom hg) : HEq θ θ' := by
  subst hf hg; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h; subst h; rfl

/-- A 2-cell whiskered by a cast 1-cell is `HEq` to itself. -/
theorem rs_heq_whiskerRight_eqToHom {X Y Y' : B} {f g : X ⟶ Y} (η : f ⟶ g) (p : Y = Y') :
    HEq (η ▷ eqToHom p) η := by
  subst p
  simp only [eqToHom_refl]
  refine (rs_heq_of_eq_conj₂ (θ := η) (θ' := η ▷ 𝟙 Y) (Category.comp_id f) (Category.comp_id g).symm ?_).symm
  simp only [whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv]

omit [SymmetricMonoidalBicategory B] in
/-- A whisker `u ◁ (θ ▷ r)` over equal objects, by the `HEq` data of its pieces. -/
theorem rs_whisker_heq {Z W X X' Y Y' : B} (hX : X = X') (hY : Y = Y') {u : Z ⟶ X} {u' : Z ⟶ X'} (hu : HEq u u')
    {s t : X ⟶ Y} {s' t' : X' ⟶ Y'} {θ : s ⟶ t} {θ' : s' ⟶ t'} (hs : HEq s s') (ht : HEq t t') (hθ : HEq θ θ')
    {r : Y ⟶ W} {r' : Y' ⟶ W} (hr : HEq r r') : CastConj (u ◁ (θ ▷ r)) (u' ◁ (θ' ▷ r')) := by
  subst hX hY; cases eq_of_heq hu; cases eq_of_heq hs; cases eq_of_heq ht; cases eq_of_heq hθ; cases eq_of_heq hr
  exact CastConj.refl _

/-! ### The left transport: the engine's insertion in L-coordinates against `ins ⊗ 𝟙` in R-coordinates -/

section Left
variable (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `a ⊙ (1 ⊗ a)` after the crossing. -/
abbrev rsCycA : (A ⊗ (d.dual ⊗ A)) ⊗ d.dual ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)
/-- `ins ⊗ 𝟙 (A* ⊗ A)`, the slot 2-cell before the crossing. -/
abbrev rsθ : N ⊗ₘ 𝟙 (d.dual ⊗ A) ⟶ (d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ A) :=
  (tensorFun B).map₂ (rsIns d N ×ₘ 𝟙 (𝟙 (d.dual ⊗ A)))
abbrev rsθ₀ : 𝟙 d.dual ⊗ₘ (N ⊗ₘ 𝟙 (d.dual ⊗ A)) ⟶ 𝟙 d.dual ⊗ₘ ((d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ A)) :=
  (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ rsθ d N)
abbrev rsθ₁ : (N ⊗ₘ 𝟙 (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual ⟶ ((d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual :=
  (tensorFun B).map₂ (rsθ d N ×ₘ 𝟙 (𝟙 d.dual))
/-- `ins ⊗ 𝟙 R'`, the slot 2-cell in R-coordinates. -/
abbrev rsJ' : N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⟶ (d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual)) :=
  (tensorFun B).map₂ (rsIns d N ×ₘ 𝟙 (𝟙 (d.dual ⊗ (A ⊗ d.dual))))

theorem rs_hCycA : rsCycA d = eqToHom (by rs_objeq) := by
  simp only [rsCycA, assoc_eqToHom, id_tensorHom_eqToHom, eqToHom_trans]

/-- The engine's right whisker, the block `P` carried past the crossing (QS.2 on 1-cells, strict associativity). -/
theorem rs_hQ :
    (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ ((braid d.dual (A ⊗ (d.dual ⊗ A))) ≫ ((assoc A (d.dual ⊗ A) d.dual) ≫
        (𝟙 A ⊗ₘ (assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫
        (braid A d.dual) ≫ d.ev =
      braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ (rsCycA d ≫ rsRest d M P) := by
  have hB := braid_natural_id_fst (B := B) (X := d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))
  have hC := tensorHom_assoc_comp_assoc (B := B) (𝟙 A) (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual)
  have hC' := tensorHom_assoc_comp_assoc (B := B) (𝟙 d.dual) P (𝟙 d.dual)
  have hC'' : (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) =
      (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, hC']
  simp only [rsCycA, rsRest, Category.assoc]
  rw [reassoc_of% hB, reassoc_of% hC, reassoc_of% hC'']

/-- The engine's prefix in L-coordinates against `Ey ⊙ bp ⊙ (1 ⊗ E8L)`. -/
theorem rs_heq_pre :
    HEq (d.evDual ≫ ((𝟙 d.dual ⊗ₘ rsU1 d) ≫ braid d.dual (A ⊗ (d.dual ⊗ A)))) (rsPre d ≫ (𝟙 A ⊗ₘ rsE8L d)) := by
  rw [braid_natural_id_fst, ← Category.assoc]
  refine heq_comp_congr rfl rfl (by rs_objeq) HEq.rfl ?_
  refine (heq_of_eq_conj (B := B) (by rs_objeq) (by rs_objeq) ?_).symm
  simp only [rsU1, rsE8L, comp_tensorHom_id, id_tensorHom_comp, tensorHom_assoc, assoc_eqToHom, lunitInv_eqToHom, runitInv_eqToHom,
    eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A 1-cell followed by a cast is `HEq` to itself. -/
theorem rs_heq_comp_eqToHom {X Y Y' : B} (f : X ⟶ Y) (p : Y = Y') : HEq (f ≫ eqToHom p) f := by
  subst p; rw [eqToHom_refl, Bicategory.Strict.comp_id]
/-- Strand reassociation of a first-slot 1-cell. -/
theorem rs_heq_tr_slot {X X' : B} (f : X ⟶ X') (S T : B) {R : B} (hR : S ⊗ T = R) :
    HEq ((f ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 T) (f ⊗ₘ 𝟙 R) := by
  subst hR
  exact (heq_of_eq_conj (B := B) (tensorObj_assoc X S T).symm (tensorObj_assoc X' S T).symm
    (tensorHom_assoc f (𝟙 S) (𝟙 T))).symm.trans (heq_of_eq (by rw [id_tensorHom_id]))
theorem rs_heq_slotL : HEq (((N ⊗ₘ 𝟙 (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ rsCycA d) (N ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) := by
  rw [rs_hCycA]
  exact (rs_heq_comp_eqToHom _ _).trans (rs_heq_tr_slot N (d.dual ⊗ A) d.dual (tensorObj_assoc d.dual A d.dual))
theorem rs_heq_slotL' : HEq ((((d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ A)) ⊗ₘ 𝟙 d.dual) ≫ rsCycA d)
    ((d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) := by
  rw [rs_hCycA]
  exact (rs_heq_comp_eqToHom _ _).trans (rs_heq_tr_slot _ (d.dual ⊗ A) d.dual (tensorObj_assoc d.dual A d.dual))
theorem rs_heq_J : HEq (rsθ₁ d N ▷ rsCycA d) (rsJ' d N) := by
  rw [rs_hCycA]
  exact (rs_heq_whiskerRight_eqToHom _ _).trans ((rs_heq_tr₂ _ _ _).trans (rs_heq_tr_obj _ (tensorObj_assoc d.dual A d.dual)))

/-- **The left insertion**: the engine's two insertion cells are `(1 ⊗ E8L) ◁ (ins ⊗ 𝟙 R')` after `Ey ⊙ bp`, up to casts. -/
theorem rs_insL :
    CastConj (rsPre d ◁ (((𝟙 A ⊗ₘ rsE8L d) ◁ rsJ' d N) ▷ rsRest d M P)) ((rcl1AStep1 d M N P).hom ≫ (rcl1AStep2 d M N P).hom) := by
  rw [rs_ins_merge]
  have hθ : CastConj (rsθ₀ d N) (rsIns₀ d N) := CastConj.of_both (rs_insMid_bare d N) (rs_ins₀_bare d N)
  -- the slot cell, the casts after it absorbed
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.comp_right (hθ.whiskerRight _)
    (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))))) ?_
  -- the right whisker rewritten: the crossing first
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerRight_congr (CastConj.refl _)
    (rs_hQ d M P).symm))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerRight_whiskerRight _ _ _).symm)) ?_
  -- the (F)-law: the slot cell past the crossing
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerRight_congr
    ⟨_, _, id_tensor_map₂_whiskerRight_braid (rsθ d N)⟩ rfl))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft_whiskerRight _ _ _))) ?_
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _
    (CastConj.whiskerRight_whiskerRight _ _ _).symm))) ?_
  -- the prefix merged
  refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft_whiskerLeft _ _ _)) ?_
  refine CastConj.trans (CastConj.whiskerLeft_whiskerLeft _ _ _) ?_
  -- the target flattened
  refine CastConj.trans ?_ (CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft_whiskerRight _ _ _))
    (CastConj.whiskerLeft_whiskerLeft _ _ _)).symm
  exact rs_whisker_heq (by rs_objeq) rfl (rs_heq_pre d).symm (rs_heq_slotL d N).symm (rs_heq_slotL' d N).symm (rs_heq_J d N).symm
    HEq.rfl


/-- `ins ⊗ 𝟙 A*`, the slot 2-cell after the crossing. -/
abbrev rsJ : N ⊗ₘ 𝟙 d.dual ⟶ (d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 d.dual := (tensorFun B).map₂ (rsIns d N ×ₘ 𝟙 (𝟙 d.dual))
abbrev rsJ₁ : N ⊗ₘ 𝟙 d.dual ⟶ (𝟙 A ≫ N) ⊗ₘ 𝟙 d.dual := (tensorFun B).map₂ ((λ_ N).inv ×ₘ 𝟙 (𝟙 d.dual))
abbrev rsJ₂ : (𝟙 A ≫ N) ⊗ₘ 𝟙 d.dual ⟶ (d.TStar ≫ N) ⊗ₘ 𝟙 d.dual :=
  (tensorFun B).map₂ ((d.triangleStarIso.hom ▷ N) ×ₘ 𝟙 (𝟙 d.dual))
abbrev rsJ₃ : (d.TStar ≫ N) ⊗ₘ 𝟙 d.dual ⟶ ((d.TStar ≫ N) ≫ 𝟙 A) ⊗ₘ 𝟙 d.dual :=
  (tensorFun B).map₂ ((ρ_ (d.TStar ≫ N)).inv ×ₘ 𝟙 (𝟙 d.dual))
abbrev rsJ₄ : ((d.TStar ≫ N) ≫ 𝟙 A) ⊗ₘ 𝟙 d.dual ⟶ ((d.TStar ≫ N) ≫ d.T) ⊗ₘ 𝟙 d.dual :=
  (tensorFun B).map₂ (((d.TStar ≫ N) ◁ d.triangle.hom) ×ₘ 𝟙 (𝟙 d.dual))
abbrev rsJ₅ : ((d.TStar ≫ N) ≫ d.T) ⊗ₘ 𝟙 d.dual ⟶ (d.TStar ≫ N ≫ d.T) ⊗ₘ 𝟙 d.dual :=
  (tensorFun B).map₂ ((α_ d.TStar N d.T).hom ×ₘ 𝟙 (𝟙 d.dual))
/-- The two sides' common 2-cell: `Σ_{N,E8L}` then `ins ⊗ 𝟙` after it, in R-coordinates. -/
abbrev rsW :=
  rsPre d ◁ (((blockInterchange N (rsE8L d)).hom ≫ rsJ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P)

theorem rs_W_split : rsW d M N P =
    rsPre d ◁ ((blockInterchange N (rsE8L d)).hom ▷ rsRest d M P) ≫
    rsPre d ◁ ((rsJ₁ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P) ≫
    rsPre d ◁ ((rsJ₂ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P) ≫
    rsPre d ◁ ((rsJ₃ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P) ≫
    rsPre d ◁ ((rsJ₄ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P) ≫
    rsPre d ◁ ((rsJ₅ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P) := by
  simp only [rsW, rsJ]
  rw [rs_J_split]
  simp only [comp_whiskerRight, whiskerLeft_comp]

theorem rs_isCast_J₁ : IsCast (rsPre d ◁ ((rsJ₁ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P)) :=
  IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerRight (rs_isCast_map₂_fst (IsCastIso.leftUnitor N).inv _) _) _)
theorem rs_isCast_J₃ : IsCast (rsPre d ◁ ((rsJ₃ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P)) :=
  IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerRight (rs_isCast_map₂_fst (IsCastIso.rightUnitor _).inv _) _) _)
theorem rs_isCast_J₅ : IsCast (rsPre d ◁ ((rsJ₅ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P)) :=
  IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerRight (rs_isCast_map₂_fst (IsCastIso.associator _ _ _) _) _) _)

/-- The rest after the `T*` slot in conn''s word. -/
abbrev rsRest₁₅ : A ⊗ d.dual ⟶ (A ⊗ d.dual) ⊗ (A ⊗ d.dual) :=
  (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ rsE8L d) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)
/-- The rest after the `T` slot. -/
abbrev rsRest₁₆ : A ⊗ d.dual ⟶ (A ⊗ d.dual) ⊗ (A ⊗ d.dual) :=
  (𝟙 A ⊗ₘ rsE8L d) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)
/-- The prefix before the `T` slot: `T*` opened, then `N`. -/
abbrev rsU16 : unitObj B ⟶ A ⊗ d.dual :=
  d.evDual ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ rsE8L d) ≫
    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual)

theorem rs_pentRTStarTensor_hom : (pentRTStarTensor d).hom =
    ((tensorFun B).mapId (A, d.dual)).inv ≫ ((tensorFun B).map₂ (d.triangleStarIso.hom ×ₘ 𝟙 (𝟙 d.dual)) :
      𝟙 A ⊗ₘ 𝟙 d.dual ⟶ d.TStar ⊗ₘ 𝟙 d.dual) := rfl
theorem rs_pentRTriangleTensor_hom : (pentRTriangleTensor d).hom =
    ((tensorFun B).mapId (A, d.dual)).inv ≫ ((tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)) :
      𝟙 A ⊗ₘ 𝟙 d.dual ⟶ d.T ⊗ₘ 𝟙 d.dual) := rfl

/-- (e3) the rest after `T*` with the tail is the R-word's rest (`topSinkUnnest` on 1-cells). -/
theorem rs_e3 : (N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ rsE8L d) ≫ rsRest d M P = rsRest₁₅ d N P ≫ rsTail d M := by
  have hT := (isCast_topSinkUnnest (B := B) A d.dual d.coevDual).choose
  simp only [rsRest, rsRest₁₅, rsTail, Category.assoc, Category.id_comp]
  rw [reassoc_of% hT]
/-- (e5) the same after `T`. -/
theorem rs_e5 : (𝟙 A ⊗ₘ rsE8L d) ≫ rsRest d M P = rsRest₁₆ d P ≫ rsTail d M := by
  have hT := (isCast_topSinkUnnest (B := B) A d.dual d.coevDual).choose
  simp only [rsRest, rsRest₁₆, rsTail, Category.assoc, Category.id_comp]
  rw [reassoc_of% hT]
/-- (e4) the prefix before `T` is `Ey ⊙ bp ⊙ ((T* ⊙ N) ⊗ 𝟙)` (`upperTriangleOpen` on 1-cells). -/
theorem rs_e4 : rsPre d ≫ ((d.TStar ≫ N) ⊗ₘ 𝟙 d.dual) = rsU16 d N := by
  rw [comp_tensorHom_id d.TStar N d.dual, (isCast_upperTriangleOpen d d.dual).choose]
  simp only [rsPre, rsU16, rsE8L, Category.assoc]

/-- **The right `T*` insertion**: conn''s cell `(λ⁻¹ ; (△* ⊗ 𝟙) ; open) ▷ rest` is `ins₂ ⊗ 𝟙` in the common coordinates. -/
theorem rs_insR₁ : CastConj (rsPre d ◁ ((rsJ₂ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P))
    ((rsPre d ◁ ((λ_ (rsRest₁₅ d N P)).inv ≫ (pentRTStarTensor d).hom ▷ rsRest₁₅ d N P ≫
      (upperTriangleOpen d d.dual).hom ▷ rsRest₁₅ d N P)) ▷ rsTail d M) := by
  rw [rs_pentRTStarTensor_hom]
  simp only [comp_whiskerRight, Category.assoc]
  refine CastConj.trans (CastConj.whiskerRight (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.leftUnitor _).inv
    (CastConj.comp_left (IsCast.whiskerRight (isCast_mapId _).inv _) (CastConj.comp_right (CastConj.refl _)
      (IsCast.whiskerRight (isCast_upperTriangleOpen d d.dual) _))))) _) ?_
  refine CastConj.of_both (W := rsPre d ◁ (((tensorFun B).map₂ (d.triangleStarIso.hom ×ₘ 𝟙 (𝟙 d.dual)) :
    𝟙 A ⊗ₘ 𝟙 d.dual ⟶ d.TStar ⊗ₘ 𝟙 d.dual) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ rsE8L d) ≫ rsRest d M P))) ?_ ?_
  · refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerRight_whiskerRight _ _ _)) ?_
    refine CastConj.trans (CastConj.whiskerLeft _ ((rs_tr_whiskerRight d.triangleStarIso.hom N d.dual).symm.whiskerRight _)) ?_
    exact CastConj.whiskerLeft _ (CastConj.whiskerRight_whiskerRight _ _ _)
  · refine CastConj.trans (CastConj.whiskerLeft_whiskerRight _ _ _) ?_
    refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerRight_whiskerRight _ _ _)) ?_
    exact CastConj.whiskerLeft _ (CastConj.whiskerRight_congr (CastConj.refl _) (rs_e3 d M N P))

/-- **The right `T` insertion**. -/
theorem rs_insR₂ : CastConj (rsPre d ◁ ((rsJ₄ d N ▷ (𝟙 A ⊗ₘ rsE8L d)) ▷ rsRest d M P))
    ((rsU16 d N ◁ ((λ_ (rsRest₁₆ d P)).inv ≫ (pentRTriangleTensor d).hom ▷ rsRest₁₆ d P ≫
      (lowerTriangleOpen d d.dual).hom ▷ rsRest₁₆ d P)) ▷ rsTail d M) := by
  rw [rs_pentRTriangleTensor_hom]
  simp only [comp_whiskerRight, Category.assoc]
  refine CastConj.trans (CastConj.whiskerRight (CastConj.whiskerLeft _ (CastConj.comp_left (IsCastIso.leftUnitor _).inv
    (CastConj.comp_left (IsCast.whiskerRight (isCast_mapId _).inv _) (CastConj.comp_right (CastConj.refl _)
      (IsCast.whiskerRight (isCast_lowerTriangleOpen d d.dual) _))))) _) ?_
  refine CastConj.of_both (W := (rsPre d ≫ ((d.TStar ≫ N) ⊗ₘ 𝟙 d.dual)) ◁ (((tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)) :
    𝟙 A ⊗ₘ 𝟙 d.dual ⟶ d.T ⊗ₘ 𝟙 d.dual) ▷ ((𝟙 A ⊗ₘ rsE8L d) ≫ rsRest d M P))) ?_ ?_
  · refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerRight_whiskerRight _ _ _)) ?_
    refine CastConj.trans (CastConj.whiskerLeft _ ((rs_tr_whiskerLeft (d.TStar ≫ N) d.triangle.hom d.dual).symm.whiskerRight _)) ?_
    refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerLeft_whiskerRight _ _ _)) ?_
    exact CastConj.whiskerLeft_whiskerLeft _ _ _
  · refine CastConj.trans (CastConj.whiskerLeft_whiskerRight _ _ _) ?_
    refine CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerRight_whiskerRight _ _ _)) ?_
    exact CastConj.whiskerLeft_congr (rs_e4 d N) (CastConj.whiskerRight_congr (CastConj.refl _) (rs_e5 d M P))

end Left
end
end Cattrace.RSCore
