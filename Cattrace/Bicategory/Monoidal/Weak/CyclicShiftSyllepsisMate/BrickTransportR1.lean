import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a

/-!
# Transport bridges, region 1: the `− ⊗ V` / `V ⊗ −` transport of 2-cells as a calculus of isomorphisms

Helpers for SU2's transport bridges (`BrickYangBaxterTransport`, `BrickKillYangBaxterTransport`; G1 hand LA, 2026-11-18). `trWhisk e V =
map₂Iso (Iso.prod e (Iso.refl (𝟙 V)))` (`NecklaceMoves`) is the transport of a 2-isomorphism `e : s ≅ t` of `B` to `s ⊗ U_V ≅ t ⊗ U_V`, and
`tlWhisk V e` the `V ⊗ −` twin. Its calculus, at the level of isomorphisms: it is functorial (`trWhisk_trans_weak`), and on a whiskered cell, an
associator, a unitor, or a six-letter cell it is the corresponding cell on the transported letters conjugated by the tensorators
(`tensorRightComp`, `tensorRightComp₆`) — the landed hom-level facts `tensorRightComp_natural_left/right` (TensoratorCellsNatural),
`tensorRight_map₂_associator` (TensorSlotPasting), `tensorRightComp_inv_unit(_right)` (TensoratorUnitCells), and the definition of
`tensorRightIso₆₆` (Region6f1a), read as equalities of isomorphisms; and `whiskerNatRight n (𝟙 V)` is `trWhisk n V` between the tensorators of
the two sides of the square (the weak form of `whiskerNatRight_id_hom`). The `V ⊗ −` twins (`tlWhisk_…_weak`) use the landed
`DualPair.tensorLeftComp_natural_left/right` (DualPairHomEquiv), `tensorLeft_map₂_associator` (TensorSlotPastingLeft), `tensorLeftComp_inv_unit(_left)`. Binder `[MonoidalBicategoryWeak B]` / `[BraidedMonoidalBicategoryStructWeak B]`; the landed `trWhisk_trans'`, `trWhisk_whiskerLeftIso`, … of
`SlotUnitForms/JumpXiStretch` are the same facts under `[MonoidalBicategory B]`, hence the suffix `_weak`. The `V ⊗ −` functoriality is the landed
`tlWhisk_trans` (SlotRemovalSteps, weak binder).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `whiskerNatRight n (𝟙 V)` is the transport `trWhisk n V` of the square between the tensorators of its two sides. -/
theorem whiskerNatRight_id_eq_trWhisk {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) (V : B) :
    whiskerNatRight n (𝟙 V) = tensorRightComp x s' V ≪≫ trWhisk n V ≪≫ (tensorRightComp s y V).symm := by
  ext
  simp only [whiskerNatRight, tensorRightComp, trWhisk, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- `whiskerNatLeft (𝟙 V) n` is the transport `tlWhisk V n` between the tensorators. -/
theorem whiskerNatLeft_id_eq_tlWhisk (V : B) {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) :
    whiskerNatLeft (𝟙 V) n = tensorLeftComp V x s' ≪≫ tlWhisk V n ≪≫ (tensorLeftComp V s y).symm := by
  ext
  simp only [whiskerNatLeft, tensorLeftComp, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- The transport is functorial. -/
theorem trWhisk_trans_weak {X Y : B} {f g h : X ⟶ Y} (e₁ : f ≅ g) (e₂ : g ≅ h) (V : B) :
    trWhisk (e₁ ≪≫ e₂) V = trWhisk e₁ V ≪≫ trWhisk e₂ V := by
  ext
  simp only [trWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- The transport of an inverse. -/
theorem trWhisk_symm_weak {X Y : B} {f g : X ⟶ Y} (e : f ≅ g) (V : B) : trWhisk e.symm V = (trWhisk e V).symm :=
  Iso.ext rfl

/-- The transport of an identity. -/
theorem trWhisk_refl_weak {X Y : B} (f : X ⟶ Y) (V : B) : trWhisk (Iso.refl f) V = Iso.refl (f ⊗ₘ 𝟙 V) :=
  Iso.ext ((tensorFun B).map₂_id (f ×ₘ 𝟙 V))

/-- The transport of a left-whiskered cell: the whiskered transport between the tensorators. -/
theorem trWhisk_whiskerLeftIso_weak {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (e : g ≅ h) (V : B) :
    trWhisk (whiskerLeftIso f e) V =
      (tensorRightComp f g V).symm ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 V) (trWhisk e V) ≪≫ tensorRightComp f h V := by
  ext
  simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  rw [Iso.eq_inv_comp, tensorRightComp_natural_right]

/-- The transport of a right-whiskered cell. -/
theorem trWhisk_whiskerRightIso_weak {X Y Z : B} {f g : X ⟶ Y} (e : f ≅ g) (h : Y ⟶ Z) (V : B) :
    trWhisk (whiskerRightIso e h) V =
      (tensorRightComp f h V).symm ≪≫ whiskerRightIso (trWhisk e V) (h ⊗ₘ 𝟙 V) ≪≫ tensorRightComp g h V := by
  ext
  simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom]
  rw [Iso.eq_inv_comp, tensorRightComp_natural_left]

/-- The transport of an associator: the associator of the transported letters between the tensorators of the two bracketings. -/
theorem trWhisk_associator_weak {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (V : B) :
    trWhisk (α_ f g h) V =
      (tensorRightComp (f ≫ g) h V).symm ≪≫ whiskerRightIso (tensorRightComp f g V).symm (h ⊗ₘ 𝟙 V) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (f ⊗ₘ 𝟙 V) (tensorRightComp g h V) ≪≫ tensorRightComp f (g ≫ h) V := by
  ext
  simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  exact tensorRight_map₂_associator f g h V

/-- The transport of a left unitor: the unit constraint of `⊗` and the left unitor of the transported letter, through the tensorator. -/
theorem trWhisk_leftUnitor_weak {X Y : B} (s : X ⟶ Y) (V : B) :
    trWhisk (λ_ s) V =
      (tensorRightComp (𝟙 X) s V).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (X, V)) (s ⊗ₘ 𝟙 V) ≪≫ λ_ (s ⊗ₘ 𝟙 V) := by
  ext
  simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom]
  have h := tensorRightComp_inv_unit s V
  have h' : (tensorRightComp (𝟙 X) s V).inv = (tensorFun B).map₂ ((λ_ s).hom ×ₘ 𝟙 (𝟙 V)) ≫
      (λ_ (s ⊗ₘ 𝟙 V)).inv ≫ ((tensorFun B).mapId (X, V)).inv ▷ (s ⊗ₘ 𝟙 V) := by
    rw [← h, ← Category.assoc, ← PrelaxFunctor.map₂_comp]
    have e : ((λ_ s).hom ×ₘ 𝟙 (𝟙 V)) ≫ ((λ_ s).inv ×ₘ 𝟙 (𝟙 V)) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id, Category.id_comp]
  rw [h']
  simp

/-- The transport of a right unitor. -/
theorem trWhisk_rightUnitor_weak {X Y : B} (s : X ⟶ Y) (V : B) :
    trWhisk (ρ_ s) V =
      (tensorRightComp s (𝟙 Y) V).symm ≪≫ whiskerLeftIso (s ⊗ₘ 𝟙 V) ((tensorFun B).mapId (Y, V)) ≪≫ ρ_ (s ⊗ₘ 𝟙 V) := by
  ext
  simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  have h := tensorRightComp_inv_unit_right s V
  have h' : (tensorRightComp s (𝟙 Y) V).inv = (tensorFun B).map₂ ((ρ_ s).hom ×ₘ 𝟙 (𝟙 V)) ≫
      (ρ_ (s ⊗ₘ 𝟙 V)).inv ≫ (s ⊗ₘ 𝟙 V) ◁ ((tensorFun B).mapId (Y, V)).inv := by
    rw [← h, ← Category.assoc, ← PrelaxFunctor.map₂_comp]
    have e : ((ρ_ s).hom ×ₘ 𝟙 (𝟙 V)) ≫ ((ρ_ s).inv ×ₘ 𝟙 (𝟙 V)) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id, Category.id_comp]
  rw [h']
  simp

/-- The `V ⊗ −` twin of `trWhisk_whiskerLeftIso_weak`. -/
theorem tlWhisk_whiskerLeftIso_weak (V : B) {X Y Z : B} (f : X ⟶ Y) {g h : Y ⟶ Z} (e : g ≅ h) :
    tlWhisk V (whiskerLeftIso f e) =
      (tensorLeftComp V f g).symm ≪≫ whiskerLeftIso (𝟙 V ⊗ₘ f) (tlWhisk V e) ≪≫ tensorLeftComp V f h := by
  ext
  simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  rw [Iso.eq_inv_comp, DualPair.tensorLeftComp_natural_right]

/-- The `V ⊗ −` twin of `trWhisk_whiskerRightIso_weak`. -/
theorem tlWhisk_whiskerRightIso_weak (V : B) {X Y Z : B} {f g : X ⟶ Y} (e : f ≅ g) (h : Y ⟶ Z) :
    tlWhisk V (whiskerRightIso e h) =
      (tensorLeftComp V f h).symm ≪≫ whiskerRightIso (tlWhisk V e) (𝟙 V ⊗ₘ h) ≪≫ tensorLeftComp V g h := by
  ext
  simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom]
  rw [Iso.eq_inv_comp, DualPair.tensorLeftComp_natural_left]

/-- The `V ⊗ −` twin of `trWhisk_associator_weak`. -/
theorem tlWhisk_associator_weak (V : B) {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    tlWhisk V (α_ f g h) =
      (tensorLeftComp V (f ≫ g) h).symm ≪≫ whiskerRightIso (tensorLeftComp V f g).symm (𝟙 V ⊗ₘ h) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 V ⊗ₘ f) (tensorLeftComp V g h) ≪≫ tensorLeftComp V f (g ≫ h) := by
  ext
  simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  exact tensorLeft_map₂_associator V f g h

/-- The `V ⊗ −` twin of `trWhisk_leftUnitor_weak`. -/
theorem tlWhisk_leftUnitor_weak (V : B) {X Y : B} (s : X ⟶ Y) :
    tlWhisk V (λ_ s) =
      (tensorLeftComp V (𝟙 X) s).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (V, X)) (𝟙 V ⊗ₘ s) ≪≫ λ_ (𝟙 V ⊗ₘ s) := by
  ext
  simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom]
  have h := tensorLeftComp_inv_unit_left V s
  have h' : (tensorLeftComp V (𝟙 X) s).inv = (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (λ_ s).hom) ≫
      (λ_ (𝟙 V ⊗ₘ s)).inv ≫ ((tensorFun B).mapId (V, X)).inv ▷ (𝟙 V ⊗ₘ s) := by
    rw [← h, ← Category.assoc, ← PrelaxFunctor.map₂_comp]
    have e : (𝟙 (𝟙 V) ×ₘ (λ_ s).hom) ≫ (𝟙 (𝟙 V) ×ₘ (λ_ s).inv) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id, Category.id_comp]
  rw [h']
  simp

/-- The `V ⊗ −` twin of `trWhisk_rightUnitor_weak`. -/
theorem tlWhisk_rightUnitor_weak (V : B) {X Y : B} (s : X ⟶ Y) :
    tlWhisk V (ρ_ s) =
      (tensorLeftComp V s (𝟙 Y)).symm ≪≫ whiskerLeftIso (𝟙 V ⊗ₘ s) ((tensorFun B).mapId (V, Y)) ≪≫ ρ_ (𝟙 V ⊗ₘ s) := by
  ext
  simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom]
  have h := tensorLeftComp_inv_unit V s
  have h' : (tensorLeftComp V s (𝟙 Y)).inv = (tensorFun B).map₂ (𝟙 (𝟙 V) ×ₘ (ρ_ s).hom) ≫
      (ρ_ (𝟙 V ⊗ₘ s)).inv ≫ (𝟙 V ⊗ₘ s) ◁ ((tensorFun B).mapId (V, Y)).inv := by
    rw [← h, ← Category.assoc, ← PrelaxFunctor.map₂_comp]
    have e : (𝟙 (𝟙 V) ×ₘ (ρ_ s).hom) ≫ (𝟙 (𝟙 V) ×ₘ (ρ_ s).inv) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id, Category.id_comp]
  rw [h']
  simp

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The transport of a six-letter cell is `tensorRightIso₆₆` between the six-letter tensorators. -/
theorem trWhisk_eq_tensorRightIso₆₆ {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Z₁ Z₂ Z₃ Z₄ Z₅ : B}
    {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂} {t₃ : Z₂ ⟶ Z₃} {t₄ : Z₃ ⟶ Z₄} {t₅ : Z₄ ⟶ Z₅} {t₆ : Z₅ ⟶ Y₆}
    (e : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆ ≅ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆) (V : B) :
    trWhisk e V =
      (tensorRightComp₆ s₁ s₂ s₃ s₄ s₅ s₆ V).symm ≪≫ tensorRightIso₆₆ e V ≪≫ tensorRightComp₆ t₁ t₂ t₃ t₄ t₅ t₆ V := by
  ext
  simp [tensorRightIso₆₆, trWhisk]

/-- The `V ⊗ −` twin. -/
theorem tlWhisk_eq_tensorLeftIso₆₆ (V : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Z₁ Z₂ Z₃ Z₄ Z₅ : B}
    {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : Y₀ ⟶ Z₁} {t₂ : Z₁ ⟶ Z₂} {t₃ : Z₂ ⟶ Z₃} {t₄ : Z₃ ⟶ Z₄} {t₅ : Z₄ ⟶ Z₅} {t₆ : Z₅ ⟶ Y₆}
    (e : s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅ ≫ s₆ ≅ t₁ ≫ t₂ ≫ t₃ ≫ t₄ ≫ t₅ ≫ t₆) :
    tlWhisk V e =
      (tensorLeftComp₆ V s₁ s₂ s₃ s₄ s₅ s₆).symm ≪≫ tensorLeftIso₆₆ V e ≪≫ tensorLeftComp₆ V t₁ t₂ t₃ t₄ t₅ t₆ := by
  ext
  simp [tensorLeftIso₆₆, tlWhisk]

end BraidedMonoidalBicategory
end Cattrace
