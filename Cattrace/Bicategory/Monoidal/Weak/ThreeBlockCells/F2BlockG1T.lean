import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracket
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.TriangleKitLean
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.F2BlockKit

/-!
# The re-mated pentagonator block of the brick's g1 face, in the chain's `⊗ U_T` letters (lemma G1TRANS_T; G3 hand UE2, 2026-11-18)

The g1 complex of `f2block_right` with the chain's own cells: `cancelInner⁻¹` (the borrow of `(U_P ⊗ a_{Q,R,S}) ⊗ U_T`), the whiskered counits inverted
(borrows of `a_{P,Q⊗R,S} ⊗ U_T`, `(a_{P,Q,R} ⊗ U_S) ⊗ U_T`), the whiskered unit of `a_{P⊗Q,R,S} ⊗ U_T` (P4), the whiskered unit of `a_{P,Q,R⊗S} ⊗ U_T`
(inside `pentVar₁TensorRight`), `(tensorRightIso₃₂ π T)⁻¹`, the whiskered counit of `(a_{P,Q,R} ⊗ U_S) ⊗ U_T` (inside `pentVar₁TensorRight`), the two
returning counits and `cancelInner` — equals `(tensorRightIso₃₂ π T)⁻¹` on inputs borrowed by the whiskered counits inverted. Same proof as
the hand's `B`-level validation of the shape (sandbox record, not delivered): `left_triangle_transport` for `K = (a_{P⊗Q,R,S} ⊗ U_T) ⊙ (a_{P,Q,R⊗S} ⊗ U_T)` with the composite left triangle from
TriangleKitLean's `compUnit₂_leftZigzag` over `whiskerRightEquiv_assocUnit_assocCounit_left`, one exchange, three cup/cap cancellations.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable (P Q R S T : B)

theorem pentagon_block_transport_T_left_triangle :
    (compUnit₂ (whiskerRightEquivUnit (assocUnit (P ⊗ Q) R S) T) (whiskerRightEquivUnit (assocUnit P Q (R ⊗ S)) T)).hom ▷ (((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ ((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ≫ (α_ _ _ _).hom ≫ (((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ ((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ (compCounit₂ (whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T) (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T)).hom =
      (λ_ (((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ ((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))).hom ≫ (ρ_ (((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ ((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))).inv := by
  rw [← leftZigzag_eq_explicit]
  exact compUnit₂_leftZigzag (whiskerRightEquivUnit (assocUnit (P ⊗ Q) R S) T) (whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T) (whiskerRightEquivUnit (assocUnit P Q (R ⊗ S)) T) (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T) (whiskerRightEquiv_assocUnit_assocCounit_left (P ⊗ Q) R S T) (whiskerRightEquiv_assocUnit_assocCounit_left P Q (R ⊗ S) T)

theorem pentagon_block_transport_T :
    (𝟙 _ ⊗≫
      (cancelInner P Q R S T).inv ⊗≫
      ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).inv ▷ ((((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
      ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).inv ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
      ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivUnit (assocUnit (P ⊗ Q) R S) T).hom ▷ ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
      ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivUnit (assocUnit P Q (R ⊗ S)) T).hom ▷ (((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
      ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T))) ◁ ((tensorRightIso₃₂ (pentagonator P Q R S) T).inv ▷ (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
      ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).hom ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
      ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).hom ▷ ((((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
      (cancelInner P Q R S T).hom ▷ (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫
      𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
        ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) =
      (𝟙 _ ⊗≫
      (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T).inv ⊗≫
      (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T).inv ▷ (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
      (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv ⊗≫
      𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
        ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
  have hK := left_triangle_transport (compUnit₂ (whiskerRightEquivUnit (assocUnit (P ⊗ Q) R S) T) (whiskerRightEquivUnit (assocUnit P Q (R ⊗ S)) T)) (compCounit₂ (whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T) (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T)) (pentagon_block_transport_T_left_triangle P Q R S T) ((tensorRightIso₃₂ (pentagonator P Q R S) T).symm)
  simp only [compUnit₂, compCounit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc] at hK
  calc _ = (𝟙 _ ⊗≫ (𝟙 _ ⊗≫
          (cancelInner P Q R S T).inv ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).inv ▷ ((((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).inv ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T))) ◁ (((λ_ ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))).inv ≫ ((whiskerRightEquivUnit (assocUnit (P ⊗ Q) R S) T).hom ≫ ((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ◁ ((λ_ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))).inv ≫ (whiskerRightEquivUnit (assocUnit P Q (R ⊗ S)) T).hom ▷ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (α_ ((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))).hom) ≫ (α_ ((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)))).inv ≫ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv ▷ (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)))) ▷ ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ≫ (α_ ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))).hom) : (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ⟶ ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ≫ ((((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ≫ ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))))) ⊗≫ ((𝟙 _ ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).hom ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).hom ▷ ((((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (cancelInner P Q R S T).hom ⊗≫
          𝟙 _ :
          (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ⟶
            𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T))) ▷ (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ 𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (𝟙 _ ⊗≫
          (cancelInner P Q R S T).inv ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).inv ▷ ((((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).inv ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T))) ◁ (((ρ_ ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))).inv ≫ ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T).inv ≫ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ◁ ((λ_ ((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T))).inv ≫ (whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T).inv ▷ ((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ (α_ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T))).hom) ≫ (α_ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) (((assoc (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ ((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))).inv ≫ (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv)) : (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ⟶ ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ≫ ((((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ≫ ((((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))))) ⊗≫ ((𝟙 _ ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).hom ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).hom ▷ ((((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (cancelInner P Q R S T).hom ⊗≫
          𝟙 _ :
          (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ⟶
            𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T))) ▷ (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ 𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
        rw [hK]
    _ = (𝟙 _ ⊗≫ (𝟙 _ ⊗≫
          (cancelInner P Q R S T).inv ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).inv ▷ ((((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).inv ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ (((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ◁ (𝟙 _ ⊗≫
          (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T).inv ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T).inv ▷ (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ≫ ((𝟙 _ ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).hom ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).hom ▷ ((((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (cancelInner P Q R S T).hom ⊗≫
          𝟙 _ :
          (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ⟶
            𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T))) ▷ (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫ 𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (𝟙 _ ⊗≫
          (cancelInner P Q R S T).inv ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).inv ▷ ((((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).inv ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ (((𝟙 _ ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).hom ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).hom ▷ ((((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (cancelInner P Q R S T).hom ⊗≫
          𝟙 _ :
          (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((assocInv P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)) ⟶
            𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T))) ▷ 𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ≫ 𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ◁ (𝟙 _ ⊗≫
          (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T).inv ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T).inv ▷ (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫ 𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
        rw [whisker_exchange]
    _ = (𝟙 _ ⊗≫ (cancelInner P Q R S T).inv ⊗≫ (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).inv ▷ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ (((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).inv ≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit P Q R) S) T).hom) ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫ (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).hom ▷ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ (cancelInner P Q R S T).hom ⊗≫ (𝟙 _ ⊗≫
          (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T).inv ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T).inv ▷ (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ 𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (cancelInner P Q R S T).inv ⊗≫ (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).inv ▷ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ ((((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv P (Q ⊗ R) S) ⊗ₘ (𝟙 T))) ◁ ((𝟙 (𝟙 (((P ⊗ (Q ⊗ R)) ⊗ S) ⊗ T))) ▷ (((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T)))) ⊗≫ (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ◁ ((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).hom ▷ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ (cancelInner P Q R S T).hom ⊗≫ (𝟙 _ ⊗≫
          (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T).inv ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T).inv ▷ (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ 𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
        rw [Iso.inv_hom_id]
    _ = (𝟙 _ ⊗≫ (cancelInner P Q R S T).inv ⊗≫ (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ◁ (((whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).inv ≫ (whiskerRightEquivCounit (assocCounit P (Q ⊗ R) S) T).hom) ▷ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ (cancelInner P Q R S T).hom ⊗≫ (𝟙 _ ⊗≫
          (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T).inv ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T).inv ▷ (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ 𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (cancelInner P Q R S T).inv ⊗≫ (((𝟙 P) ⊗ₘ (assocInv Q R S)) ⊗ₘ (𝟙 T)) ◁ ((𝟙 (𝟙 ((P ⊗ ((Q ⊗ R) ⊗ S)) ⊗ T))) ▷ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ (cancelInner P Q R S T).hom ⊗≫ (𝟙 _ ⊗≫
          (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T).inv ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T).inv ▷ (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ 𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
        rw [Iso.inv_hom_id]
    _ = (𝟙 _ ⊗≫ ((cancelInner P Q R S T).inv ≫ (cancelInner P Q R S T).hom) ⊗≫ (𝟙 _ ⊗≫
          (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T).inv ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T).inv ▷ (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ 𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (𝟙 (𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T))) ⊗≫ (𝟙 _ ⊗≫
          (whiskerRightEquivCounit (assocCounit P Q (R ⊗ S)) T).inv ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ ((whiskerRightEquivCounit (assocCounit (P ⊗ Q) R S) T).inv ▷ (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
          (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T))) ◁ (tensorRightIso₃₂ (pentagonator P Q R S) T).inv ⊗≫
          𝟙 _ :
          𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶
            ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) ⊗≫ 𝟙 _ :
      𝟙 ((P ⊗ (Q ⊗ (R ⊗ S))) ⊗ T) ⟶ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ ((assocInv (P ⊗ Q) R S) ⊗ₘ (𝟙 T)) ≫ (((assoc P Q R) ⊗ₘ (𝟙 S)) ⊗ₘ (𝟙 T)) ≫ ((assoc P (Q ⊗ R) S) ⊗ₘ (𝟙 T)) ≫ (((𝟙 P) ⊗ₘ (assoc Q R S)) ⊗ₘ (𝟙 T))) := by
        rw [Iso.inv_hom_id]
    _ = _ := by
        bicategory

end Cattrace.MonoidalBicategory
