import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevDemate

/-!
# L1 `pentRev_demate` in letter form (lemma L1L of the brick `f2block_right = f2block_left`; G3 hand UE2, 2026-11-18)

UE's brick L1 `pentRev_demate X Y Z W` (PentRevDemate) at `(P, Q, R ⊗ S, T)`, its two `compUnit₂` nests unfolded to the letters' units:
`pentRev P Q (R⊗S) T` on the source triple `F' = pentSrc•`, whiskered by the target's a-word `a_{P⊗Q,R⊗S,T} ⊙ a_{P,Q,(R⊗S)⊗T}` and closed by their two
units inverted (inner first), equals `π⁻¹_{P,Q,R⊗S,T}` on that a-word followed by the three units of `pentSrc` inverted against `F'` (inner first:
`U_P ⊗ a_{Q,R⊗S,T}`, then `a_{P,Q⊗(R⊗S),T}`, then `a_{P,Q,R⊗S} ⊗ U_T`). Coherence on both sides of L1 (`refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable (P Q R S T : B)

/-- **L1 in letters**: `pentRev P Q (R⊗S) T` de-mated along the target pair, letter by letter. -/
theorem pentRev_demate_letters :
    (𝟙 _ ⊗≫
      ((assoc (P ⊗ Q) (R ⊗ S) T) ≫ (assoc P Q ((R ⊗ S) ⊗ T))) ◁ (pentRev P Q (R ⊗ S) T).hom ⊗≫
      ((assoc (P ⊗ Q) (R ⊗ S) T)) ◁ ((assocUnit P Q ((R ⊗ S) ⊗ T)).inv ▷ ((assocInv (P ⊗ Q) (R ⊗ S) T))) ⊗≫
      (assocUnit (P ⊗ Q) (R ⊗ S) T).inv ⊗≫
      𝟙 _ :
      (assoc (P ⊗ Q) (R ⊗ S) T) ≫ (assoc P Q ((R ⊗ S) ⊗ T)) ≫ ((𝟙 P) ⊗ₘ (assocInv Q (R ⊗ S) T)) ≫ (assocInv P (Q ⊗ (R ⊗ S)) T) ≫ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ⟶
        𝟙 (((P ⊗ Q) ⊗ (R ⊗ S)) ⊗ T)) =
      (𝟙 _ ⊗≫
      (pentagonator P Q (R ⊗ S) T).inv ▷ (((𝟙 P) ⊗ₘ (assocInv Q (R ⊗ S) T)) ≫ (assocInv P (Q ⊗ (R ⊗ S)) T) ≫ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ⊗≫
      (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ≫ (assoc P (Q ⊗ (R ⊗ S)) T)) ◁ ((whiskerLeftEquivUnit P (assocUnit Q (R ⊗ S) T)).inv ▷ ((assocInv P (Q ⊗ (R ⊗ S)) T) ≫ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
      (((assoc P Q (R ⊗ S)) ⊗ₘ (𝟙 T))) ◁ ((assocUnit P (Q ⊗ (R ⊗ S)) T).inv ▷ (((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)))) ⊗≫
      (whiskerRightEquivUnit (assocUnit P Q (R ⊗ S)) T).inv ⊗≫
      𝟙 _ :
      (assoc (P ⊗ Q) (R ⊗ S) T) ≫ (assoc P Q ((R ⊗ S) ⊗ T)) ≫ ((𝟙 P) ⊗ₘ (assocInv Q (R ⊗ S) T)) ≫ (assocInv P (Q ⊗ (R ⊗ S)) T) ≫ ((assocInv P Q (R ⊗ S)) ⊗ₘ (𝟙 T)) ⟶
        𝟙 (((P ⊗ Q) ⊗ (R ⊗ S)) ⊗ T)) := by
  calc _ = (α_ (assoc (P ⊗ Q) (R ⊗ S) T) (assoc P Q ((R ⊗ S) ⊗ T)) ((𝟙 P ⊗ₘ assocInv Q (R ⊗ S) T) ≫ assocInv P (Q ⊗ (R ⊗ S)) T ≫ (assocInv P Q (R ⊗ S) ⊗ₘ 𝟙 T))).inv ≫ ((assoc (P ⊗ Q) (R ⊗ S) T ≫ assoc P Q ((R ⊗ S) ⊗ T)) ◁ (pentRev P Q (R ⊗ S) T).hom ⊗≫ (compUnit₂ (assocUnit (P ⊗ Q) (R ⊗ S) T) (assocUnit P Q ((R ⊗ S) ⊗ T))).inv) := by
        simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory
    _ = (α_ (assoc (P ⊗ Q) (R ⊗ S) T) (assoc P Q ((R ⊗ S) ⊗ T)) ((𝟙 P ⊗ₘ assocInv Q (R ⊗ S) T) ≫ assocInv P (Q ⊗ (R ⊗ S)) T ≫ (assocInv P Q (R ⊗ S) ⊗ₘ 𝟙 T))).inv ≫ ((pentagonator P Q (R ⊗ S) T).inv ▷ ((𝟙 P ⊗ₘ assocInv Q (R ⊗ S) T) ≫ assocInv P (Q ⊗ (R ⊗ S)) T ≫ (assocInv P Q (R ⊗ S) ⊗ₘ 𝟙 T)) ⊗≫ (compUnit₂ (whiskerRightEquivUnit (assocUnit P Q (R ⊗ S)) T) (compUnit₂ (assocUnit P (Q ⊗ (R ⊗ S)) T) (whiskerLeftEquivUnit P (assocUnit Q (R ⊗ S) T)))).inv) := by
        rw [pentRev_demate]
    _ = _ := by
        simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory

end Cattrace.MonoidalBicategory
