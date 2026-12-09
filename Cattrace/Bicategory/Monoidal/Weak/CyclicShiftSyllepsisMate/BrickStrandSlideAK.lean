import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4b5k

/-!
# The zigzag of `a ⊣ a•` as a window of a chain of cells

Kit of the slide identity of type A, `strandSlideAssoc_eq` (BrickStrandSlideA; G1 hand RB, 2026-12-02; used by
`lem_cyclic_shift_braiding_syllepsis_compat`), generic. In a chain of cells on a word of 1-cells, the inverse counit inserting `a• a` behind a
letter `a`, followed by the inverse unit removing `a a•` in front of the inserted `a`, is a zigzag of the adjoint equivalence `a ⊣ a•` on the
one-letter window `a`, and it is the identity. The two lemmas state this in the form of a WINDOW of the move engine (both sides `⊗≫` blocks on
the window's letter: `𝟙 a ⊗≫ a ◁ ε⁻¹ ⊗≫ η⁻¹ ▷ a ⊗≫ 𝟙 a = 𝟙 a ⊗≫ 𝟙 a`), so that a move chain removes the zigzag by one `rw` after the coherence
step that pins the window:
* `assoc_counitInv_unitInv_window U V W`: the associator `a_{U,V,W}` with `assocUnit`, `assocCounit` (from `assocCounit_inv_assocUnit_inv_right`,
  AssocEquivTriangles);
* `whiskerLeft_assoc_counitInv_unitInv_window X U V W`: the whiskered associator `X ⊗ a_{U,V,W}` with `whiskerLeftEquivUnit X (assocUnit U V W)`,
  `whiskerLeftEquivCounit X (assocCounit U V W)` (from `zigzag_inv_of_left_triangle`, BraidNatMate, with
  `whiskerLeftEquiv_assocUnit_assocCounit_left`).
Binder `[MonoidalBicategoryWeak B]`. Namespace `Cattrace.MonoidalBicategory`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory
namespace Cattrace.MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The zigzag of `a_{U,V,W}` on its window**: the inverse counit inserting `a• a` behind the letter, then the inverse unit removing `a a•` in
front, is the identity of the window. -/
theorem assoc_counitInv_unitInv_window (U V W : B) :
    𝟙 (assoc U V W) ⊗≫
            (assoc U V W) ◁ ((assocCounit U V W).inv) ⊗≫
            (assocUnit U V W).inv ▷ (assoc U V W) ⊗≫
            𝟙 (assoc U V W) =
    𝟙 (assoc U V W) ⊗≫
            𝟙 (assoc U V W) := by
  calc _ = 𝟙 (assoc U V W) ⊗≫ (assoc U V W ◁ (assocCounit U V W).inv ≫ (α_ (assoc U V W) (assocInv U V W) (assoc U V W)).inv ≫ (assocUnit U V W).inv ▷ assoc U V W) ⊗≫ 𝟙 (assoc U V W) := by bicategory
    _ = 𝟙 (assoc U V W) ⊗≫ ((ρ_ (assoc U V W)).hom ≫ (λ_ (assoc U V W)).inv) ⊗≫ 𝟙 (assoc U V W) := by rw [assocCounit_inv_assocUnit_inv_right U V W]
    _ = _ := by bicategory

/-- **The zigzag of `X ⊗ a_{U,V,W}` on its window**: the inverse counit inserting `(X ⊗ a•) (X ⊗ a)` behind the letter, then the inverse unit
removing `(X ⊗ a) (X ⊗ a•)` in front, is the identity of the window. -/
theorem whiskerLeft_assoc_counitInv_unitInv_window (X U V W : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc U V W)) ⊗≫
            ((𝟙 X ⊗ₘ assoc U V W)) ◁ ((whiskerLeftEquivCounit X (assocCounit U V W)).inv) ⊗≫
            (whiskerLeftEquivUnit X (assocUnit U V W)).inv ▷ ((𝟙 X ⊗ₘ assoc U V W)) ⊗≫
            𝟙 ((𝟙 X ⊗ₘ assoc U V W)) =
    𝟙 ((𝟙 X ⊗ₘ assoc U V W)) ⊗≫
            𝟙 ((𝟙 X ⊗ₘ assoc U V W)) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc U V W)) ⊗≫ ((𝟙 X ⊗ₘ assoc U V W) ◁ (whiskerLeftEquivCounit X (assocCounit U V W)).inv ≫ (α_ ((𝟙 X ⊗ₘ assoc U V W)) ((𝟙 X ⊗ₘ assocInv U V W)) ((𝟙 X ⊗ₘ assoc U V W))).inv ≫ (whiskerLeftEquivUnit X (assocUnit U V W)).inv ▷ (𝟙 X ⊗ₘ assoc U V W)) ⊗≫ 𝟙 ((𝟙 X ⊗ₘ assoc U V W)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc U V W)) ⊗≫ ((ρ_ ((𝟙 X ⊗ₘ assoc U V W))).hom ≫ (λ_ ((𝟙 X ⊗ₘ assoc U V W))).inv) ⊗≫ 𝟙 ((𝟙 X ⊗ₘ assoc U V W)) := by rw [zigzag_inv_of_left_triangle (whiskerLeftEquivUnit X (assocUnit U V W)) (whiskerLeftEquivCounit X (assocCounit U V W))
        (whiskerLeftEquiv_assocUnit_assocCounit_left X U V W)]
    _ = _ := by bicategory

end Cattrace.MonoidalBicategory
