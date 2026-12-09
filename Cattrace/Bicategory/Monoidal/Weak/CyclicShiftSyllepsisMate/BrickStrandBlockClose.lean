import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandBlockCloseM2

/-!
# The closing of an R-open block: the path form is the strand form

Brick (G1 hand RB2, 2026-12-02, with SU2's move engine; used by `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, HEAD block, the
normal form of the `P'`-side, Region6f5a, at the letters `X P Q T = S S' R' R`), generic in a braided monoidal bicategory and in the
letters `X P Q T`, stated on the bare window: the seven letters `a•_{X,P,Q⊗T} ⊙ (b_{X,P} ⊗ (Q⊗T)) ⊙ a_{P,X,Q⊗T} ⊙ (P ⊗ a•_{X,Q,T}) ⊙
(P ⊗ (b_{X,Q} ⊗ T)) ⊙ (P ⊗ a_{Q,X,T}) ⊙ (P ⊗ (Q ⊗ b_{X,T}))`. A strand `X` crosses `P`, `Q`, `T` one by one, in the bracketing `R(X; P, Q, T)` without its last two letters. A path closes the three
crossings into the block crossing `b_{X,P⊗(Q⊗T)}` by its own cells: the hexagon `(tensorLeftIso₃₃ P (hexR X Q T))⁻¹` with the counit of
`P ⊗ a_{X,Q,T}`, the inverse counit of `a_{P,Q⊗T,X}`, the hexagon `(hexR X P (Q ⊗ T))⁻¹` with the counit of `a_{X,P,Q⊗T}` and the inverse unit of
`a_{P,Q⊗T,X}` (the cells of `cyclicShiftRCoreSuffixA`, `cyclicShiftRCoreSuffixBL` in the `P'`-side of the cyclic-shift identity). The same
2-cell is: the inverse counits of `P ⊗ a_{Q,T,X}` and of `a_{P,Q⊗T,X}` inserting the two missing letters of `R(X; P, Q, T)` with their partners,
then the canonical closing `(strandBlockOpenR X P Q T)⁻¹`. A path that closes the block in this way and opens it again by
`strandBlockOpenR X P Q T` (the strand slides do) therefore only inserts the two pairs: the hexagons are never applied.
`strandBlockCloseR` is the strand form (three cells), `strandBlockCloseRPath` the path form (six cells), both
`… ≅ b_{X,P⊗(Q⊗T)} ⊙ a_{P,Q⊗T,X} ⊙ (P ⊗ a_{Q,T,X})`; `strandBlockCloseR_hom_eq_Path` is the equation of 2-cells
(6 moves, BrickStrandBlockCloseM1–M2), `strandBlockCloseR_eq_Path` the equation of isomorphisms.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The closing of the open block in strand form: the inverse counits of `P ⊗ a_{Q,T,X}` and of `a_{P,Q⊗T,X}` insert the last two letters of `R(X; P, Q, T)` with their partners, then `(strandBlockOpenR X P Q T)⁻¹`. -/
def strandBlockCloseR (X P Q T : B) :
    assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≅
    braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ((whiskerLeftEquivCounit P (assocCounit Q T X)).symm) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) (whiskerRightIso ((assocCounit P (Q ⊗ T) X).symm) ((𝟙 P ⊗ₘ assoc Q T X))) ≪⊗≫
    whiskerRightIso ((strandBlockOpenR X P Q T).symm) (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ≪⊗≫
    Iso.refl _

/-- The closing of the open block in path form: the hexagon `(tensorLeftIso₃₃ P (hexR X Q T))⁻¹`, the counit of `P ⊗ a_{X,Q,T}`, the inverse counit of `a_{P,Q⊗T,X}`, the hexagon `(hexR X P (Q ⊗ T))⁻¹`, the counit of `a_{X,P,Q⊗T}`, the inverse unit of `a_{P,Q⊗T,X}`. -/
def strandBlockCloseRPath (X P Q T : B) :
    assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≅
    braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ((tensorLeftIso₃₃ P (hexR X Q T)).symm) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) (whiskerRightIso (whiskerLeftEquivCounit P (assocCounit X Q T)) ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X))) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T))) (whiskerRightIso ((assocCounit P (Q ⊗ T) X).symm) ((𝟙 P ⊗ₘ assoc Q T X))) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T)) (whiskerRightIso ((hexR X P (Q ⊗ T)).symm) (assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ≪⊗≫
    whiskerRightIso (assocCounit X P (Q ⊗ T)) (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ≪⊗≫
    whiskerLeftIso (braid X (P ⊗ (Q ⊗ T))) (whiskerRightIso ((assocUnit P (Q ⊗ T) X).symm) (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ≪⊗≫
    Iso.refl _

/-- **The closing of an R-open block.** The strand form of the closing equals the path form. At the level of 2-cells, both sides as `⊗≫` blocks on the bare window: the form a word cites by a literal `rw` after
one coherence step that frames the window by the word's remaining letters. -/
theorem strandBlockCloseR_hom_eq_Path (X P Q T : B) :
    𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (strandBlockOpenR X P Q T).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
        𝟙 (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) =
    𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T))) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T)) ◁ ((hexR X P (Q ⊗ T)).inv ▷ (assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocCounit X P (Q ⊗ T)).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
        (braid X (P ⊗ (Q ⊗ T))) ◁ ((assocUnit P (Q ⊗ T) X).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        𝟙 (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) :=
  (strandBlockCloseR_moves₁ X P Q T).trans ((strandBlockCloseR_moves₂ X P Q T))

set_option maxHeartbeats 1000000 in
/-- **The closing of an R-open block.** The strand form of the closing equals the path form. -/
theorem strandBlockCloseR_eq_Path (X P Q T : B) : strandBlockCloseR X P Q T = strandBlockCloseRPath X P Q T := by
  unfold strandBlockCloseR strandBlockCloseRPath
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.refl_hom, 
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  calc _ = 𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (strandBlockOpenR X P Q T).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
        𝟙 (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) := by bicategory
    _ = 𝟙 (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ◁ ((tensorLeftIso₃₃ P (hexR X Q T)).inv) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T)) ◁ ((whiskerLeftEquivCounit P (assocCounit X Q T)).hom ▷ ((𝟙 P ⊗ₘ braid X (Q ⊗ T)) ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ braid X (Q ⊗ T))) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocInv X P (Q ⊗ T)) ◁ ((hexR X P (Q ⊗ T)).inv ▷ (assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        (assocCounit X P (Q ⊗ T)).hom ▷ (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
        (braid X (P ⊗ (Q ⊗ T))) ◁ ((assocUnit P (Q ⊗ T) X).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X))) ⊗≫
        𝟙 (braid X (P ⊗ (Q ⊗ T)) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X)) := strandBlockCloseR_hom_eq_Path X P Q T
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
