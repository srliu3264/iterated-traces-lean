import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Glue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Fold
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Bridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RS.Core

/-!
# The right START junction fold (R-S): `rcr_start_junction_of`

The skeleton that folds the erase+sort emitter's output on the instance `RS/rcr_start_junction_input.py` (RA/NOTES.md §2, §5) into the
hypothesis `hRS` of `rightComposite_closed_core_of` (`…Closed.Assembly`). R-S is a hand-cut instance: both sides begin with
frame-conversion casts (the hand's `hsRAssemblyStart ≫ hsRADict0`; conn''s sequentializations, unitor casts and `topSinkUnnest⁻¹`) between
the frame `openFrameR (𝟙 X)` and the engine's start word `hsRAWord0`, and continue as engine routes from `hsRAWord0` to `rcrS0`: the
ins-run `rcl1A` and the bridge on the left, conn' read as 11 engine moves (`Rroute`) on the right. `RSSquares` is the package the emitter
delivers: the two frame facts (`hand_start`: the hand's start block IS the cast of `openFrameR (𝟙 X) = hsRAWord0`; `gen_start`: the
generated side's start, the right-hand side of `rcr_start_boundary`, IS that cast followed by `Rroute`), and the two chained κ-squares of
the engine routes in es_fold.py's cast form, `(chain) ≫ κe.hom = κs.hom ≫ eqToHom hZ` with one `hZ : Z₀ = Z₁` (the insertions are
carried into the κ-runs; the designer, 2026-10-30 23:20Z).
The fields `left`, `right` are stated in the flat form the emitter proves (es_fold.py's `hL`, `hR`); the fold opens `rcl1A` and
`rcrS0_bridge` itself (`simp only [rcl1A, rcrS0_bridge, Iso.trans_hom, Category.assoc]`). `rcr_start_junction_of` is the fold; `rcr_start_junction_of_castConj` the same with the engine routes conjugate to one Σ-word. The one named
`sorry`, `rcrRS_squares`, is the emitter's output (node `lem_right_start_junction`); re-landed proof-only when the emitter has run.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- The emitter's output for R-S (the shape assumed; RA/fold/NOTES_FOLD.md). -/
structure RSSquares (d : TwoDualizableData A) (M N P : A ⟶ A) where
  /-- conn' read as the engine route `hsRAWord0 ≅ rcrS0` (RS/rcr_start_junction_input.py, RIGHT: 11 moves) -/
  Rroute : hsRAWord0 d M N P ≅ rcrS0 d M N P
  /-- the frame and the hand word are the same 1-cell under the quasistrict casts -/
  hW : openFrameR d M N P (𝟙 (A ⊗ d.dual)) = hsRAWord0 d M N P
  /-- the hand's start block (HAND_LEFT rows 1–2: coherence and the κ-type dictionary cells) is that cast -/
  hand_start : (hsRAssemblyStart d M N P).hom ≫ (hsRADict0 d M N P).hom = eqToHom hW
  /-- the generated side's start (the right-hand side of `rcr_start_boundary`) is the cast followed by conn''s engine route (HAND_RIGHT) -/
  gen_start :
    ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (rcrWplusPre d N P ◁ ((topSinkUnnest A d.dual d.coevDual).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (rcrS0 d M N P) = eqToHom hW ≫ Rroute.hom
  /-- the sorted block form of `hsRAWord0` -/
  Z₀ : unitObj B ⟶ unitObj B
  /-- the sorted block form of `rcrS0` -/
  Z₁ : unitObj B ⟶ unitObj B
  /-- `κ(hsRAWord0)` -/
  κs : hsRAWord0 d M N P ≅ Z₀
  /-- `κ(rcrS0)` -/
  κe : rcrS0 d M N P ≅ Z₁
  /-- the two block forms are the same 1-cell (the cast squares' end equalities composed; ONE field, the two sides' `eqToHom hZ`
  may carry different proof terms) -/
  hZ : Z₀ = Z₁
  /-- the hand side's engine route (`rcl1A` then the bridge), chained, in the flat form the emitter proves: the 26 cells of
  `CELLS_LEFT` (RS/rcr_start_junction_input.py) -/
  left :
    ((rcl1AStep1 d M N P).hom ≫
      (rcl1AStep2 d M N P).hom ≫
      (rcl1AStep3 d M N P).hom ≫
      (rcl1AStep4 d M N P).hom ≫
      (rcbStep1 d M N P).hom ≫
      (rcbStep2 d M N P).hom ≫
      (rcbStep3 d M N P).hom ≫
      (rcbStep4 d M N P).hom ≫
      (rcbStep5 d M N P).hom ≫
      (rcbStep6 d M N P).hom ≫
      (rcbStep7 d M N P).hom ≫
      (rcbStep8 d M N P).hom ≫
      (rcbStep9 d M N P).hom ≫
      (rcbStep10 d M N P).hom ≫
      (rcbStep11 d M N P).hom ≫
      (rcbStep12 d M N P).hom ≫
      (rcbStep13 d M N P).hom ≫
      (rcbStep14 d M N P).hom ≫
      (rcbStep15 d M N P).hom ≫
      (rcbStep16 d M N P).hom ≫
      (rcbStep17 d M N P).hom ≫
      (rcbStep18 d M N P).hom ≫
      (rcbStep19 d M N P).hom ≫
      (rcbStep20 d M N P).hom ≫
      (rcbStep21 d M N P).hom ≫
      (rcbStep22 d M N P).hom) ≫ κe.hom =
      κs.hom ≫ eqToHom hZ
  /-- conn''s engine route, chained -/
  right : Rroute.hom ≫ κe.hom = κs.hom ≫ eqToHom hZ

/-- **The fold of R-S**: the START junction from the emitter's package (`rcr_start_junction`'s statement, `…Closed.Assembly`). -/
theorem rcr_start_junction_of (d : TwoDualizableData A) (M N P : A ⟶ A) (sq : RSSquares d M N P) :
    (hsRAssemblyStart d M N P).hom ≫ (hsRADict0 d M N P).hom ≫ (rcl1A d M N P).hom ≫ (rcrS0_bridge d M N P).hom =
      ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (rcrWplusPre d N P ◁ ((topSinkUnnest A d.dual d.coevDual).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (rcrS0 d M N P) := by
  have hEng : (rcl1A d M N P).hom ≫ (rcrS0_bridge d M N P).hom = sq.Rroute.hom := by
    have h := (cancel_mono sq.κe.hom).1 (sq.left.trans sq.right.symm)
    simp only [rcl1A, rcrS0_bridge, Iso.trans_hom, Category.assoc]
    exact h
  rw [sq.gen_start, ← hEng]
  conv_lhs => rw [← Category.assoc]
  rw [sq.hand_start]

/-- The fold with the engine routes in the `CastConj` form (both conjugate to one Σ-word `K` between the block forms). -/
theorem rcr_start_junction_of_castConj (d : TwoDualizableData A) (M N P : A ⟶ A)
    (Rroute : hsRAWord0 d M N P ≅ rcrS0 d M N P) (hW : openFrameR d M N P (𝟙 (A ⊗ d.dual)) = hsRAWord0 d M N P)
    (hand_start : (hsRAssemblyStart d M N P).hom ≫ (hsRADict0 d M N P).hom = eqToHom hW)
    (gen_start :
      ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (rcrWplusPre d N P ◁ ((topSinkUnnest A d.dual d.coevDual).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (rcrS0 d M N P) = eqToHom hW ≫ Rroute.hom)
    {Z₀ Z₁ : unitObj B ⟶ unitObj B} (K : Z₀ ⟶ Z₁) (hL : CastConj K ((rcl1A d M N P).hom ≫ (rcrS0_bridge d M N P).hom))
    (hR : CastConj K Rroute.hom) :
    (hsRAssemblyStart d M N P).hom ≫ (hsRADict0 d M N P).hom ≫ (rcl1A d M N P).hom ≫ (rcrS0_bridge d M N P).hom =
      ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (rcrWplusPre d N P ◁ ((topSinkUnnest A d.dual d.coevDual).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (rcrS0 d M N P) := by
  have hEng : (rcl1A d M N P).hom ≫ (rcrS0_bridge d M N P).hom = Rroute.hom := CastConj.square_of_castConj hL hR
  rw [gen_start, ← hEng]
  conv_lhs => rw [← Category.assoc]
  rw [hand_start]

/-- **The emitter's output for R-S** (node `lem_right_start_junction`; RS/rcr_start_junction_input.py, RS/TABLE.md): the two frame facts
and the κ-squares of the two engine routes — LEFT the ins-run `rcl1A` (two `box_insert` DUALITY steps, two `box_open` casts) and the 22
bridge steps (casts, four CAST_OPEN, five Σ's of `E8` past the N-block), RIGHT conn' as 11 moves (the hexagon split, Σ(E8, N) as
`top_src_top_box`, the crossing moves as casts, `cyca` past `P` a CAST_SIGMACROSS, the two insertions and openings); after erasure the four
Σ's of `E8` past the opened pairs are the insertions' naturality (E2/C5), leaving Σ(N, E8) and the two insertions on both sides, carried
into the κ-runs (the block forms `Z₀ = Z₁`).
Re-landed proof-only with the emitted structure when the emitter has run. -/
theorem rcrRS_squares (d : TwoDualizableData A) (M N P : A ⟶ A) : Nonempty (RSSquares d M N P) :=
  ⟨{ Rroute := rcl1A d M N P ≪≫ rcrS0_bridge d M N P
     hW := RSCore.rs_hW d M N P
     hand_start := RSCore.rs_hand_start d M N P
     gen_start := RSCore.rs_gen_start d M N P
     Z₀ := rcrS0 d M N P
     Z₁ := rcrS0 d M N P
     κs := rcl1A d M N P ≪≫ rcrS0_bridge d M N P
     κe := Iso.refl _
     hZ := rfl
     left := by
       simp only [rcl1A, rcrS0_bridge, Iso.trans_hom, Category.assoc, Iso.refl_hom, Category.comp_id, eqToHom_refl]
     right := by simp only [Iso.refl_hom, Category.comp_id, eqToHom_refl] }⟩

end TwoDualizableData

end Cattrace
