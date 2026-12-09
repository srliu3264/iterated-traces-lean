import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideKillCells
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickKillInterchange
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g

/-!
# The N-window of a type-R strand slide: the Left form brought to the Right form — moves 1–3 of 11

Part module of the N-window `strandSlideNWin_left_eq_right` (BrickStrandSlideKillWindow; G1 hand RB, 2026-12-02, with SU2's move engine;
statement and cells: hand CS, BrickStrandSlideKillCells; used by the junction of `lem_cyclic_shift_braiding_syllepsis_compat`), generic in a
symmetric monoidal bicategory and in the letters `X P Q T`. A strand `X`, its block crossing open as `L(X; Q, P, T)`, slides across the letter `b_{P,Q} ⊗ T` whose partner `b_{Q,P}` stands behind the
block (behind a unit pair of `a_{Q,P,T} ⊗ X`); the pair `b_{P,Q}`, `b_{Q,P}` is killed by the syllepsis. `strandSlideNWinRight` slides first
(`strandSlideWhiskerRight X P Q T`) and kills behind the block; `strandSlideNWinLeft` carries the partner back through the last three letters of
the block (BRK-N's left far move past `b_{X,T}`) and kills inside the block, after the slide's Yang–Baxter cell. They are equal: the kill
commutes with the far move (BRK-N) and passes the two associators of the block (SL-R through `a`, its twin through `a•`).
This module: a part of the hom-level move chain from the nine cells of the Left form to the nine cells of the Right form. A move is the
rewrite of a window of consecutive cells by a brick (BRK-N, SL-R, its twin), the cancellation of an inverse pair, or the exchange of two
groups of cells that act on disjoint letters (one `whisker_exchange`); each theorem is a calc through the pinned forms of its moves.

Names of the cells in the docstrings: `s1` and `YB` are the first cell `assocInvNat (𝟙 X) (braid P Q) (𝟙 T)` and the Yang–Baxter cell
`tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T` of the slide; `aNp`, `aiNp` are the passages of `b_{P,Q}` through `a_{·,X,T}` and
`a•_{·,T,X}` (`assocNat`, `assocInvNat`), `aNq`, `aiNq` those of the partner letter `b_{Q,P}`; `tXp tTp tXq tTq` are the unit constraints
`tensorIdRight` of the two letters at `X, T` and at `T, X`; `FM` is the far move `braidInterchange P X Q T`, `FMq` is `braidInterchange Q X P T`;
`yU` is the unit of `a_{Q,P,T} ⊗ X`; `kX`, `kT` are the kills of `b_{P,Q}`, `b_{Q,P}` in the slots `(− ⊗ X) ⊗ T` and `(− ⊗ T) ⊗ X`, `bkXT`, `bkTX`
the block kills `whiskerRightEquivCounit (syllepsis P Q) (X ⊗ T)`, `… (T ⊗ X)`; `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- SL-R at the window `aNq⁻¹ kX`: the partner letter `b_{Q,P}` carried back through `a_{·,X,T}`, then the kill in the slot `(− ⊗ X) ⊗ T` in front of `a_{P⊗Q,X,T}`, is the passage of `b_{P,Q}` through `a`, the two unit constraints and the block kill `whiskerRightEquivCounit (syllepsis P Q) (X ⊗ T)` behind `a` (`whiskerRightEquivCounit_nested_eq`, Region6fT20g; the passage of `b_{Q,P}` cancels). -/
theorem strandSlideNWin_window₁ (X P Q T : B) :
    𝟙 (((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T))) ⊗≫
            (((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid Q P) (𝟙 X) (𝟙 T)).inv) ⊗≫
            (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) X) T).hom ▷ (assoc (P ⊗ Q) X T) ⊗≫
            𝟙 (assoc (P ⊗ Q) X T) =
    𝟙 (((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T))) ⊗≫
            (assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T))) ⊗≫
            (assoc (P ⊗ Q) X T) ◁ ((tensorIdRight (braid P Q) X T).hom ▷ ((braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T)))) ⊗≫
            (assoc (P ⊗ Q) X T ≫ (braid P Q ⊗ₘ 𝟙 (X ⊗ T))) ◁ ((tensorIdRight (braid Q P) X T).hom) ⊗≫
            (assoc (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit (syllepsis P Q) (X ⊗ T)).hom) ⊗≫
            𝟙 (assoc (P ⊗ Q) X T) := by
  have h := congrArg Iso.hom (Cattrace.MonoidalBicategory.whiskerRightEquivCounit_nested_eq (syllepsis P Q) X T)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  have h' : (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) X) T).hom ▷ assoc (P ⊗ Q) X T ≫ (λ_ (assoc (P ⊗ Q) X T)).hom =
      𝟙 _ ⊗≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ◁ (assocNat (braid Q P) (𝟙 X) (𝟙 T)).hom ⊗≫ (assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ (braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T)) ⊗≫
        assoc (P ⊗ Q) X T ◁ ((tensorIdRight (braid P Q) X T).hom ▷ (braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T)) ≫ (braid P Q ⊗ₘ 𝟙 (X ⊗ T)) ◁ (tensorIdRight (braid Q P) X T).hom) ⊗≫ assoc (P ⊗ Q) X T ◁ (whiskerRightEquivCounit (syllepsis P Q) (X ⊗ T)).hom ⊗≫ 𝟙 _ := h
  calc _ = 𝟙 _ ⊗≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ◁ (assocNat (braid Q P) (𝟙 X) (𝟙 T)).inv ⊗≫ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) X) T).hom ▷ assoc (P ⊗ Q) X T ≫ (λ_ (assoc (P ⊗ Q) X T)).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ◁ ((assocNat (braid Q P) (𝟙 X) (𝟙 T)).inv ≫ (assocNat (braid Q P) (𝟙 X) (𝟙 T)).hom) ⊗≫ (assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ (braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T)) ⊗≫
        assoc (P ⊗ Q) X T ◁ ((tensorIdRight (braid P Q) X T).hom ▷ (braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T)) ≫ (braid P Q ⊗ₘ 𝟙 (X ⊗ T)) ◁ (tensorIdRight (braid Q P) X T).hom) ⊗≫ assoc (P ⊗ Q) X T ◁ (whiskerRightEquivCounit (syllepsis P Q) (X ⊗ T)).hom ⊗≫ 𝟙 _ := by
          rw [h']
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory

/-- Moves 1–3 of the boundary between the Left and the Right form of the N-window: `yU⁻¹ aiNq⁻¹ tTq FMq⁻¹ tXq⁻¹ aNq⁻¹` and `s1` are exchanged; `yU⁻¹ aiNq⁻¹ tTq FMq⁻¹ tXq⁻¹ aNq⁻¹` and `YB` are exchanged; the window `aNq⁻¹ kX` is rewritten to `aNp tXp tXq bkXT` by `strandSlideNWin_window₁`. -/
theorem strandSlideNWin_moves₁ (X P Q T : B) :
    𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ◁ ((whiskerRightEquivUnit (assocUnit Q P T) X).inv ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T) ◁ ((braidInterchange Q X P T).inv ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T) ◁ ((tensorIdRight (braid Q P) X T).inv ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid Q P) (𝟙 X) (𝟙 T)).inv ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) =
    𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ◁ ((whiskerRightEquivUnit (assocUnit Q P T) X).inv ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T) ◁ ((braidInterchange Q X P T).inv ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T) ◁ ((tensorIdRight (braid Q P) X T).inv ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T)) ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdRight (braid P Q) X T).hom ▷ ((braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T)) ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (braid P Q ⊗ₘ 𝟙 (X ⊗ T))) ◁ ((tensorIdRight (braid Q P) X T).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((whiskerRightEquivCounit (syllepsis P Q) (X ⊗ T)).hom ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (_ ◁ (𝟙 (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
            (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ◁ ((whiskerRightEquivUnit (assocUnit Q P T) X).inv ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
            (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv) ⊗≫
            (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
            (assoc (Q ⊗ P) X T) ◁ ((braidInterchange Q X P T).inv ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
            (assoc (Q ⊗ P) X T) ◁ ((tensorIdRight (braid Q P) X T).inv ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
            (assocNat (braid Q P) (𝟙 X) (𝟙 T)).inv ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ⊗≫
            𝟙 (((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≫ (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T)) ▷ _) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((_ ◁ (𝟙 (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
            (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ◁ ((whiskerRightEquivUnit (assocUnit Q P T) X).inv ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
            (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv) ⊗≫
            (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
            (assoc (Q ⊗ P) X T) ◁ ((braidInterchange Q X P T).inv ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
            (assoc (Q ⊗ P) X T) ◁ ((tensorIdRight (braid Q P) X T).inv ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
            (assocNat (braid Q P) (𝟙 X) (𝟙 T)).inv ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ⊗≫
            𝟙 (((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≫ (tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ _)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) X) T).hom ▷ (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ◁ ((whiskerRightEquivUnit (assocUnit Q P T) X).inv ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T) ◁ ((braidInterchange Q X P T).inv ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T) ◁ ((tensorIdRight (braid Q P) X T).inv ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((𝟙 (((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (braid Q P ⊗ₘ (𝟙 X ⊗ₘ 𝟙 T))) ⊗≫
            (((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid Q P) (𝟙 X) (𝟙 T)).inv) ⊗≫
            (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) X) T).hom ▷ (assoc (P ⊗ Q) X T) ⊗≫
            𝟙 (assoc (P ⊗ Q) X T)) ▷ ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [strandSlideNWin_window₁ X P Q T]
      bicategory

end BraidedMonoidalBicategory
end Cattrace
