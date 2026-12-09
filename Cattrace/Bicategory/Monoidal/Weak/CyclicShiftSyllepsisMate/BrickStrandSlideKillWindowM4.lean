import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideKillWindowM3
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5cSL

/-!
# The N-window of a type-R strand slide: the Left form brought to the Right form — moves 10–11 of 11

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

This module cites the generic SL-Raᵐ (`whiskerRightEquivCounit_block_assocInv_eq`, namespace `Cattrace.MonoidalBicategory`,
`[MonoidalBicategoryWeak B]`) from the MIRROR directory, `CyclicShiftMirrorSyllepsisMate.Region6f5cSL`: the lemma is generic, and its file
has that path because it is the letterwise mirror of the lower `Region6f5cSL` (SL-La); it imports lower modules only.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

set_option maxHeartbeats 1000000 in
/-- The twin of SL-R through `a•`, block form, at the window `aiNq⁻¹ tTq bkTX`: the partner letter `b_{Q,P}` carried back through `a•_{·,T,X}`, its unit constraint and the block kill `whiskerRightEquivCounit (syllepsis P Q) (T ⊗ X)` in front of `a•_{P⊗Q,T,X}` are the passage of `b_{P,Q}` through `a•` and the kill in the slot `(− ⊗ T) ⊗ X` behind it (`whiskerRightEquivCounit_block_assocInv_eq X T (syllepsis P Q)`, CyclicShiftMirrorSyllepsisMate.Region6f5cSL). -/
theorem strandSlideNWin_window₃ (X P Q T : B) :
    𝟙 ((braid P Q ⊗ₘ 𝟙 (T ⊗ X)) ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
            ((braid P Q ⊗ₘ 𝟙 (T ⊗ X))) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv) ⊗≫
            ((braid P Q ⊗ₘ 𝟙 (T ⊗ X))) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
            (whiskerRightEquivCounit (syllepsis P Q) (T ⊗ X)).hom ▷ (assocInv (P ⊗ Q) T X) ⊗≫
            𝟙 (assocInv (P ⊗ Q) T X) =
    𝟙 ((braid P Q ⊗ₘ 𝟙 (T ⊗ X)) ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
            (tensorIdRight (braid P Q) T X).inv ▷ (assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
            (assocInvNat (braid P Q) (𝟙 T) (𝟙 X)).hom ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
            (assocInv (P ⊗ Q) T X) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) T) X).hom) ⊗≫
            𝟙 (assocInv (P ⊗ Q) T X) := by
  have h := congrArg Iso.hom (Cattrace.MonoidalBicategory.whiskerRightEquivCounit_block_assocInv_eq X T (syllepsis P Q))
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  exact h

/-- Moves 10–11 of the boundary between the Left and the Right form of the N-window: the window `aiNq⁻¹ tTq bkTX` is rewritten to `tTp⁻¹ aiNp kT` by `strandSlideNWin_window₃`; `yU⁻¹` and `aNp tXp FM tTp⁻¹ aiNp` are exchanged. -/
theorem strandSlideNWin_moves₄ (X P Q T : B) :
    𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ◁ ((whiskerRightEquivUnit (assocUnit Q P T) X).inv ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdRight (braid P Q) X T).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((braidInterchange P X Q T).hom ▷ (assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ (braid P Q ⊗ₘ 𝟙 (T ⊗ X))) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ (braid P Q ⊗ₘ 𝟙 (T ⊗ X))) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((whiskerRightEquivCounit (syllepsis P Q) (T ⊗ X)).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) =
    𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdRight (braid P Q) X T).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((braidInterchange P X Q T).hom ▷ (assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid P Q) T X).inv ▷ (assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid P Q) (𝟙 T) (𝟙 X)).hom ▷ ((assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ◁ ((whiskerRightEquivUnit (assocUnit Q P T) X).inv ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) T) X).hom) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ ((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ◁ ((whiskerRightEquivUnit (assocUnit Q P T) X).inv ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((tensorIdRight (braid P Q) X T).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((braidInterchange P X Q T).hom ▷ (assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((𝟙 ((braid P Q ⊗ₘ 𝟙 (T ⊗ X)) ≫ assocInv (Q ⊗ P) T X ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
            ((braid P Q ⊗ₘ 𝟙 (T ⊗ X))) ◁ ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).inv) ⊗≫
            ((braid P Q ⊗ₘ 𝟙 (T ⊗ X))) ◁ ((tensorIdRight (braid Q P) T X).hom ▷ (assocInv (P ⊗ Q) T X)) ⊗≫
            (whiskerRightEquivCounit (syllepsis P Q) (T ⊗ X)).hom ▷ (assocInv (P ⊗ Q) T X) ⊗≫
            𝟙 (assocInv (P ⊗ Q) T X))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)).hom ▷ ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X (P ⊗ Q) T) ◁ ((tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T).hom ▷ (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) ◁ ((_ ◁ (whiskerRightEquivUnit (assocUnit Q P T) X).inv ≫ (𝟙 (((braid P Q ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ⊗≫
            (assocNat (braid P Q) (𝟙 X) (𝟙 T)).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ⊗≫
            (assoc (P ⊗ Q) X T) ◁ ((tensorIdRight (braid P Q) X T).hom ▷ ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ⊗≫
            (assoc (P ⊗ Q) X T) ◁ ((braidInterchange P X Q T).hom ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
            (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdRight (braid P Q) T X).inv ▷ (assocInv (Q ⊗ P) T X)) ⊗≫
            (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocInvNat (braid P Q) (𝟙 T) (𝟙 X)).hom) ⊗≫
            𝟙 (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ▷ _) ▷ (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ◁ ((whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) T) X).hom) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) := by
      conv_lhs => rw [strandSlideNWin_window₃ X P Q T]
      bicategory
    _ = _ := by
      conv_lhs => rw [whisker_exchange]
      bicategory

end BraidedMonoidalBicategory
end Cattrace
