import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideCells

/-!
# The kill window on a type-R strand slide: the two forms (definitions)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; `REMAINING_20261202.md` §4c, the BRK-N rewrite of block B1 in
the new order). Generic in `X P Q T`. A strand `X` with its block crossing open as `L(X; Q, P, T)` (`BrickStrandSlideCells`) meets the letter
`b_{P,Q} ⊗ T` under `X ⊗ −`; behind the block stand the unit pair `(a_{Q,P,T} ⊗ X) ⊙ (a•_{Q,P,T} ⊗ X)` and the partner letter `(b_{Q,P} ⊗ T) ⊗ X`.
Both cells below end at `L(X; P, Q, T)`: the pair `b_{P,Q}`, `b_{Q,P}` is killed by `syllepsis P Q`.

* `strandSlideNWinRight X P Q T` — the slide `strandSlideWhiskerRight X P Q T` (Yang–Baxter cell, then the far move `braidInterchange P X Q T` of
  `b_{P,Q}` past `b_{X,T}`), the unit pair removed, the kill in the slot `(− ⊗ T) ⊗ X`, behind the block.
* `strandSlideNWinLeft X P Q T` — the partner letter comes forward instead: the unit pair removed, `a•` and `a` pass `b_{Q,P}` around the far move
  `(braidInterchange Q X P T).symm` of `b_{X,T}` past `b_{Q,P}` (BRK-N's left far move), then the first cell and the Yang–Baxter cell of the slide,
  and the kill in the slot `(− ⊗ X) ⊗ T` (inside the block).

Their equality `strandSlideNWin_left_eq_right` is BRK-N (`braid_kill_through_interchange_left_eq P Q X T`) in the slide's frames
(`BrickStrandSlideKillWindow`). The abbrevs `strandOpenL`, `strandOpenR` name the two open block crossings of `BrickStrandSlideCells`. Definitions
only. Mirror (BB): the mirror cells with `breenFramedIso`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `L(X; P, Q, T)`: the block crossing of `X` with `(P ⊗ Q) ⊗ T`, open (the hexagon `R` twice). -/
abbrev strandOpenL (X P Q T : B) : X ⊗ ((P ⊗ Q) ⊗ T) ⟶ ((P ⊗ Q) ⊗ T) ⊗ X :=
  assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X

/-- `R(X; P, Q, T)`: the block crossing of `X` with `P ⊗ (Q ⊗ T)`, open. -/
abbrev strandOpenR (X P Q T : B) : X ⊗ (P ⊗ (Q ⊗ T)) ⟶ (P ⊗ (Q ⊗ T)) ⊗ X :=
  assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X

/-- The slide of `X` across `b_{P,Q} ⊗ T`, then the kill of `b_{P,Q}`, `b_{Q,P}` behind the block (slot `(− ⊗ T) ⊗ X`). -/
def strandSlideNWinRight (X P Q T : B) :
    (𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ strandOpenL X Q P T ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≅
      strandOpenL X P Q T :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (strandSlideWhiskerRight X P Q T) ((assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X)) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit Q P T) X).symm) (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) T) X) ≪⊗≫
    Iso.refl _

/-- The same with BRK-N's left far move: the partner letter `b_{Q,P}` passes `b_{X,T}` first, then the Yang–Baxter cell, then the kill
inside the block (slot `(− ⊗ X) ⊗ T`). -/
def strandSlideNWinLeft (X P Q T : B) :
    (𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ strandOpenL X Q P T ≫ (assoc Q P T ⊗ₘ 𝟙 X) ≫ (assocInv Q P T ⊗ₘ 𝟙 X) ≫ ((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) ≅
      strandOpenL X P Q T :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) (whiskerRightIso ((whiskerRightEquivUnit (assocUnit Q P T) X).symm) (((braid Q P ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) ((assocInvNat (braid Q P) (𝟙 T) (𝟙 X)).symm) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T)) (whiskerRightIso (tensorIdRight (braid Q P) T X) (assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T) (whiskerRightIso ((braidInterchange Q X P T).symm) (assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T) (whiskerRightIso ((tensorIdRight (braid Q P) X T).symm) ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T)) (whiskerRightIso ((assocNat (braid Q P) (𝟙 X) (𝟙 T)).symm) ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)) ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ ((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T) (((braid Q P ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T)) (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis P Q) X) T) (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    Iso.refl _

end BraidedMonoidalBicategory
end Cattrace
