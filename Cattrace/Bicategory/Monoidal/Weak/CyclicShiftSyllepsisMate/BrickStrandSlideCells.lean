import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransport

/-!
# The slide cells of a strand whose block crossing is open, and the two openings

Definitions for the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's
`BRIEF_LA_20261202.md` §2–§3 and CS's ruling of 2026-12-02 "cut by slide type"; interface `BrickTetrahedronWord`). Not specific to the
tetrahedron: any slide `braidNat (𝟙 X) w` of a strand across a word `w` of associators and whiskered crossings splits, by the tensorators, into
the slides `braidNat (𝟙 X) ℓ` across its letters; conjugated by the openings of the block crossing before and after it, each letter slide is one
of the four cells below, and between consecutive letter slides the inserted opening cancels its inverse (`Iso.symm_self_id`) — no frame is
compared outside the four slide identities (`BrickStrandSlideR`, `BrickStrandSlideL`, `BrickStrandSlideA`, `BrickStrandSlideAi`).

A strand `X` crosses three objects; its block crossing is OPEN, i.e. written as the three single crossings with their associators (the hexagon
`hexR` twice), in one of two bracketings:

    L(X; P, Q, T) = a•_{X,P⊗Q,T} ⊙ (a•_{X,P,Q} ⊗ T) ⊙ ((b_{X,P} ⊗ Q) ⊗ T) ⊙ (a_{P,X,Q} ⊗ T) ⊙ ((P ⊗ b_{X,Q}) ⊗ T) ⊙ (a•_{P,Q,X} ⊗ T) ⊙
                      a_{P⊗Q,X,T} ⊙ ((P⊗Q) ⊗ b_{X,T}) ⊙ a•_{P⊗Q,T,X}                     : X ⊗ ((P ⊗ Q) ⊗ T) ⟶ ((P ⊗ Q) ⊗ T) ⊗ X
    R(X; P, Q, T) = a•_{X,P,Q⊗T} ⊙ (b_{X,P} ⊗ (Q⊗T)) ⊙ a_{P,X,Q⊗T} ⊙ (P ⊗ a•_{X,Q,T}) ⊙ (P ⊗ (b_{X,Q} ⊗ T)) ⊙ (P ⊗ a_{Q,X,T}) ⊙
                      (P ⊗ (Q ⊗ b_{X,T})) ⊙ (P ⊗ a•_{Q,T,X}) ⊙ a•_{P,Q⊗T,X}                 : X ⊗ (P ⊗ (Q ⊗ T)) ⟶ (P ⊗ (Q ⊗ T)) ⊗ X

* `strandBlockOpenL X P Q T : b_{X,(P⊗Q)⊗T} ≅ L(X; P, Q, T)` — `hexRVar₁ X (P ⊗ Q) T`, then `hexRVar₁TensorRight X P Q T`;
  `strandBlockOpenR X P Q T : b_{X,P⊗(Q⊗T)} ≅ R(X; P, Q, T)` — `hexRVar₁ X P (Q ⊗ T)`, then `hexRVar₁TensorLeft P X Q T`. These are the two generic
  openings; the openings of `triangleSlideOpenSrc` / `triangleSlideOpenTgt` are `strandBlockOpenL X W Z Y` and `strandBlockOpenR X Y Z W` after the
  unfusion of the triangle's letters.
* The four slide cells: `X`, with its block open, passes ONE letter `ℓ` of a word under `X ⊗ −`; the letter comes out under `− ⊗ X` on the other side
  of the three crossings and the block is open again. The letter types are those of the Yang–Baxter words (the cycle `R, A′, L, A` of SU2's engine):
  - `strandSlideWhiskerRight X P Q T` (type R, letter `b_{P,Q} ⊗ T`): `L(X; Q, P, T) ⟶ L(X; P, Q, T)`;
  - `strandSlideWhiskerLeft X T P Q` (type L, letter `T ⊗ b_{P,Q}`): `R(X; T, Q, P) ⟶ R(X; T, P, Q)`;
  - `strandSlideAssocInv X P Q T` (type A′, letter `a•_{P,Q,T}`): `L(X; P, Q, T) ⟶ R(X; P, Q, T)`;
  - `strandSlideAssoc X P Q T` (type A, letter `a_{P,Q,T}`): `R(X; P, Q, T) ⟶ L(X; P, Q, T)`.

**How the cell lists were obtained.** Each cell is the NORMAL FORM of `(X ⊗ ℓ) ◁ (opening before)⁻¹ ≫ braidNat (𝟙 X) ℓ ≫ (opening after) ▷ (ℓ ⊗ X)`:
the flat cells of the landed letter slide with its hexagon faces cancelled against the hexagon cells of the two openings — a computation, not a
design. For the crossing types R and L the computation is carried out by machine on the ten-letter window (SU2's slide engine, specifications
`os_R.py`, `os_L.py` in hand LA's sandbox): the seventeen flat cells of `slideWhiskerRightFreeBreen` / `slideWhiskerLeftFreeBreen` (Region6fT20b,
Yang–Baxter opened by YB-R / YB-L, SU2's `ENGINE_CELLS.md`) between the six cells of the closing and the six of the opening; the four hexagon pairs
and the six unit/counit pairs cancel, two mates turn the `a`-squares of the letter between unit frames into `a•`-squares (M1
`assocInvNat_eq_counit_counitInv_assocNat`, M1′ `assocNat_inv_unitInv_eq_assocInvNat`), the far move takes its I-form (FM-L / FM-R), and seven
cells remain: the lists below. For the associator types the list is what remains of BRK-A's eleven faces (`slideAssocHexR`, Stay's axiom (1,3)) when
its four hexagon faces `hexR X (P ⊗ Q) T`, `tensorRightIso₃₃ (hexR X P Q) T`, `tensorLeftIso₃₃ P (hexR X Q T)`, `hexR X P (Q ⊗ T)` are cancelled against
the two openings: the four pentagonators and the three `a`-squares at the crossings, the pentagonators re-mated along `a ⊣ a•` into the landed
variations (`pentRev`, `pentVar₁`, `pentVar₂`) so that the frames `a_{X,P⊗Q,T}`, `a_{P⊗Q,T,X}`, … of the hexagons become the `a•`-letters of the open
words; type A′ is the mate of type A (BRK-A′). The two associator lists are written out by hand from that reduction and validated on the letters
(each cell's source letters are in the word; the chain ends at the stated word; Lean accepts the types); their identities are proved in
`BrickStrandSlideA` / `BrickStrandSlideAi`, and a list that fails there is corrected by a re-land of this module with its two users
`BrickTetrahedronWordF`, `BrickTetrahedronWordG`.

Every cell is `Iso.refl _ ≪⊗≫ (cells whiskered into the ten-letter word) ≪⊗≫ Iso.refl _`; besides the Yang–Baxter cell and the far move
(`braidInterchange`) of the two crossing types the cells are frame cells: the naturality of `a` / `a•` at ONE crossing or at the slid letter
(`assocNat`, `assocInvNat`) with the unit constraints `tensorIdLeft` / `tensorIdRight`, the pentagon cells `pentRev`, `pentVar₁`, `pentVar₂`, and
units / counits of `a ⊣ a•` (`assocUnit`, `assocCounit`, `whiskerLeftEquivUnit`). Definitions only. Binders: the four cells
`[BraidedMonoidalBicategoryHexStructWeak B]`, the two openings `[BraidedMonoidalBicategoryWeak B]` (that of `hexRVar₁TensorRight/Left`). Mirror (BB):
the mirror cells with `breenFramedIso` and the hexagon `S`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Cells

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **Type R.** `X`, its block open as `L(X; Q, P, T)`, passes the letter `b_{P,Q} ⊗ T`: `a•` passes the letter (`assocInvNat`), the Yang–Baxter
`tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T` (`PQ · XQ · XP ↦ XP · XQ · PQ` under `− ⊗ T`), `a` passes the letter (`assocNat`,
`tensorIdRight`), the far move `braidInterchange P X Q T` (`b_{P,Q}` past `b_{X,T}`), `a•` passes the letter (`tensorIdRight`, `assocInvNat`).
Obtained by computation: the normal form of `braidNat (𝟙 X) (b_{P,Q} ⊗ T)` between `(strandBlockOpenL X Q P T)⁻¹` and `strandBlockOpenL X P Q T`
(twenty-nine flat cells, twenty-four moves, plan `os_R.py`; module docstring). The identity is `strandSlideWhiskerRight_eq` (BrickStrandSlideR). -/
def strandSlideWhiskerRight (X P Q T : B) :
    (𝟙 X ⊗ₘ (braid P Q ⊗ₘ 𝟙 T)) ≫ assocInv X (Q ⊗ P) T ≫ (assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫
        ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X ≅
      assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫
        (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ ((braid P Q ⊗ₘ 𝟙 T) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 X) (braid P Q) (𝟙 T)) ((assocInv X Q P ⊗ₘ 𝟙 T) ≫ ((braid X Q ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 T) ≫ (assoc Q X P ⊗ₘ 𝟙 T) ≫ ((𝟙 Q ⊗ₘ braid X P) ⊗ₘ 𝟙 T) ≫ (assocInv Q P X ⊗ₘ 𝟙 T) ≫ assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T)
      (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirror X P Q).symm T) (assoc (Q ⊗ P) X T ≫ (𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocNat (braid P Q) (𝟙 X) (𝟙 T)) ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T)
      (whiskerRightIso (tensorIdRight (braid P Q) X T) ((𝟙 (Q ⊗ P) ⊗ₘ braid X T) ≫ assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T)
      (whiskerRightIso (braidInterchange P X Q T) (assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T))
      (whiskerRightIso ((tensorIdRight (braid P Q) T X).symm) (assocInv (Q ⊗ P) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) (assocInvNat (braid P Q) (𝟙 T) (𝟙 X)) ≪⊗≫
    Iso.refl _

/-- **Type L.** `X`, its block open as `R(X; T, Q, P)`, passes the letter `T ⊗ b_{P,Q}`: `a•` passes the letter (`assocInvNat`, `tensorIdLeft`),
the far move `(braidInterchange X P T Q).symm` (`b_{P,Q}` past `b_{X,T}`), `a` passes the letter (`tensorIdLeft`, `assocNat`), the Yang–Baxter
`tensorLeftIso₆₆ T (breenFramedIsoMirror X P Q).symm` (`PQ · XQ · XP ↦ XP · XQ · PQ` under `T ⊗ −`), `a•` passes the letter (`assocInvNat`).
Obtained by computation: the normal form of `braidNat (𝟙 X) (T ⊗ b_{P,Q})` between `(strandBlockOpenR X T Q P)⁻¹` and `strandBlockOpenR X T P Q`
(the twin of type R, plan `os_L.py`; module docstring). The identity is `strandSlideWhiskerLeft_eq` (BrickStrandSlideL). -/
def strandSlideWhiskerLeft (X T P Q : B) :
    (𝟙 X ⊗ₘ (𝟙 T ⊗ₘ braid P Q)) ≫ assocInv X T (Q ⊗ P) ≫ (braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫
        (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X ≅
      assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ (braid X P ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc P X Q) ≫
        (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid X Q)) ≫ (𝟙 T ⊗ₘ assocInv P Q X) ≫ assocInv T (P ⊗ Q) X ≫ ((𝟙 T ⊗ₘ braid P Q) ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 X) (𝟙 T) (braid P Q)) ((braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q))
      (whiskerRightIso (tensorIdLeft X T (braid P Q)) ((braid X T ⊗ₘ 𝟙 (Q ⊗ P)) ≫ assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q))
      (whiskerRightIso ((braidInterchange X P T Q).symm) (assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)))
      (whiskerRightIso ((tensorIdLeft T X (braid P Q)).symm) (assoc T X (Q ⊗ P) ≫ (𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)))
      (whiskerRightIso (assocNat (𝟙 T) (𝟙 X) (braid P Q)) ((𝟙 T ⊗ₘ assocInv X Q P) ≫ (𝟙 T ⊗ₘ (braid X Q ⊗ₘ 𝟙 P)) ≫ (𝟙 T ⊗ₘ assoc Q X P) ≫ (𝟙 T ⊗ₘ (𝟙 Q ⊗ₘ braid X P)) ≫ (𝟙 T ⊗ₘ assocInv Q P X) ≫ assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q))
      (whiskerRightIso (tensorLeftIso₆₆ T (breenFramedIsoMirror X P Q).symm) (assocInv T (Q ⊗ P) X)) ≪⊗≫
    whiskerLeftIso (assocInv X T (P ⊗ Q) ≫ (braid X T ⊗ₘ 𝟙 (P ⊗ Q)) ≫ assoc T X (P ⊗ Q) ≫ (𝟙 T ⊗ₘ assocInv X P Q) ≫ (𝟙 T ⊗ₘ (braid X P ⊗ₘ 𝟙 Q)) ≫ (𝟙 T ⊗ₘ assoc P X Q) ≫ (𝟙 T ⊗ₘ (𝟙 P ⊗ₘ braid X Q)) ≫ (𝟙 T ⊗ₘ assocInv P Q X)) (assocInvNat (𝟙 T) (braid P Q) (𝟙 X)) ≪⊗≫
    Iso.refl _

/-- **Type A′.** `X`, its block open as `L(X; P, Q, T)`, passes the letter `a•_{P,Q,T}`; the block comes out as `R(X; P, Q, T)`. Frame cells only,
crossing by crossing: `pentRev X P Q T`; `a•` passes `b_{X,P}` (`assocInvNat`, `tensorIdRight`); `pentVar₂ P X Q T` inverted after a unit
(`assocUnit P (X ⊗ Q) T`); `a•` passes `b_{X,Q}`; `pentVar₁ P Q X T` and a counit (`assocCounit P (Q ⊗ X) T`); `a•` passes `b_{X,T}`
(`tensorIdLeft`, `assocInvNat`); `pentRev P Q T X` inverted. Obtained as the mate of the type-A list along `X ⊗ a ⊣ X ⊗ a•` and
`a ⊗ X ⊣ a• ⊗ X` (BRK-A′: the slide across `a•` is the mate of the slide across `a`), written out by hand and validated on the letters (module
docstring). The identity is `strandSlideAssocInv_eq` (BrickStrandSlideAi). -/
def strandSlideAssocInv (X P Q T : B) :
    (𝟙 X ⊗ₘ assocInv P Q T) ≫ assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫
        ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≅
      assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫
        (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≫ (assocInv P Q T ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentRev X P Q T) (((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T))
      (whiskerRightIso ((assocInvNat (braid X P) (𝟙 Q) (𝟙 T)).symm) ((assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T))
      (whiskerRightIso (tensorIdRight (braid X P) Q T) (assocInv (P ⊗ X) Q T ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assocInv (P ⊗ X) Q T ≫ (assoc P X Q ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit P (X ⊗ Q) T) (((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)))
      (whiskerRightIso ((pentVar₂ P X Q T).symm) (assocInv P (X ⊗ Q) T ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T))
      (whiskerRightIso ((assocInvNat (𝟙 P) (braid X Q) (𝟙 T)).symm) ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ assocInv P (Q ⊗ X) T)
      (whiskerRightIso (pentVar₁ P Q X T) ((𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)))
      (whiskerRightIso (assocCounit P (Q ⊗ X) T) ((𝟙 P ⊗ₘ assoc Q X T) ≫ assocInv P Q (X ⊗ T) ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ assocInv P Q (X ⊗ T))
      (whiskerRightIso ((tensorIdLeft P Q (braid X T)).symm) (assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T))
      (whiskerRightIso ((assocInvNat (𝟙 P) (𝟙 Q) (braid X T)).symm) (assocInv (P ⊗ Q) T X)) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T))) ((pentRev P Q T X).symm) ≪⊗≫
    Iso.refl _

/-- **Type A.** `X`, its block open as `R(X; P, Q, T)`, passes the letter `a_{P,Q,T}`; the block comes out as `L(X; P, Q, T)`. Frame cells only,
crossing by crossing: a counit inverted (`assocCounit (X ⊗ P) Q T`), `pentRev X P Q T` inverted, the pair `(X ⊗ a) ⊙ (X ⊗ a•)` removed
(`whiskerLeftEquivUnit X (assocUnit P Q T)` inverted); `a` passes `b_{X,P}` (`tensorIdRight`, `assocNat`); `pentVar₂ P X Q T` and a unit inverted
(`assocUnit (P ⊗ X) Q T`); `a` passes `b_{X,Q}`; a counit inverted (`assocCounit P Q (X ⊗ T)`) and `pentVar₁ P Q X T` inverted; `a` passes `b_{X,T}`
(`assocNat`, `tensorIdLeft`); `pentVar₂ P Q T X` and a unit inverted (`assocUnit P (Q ⊗ T) X`). Obtained from BRK-A's eleven faces
(`slideAssocHexR X P Q T`) with the four hexagon faces cancelled against the two openings: the four pentagonators re-mated into `pentRev`,
`pentVar₂`, `pentVar₁`, `pentVar₂` and the three `a`-squares at the crossings; written out by hand and validated on the letters (module docstring).
The identity is `strandSlideAssoc_eq` (BrickStrandSlideA). -/
def strandSlideAssoc (X P Q T : B) :
    (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫
        (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≅
      assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫
        (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T))
      (whiskerRightIso ((assocCounit (X ⊗ P) Q T).symm) ((braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assoc P Q T))
      (whiskerRightIso ((pentRev X P Q T).symm) (assoc (X ⊗ P) Q T ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerRightIso ((whiskerLeftEquivUnit X (assocUnit P Q T)).symm) (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ assoc (X ⊗ P) Q T)
      (whiskerRightIso ((tensorIdRight (braid X P) Q T).symm) (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T))
      (whiskerRightIso ((assocNat (braid X P) (𝟙 Q) (𝟙 T)).symm) (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ X) Q T)
      (whiskerRightIso (pentVar₂ P X Q T) ((𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T))
      (whiskerRightIso ((assocUnit (P ⊗ X) Q T).symm) ((assoc P X Q ⊗ₘ 𝟙 T) ≫ assoc P (X ⊗ Q) T ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T))
      (whiskerRightIso ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).symm) ((𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ assoc P (Q ⊗ X) T ≫ (𝟙 P ⊗ₘ assoc Q X T))
      (whiskerRightIso ((assocCounit P Q (X ⊗ T)).symm) ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T))
      (whiskerRightIso ((pentVar₁ P Q X T).symm) (assoc P Q (X ⊗ T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T)
      (whiskerRightIso ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).symm) ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T)
      (whiskerRightIso (tensorIdLeft P Q (braid X T)) (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T))
      (whiskerRightIso (pentVar₂ P Q T X) (assocInv P (Q ⊗ T) X)) ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ((assocUnit P (Q ⊗ T) X).symm) ≪⊗≫
    Iso.refl _

end Cells

section Openings

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- The opening of `b_{X,(P⊗Q)⊗T}` into `L(X; P, Q, T)`: `hexRVar₁ X (P ⊗ Q) T`, then `hexRVar₁ X P Q` under `− ⊗ T`, letter by letter
(`hexRVar₁TensorRight X P Q T`). -/
def strandBlockOpenL (X P Q T : B) :
    braid X ((P ⊗ Q) ⊗ T) ≅
      assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫
        (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X :=
  hexRVar₁ X (P ⊗ Q) T ≪⊗≫
    whiskerLeftIso (assocInv X (P ⊗ Q) T)
      (whiskerRightIso (hexRVar₁TensorRight X P Q T) (assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)) ≪⊗≫
    Iso.refl _

/-- The opening of `b_{X,P⊗(Q⊗T)}` into `R(X; P, Q, T)`: `hexRVar₁ X P (Q ⊗ T)`, then `hexRVar₁ X Q T` under `P ⊗ −`, letter by letter
(`hexRVar₁TensorLeft P X Q T`). -/
def strandBlockOpenR (X P Q T : B) :
    braid X (P ⊗ (Q ⊗ T)) ≅
      assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫
        (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X :=
  hexRVar₁ X P (Q ⊗ T) ≪⊗≫
    whiskerLeftIso (assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T))
      (whiskerRightIso (hexRVar₁TensorLeft P X Q T) (assocInv P (Q ⊗ T) X)) ≪⊗≫
    Iso.refl _

end Openings

end BraidedMonoidalBicategory
end Cattrace
