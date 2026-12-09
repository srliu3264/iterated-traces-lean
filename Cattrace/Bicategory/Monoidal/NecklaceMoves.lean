import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.CoherentDualPair

/-!
# Moves of necklace words: the generic cells of the openings of `def_3_fold_twisting_gamma1`, `_gamma2`

DAG nodes `def_3_fold_twisting_gamma1`, `def_3_fold_twisting_gamma2` (bricks (B1)-(B6) and the stages (1), (2),
(4), (1'), (2')): the cells that move the boxes of a necklace word of `B(I, I)` past one another, stated once for
arbitrary strands, so that the generated stage modules only instantiate and whisker them. A *stacking*
`[x₁, …, xₙ]` (bottom to top) is the right-bracketed 0-cell `x₁ ⊗ (x₂ ⊗ (… ⊗ xₙ))`; an *event* at depth `k` is a
1-cell on the sub-stacking from position `k`, whiskered by `𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (… ⊗ₘ −))`; the canonical events are
* a box `f : X → X'` on the strand at depth `k`: `f ⊗ₘ 𝟙 R` (`R` the stacking above; `f` alone at the top);
* a source `S : I → z₁ ⊗ z₂` inserted at the bottom of the sub-stacking `R`: `L•_R ⊙ (S ⊗ U_R) ⊙ a_{z₁,z₂,R}`
  (`R•_x ⊙ (U_x ⊗ S)` for an insertion above the last strand `x`, `S` alone into the empty stacking);
* a sink `F : y₁ ⊗ y₂ → I` on the two strands at the bottom of the sub-stacking `[y₁, y₂] ++ R`:
  `a•_{y₁,y₂,R} ⊙ (F ⊗ U_R) ⊙ L_R` (`(U_x ⊗ F) ⊙ R_x` when the pair is on top of `x`, `F` alone when it is the
  whole stacking).

* `tlComp₂₂`, `tlComp₁₂`, … : a rewriting of a composite of events at depth `k + 1` whiskered to depth `k`
  (the tensorator `tensorLeftComp` on both sides).
* `srcBottomPast S E`, `sinkBottomPast F E`: a bottom source, resp. bottom sink, commuted with an event `E` on
  the strands above it ((B2), (B3) of the nodes: the naturality of `L•`, `L` at `E`, the interchange
  `blockInterchange`, the naturality of `a`, `a•` and the unit constraint); a box at depth `k` commutes with an
  event above it by `blockInterchange` itself.
* `pentRevShift`, `middleTwoUnitorRev`: two further forms of the pentagonator and of Stay's `μ`.
* `TwoDualizableData.lowerTriangleOpen d R`, `upperTriangleOpen d R`: the lower triangle `T_A ⊗ U_R` and the upper
  triangle `T*_A ⊗ U_R` on a strand `A` with the stacking `R` above, rewritten into a canonical source event
  followed by a canonical sink event (stage (1) of the nodes, the opening of `X_T`, `X_{T*}`; the cells (k2)-(k5)
  of `def_shadow_rearrangement_either_side` in the forms `lunitInvTensor`, `assocInvNat`, the pentagon variants,
  `middleTwoUnitorMirror`, `leftTwoUnitorAssocInv`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-! ### Depth whiskering -/

/-- `𝟙 X ⊗ −` on a 2-cell between two single events. -/
abbrev tlWhisk (X : B) {Y Z : B} {a a' : Y ⟶ Z} (h : a ≅ a') : 𝟙 X ⊗ₘ a ≅ 𝟙 X ⊗ₘ a' :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) h)

/-- `𝟙 X ⊗ −` on a rewriting of two events into two: the tensorator on both sides. -/
def tlComp₂₂ (X : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (h : a ≫ b ≅ a' ≫ b') : (𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ b) ≅ (𝟙 X ⊗ₘ a') ≫ (𝟙 X ⊗ₘ b') :=
  tensorLeftComp X a b ≪≫ tlWhisk X h ≪≫ (tensorLeftComp X a' b').symm

/-- `𝟙 X ⊗ −` on a rewriting of one event into two. -/
def tlComp₁₂ (X : B) {Y Z' W : B} {a : Y ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (h : a ≅ a' ≫ b') :
    𝟙 X ⊗ₘ a ≅ (𝟙 X ⊗ₘ a') ≫ (𝟙 X ⊗ₘ b') :=
  tlWhisk X h ≪≫ (tensorLeftComp X a' b').symm

/-- `𝟙 X ⊗ −` on a rewriting of two events into one. -/
def tlComp₂₁ (X : B) {Y Z W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {c : Y ⟶ W} (h : a ≫ b ≅ c) :
    (𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ b) ≅ 𝟙 X ⊗ₘ c :=
  tensorLeftComp X a b ≪≫ tlWhisk X h

/-- `𝟙 X ⊗ −` on a rewriting of three events into three. -/
def tlComp₃₃ (X : B) {Y Z₁ Z₂ Z₁' Z₂' W : B} {a : Y ⟶ Z₁} {b : Z₁ ⟶ Z₂} {c : Z₂ ⟶ W}
    {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'} {c' : Z₂' ⟶ W} (h : a ≫ b ≫ c ≅ a' ≫ b' ≫ c') :
    (𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ b) ≫ (𝟙 X ⊗ₘ c) ≅ (𝟙 X ⊗ₘ a') ≫ (𝟙 X ⊗ₘ b') ≫ (𝟙 X ⊗ₘ c') :=
  tensorLeftComp₃ X a b c ≪≫ tlWhisk X h ≪≫ (tensorLeftComp₃ X a' b' c').symm

/-- `𝟙 X ⊗ −` on a rewriting of two events into three. -/
def tlComp₂₃ (X : B) {Y Z Z₁' Z₂' W : B} {a : Y ⟶ Z} {b : Z ⟶ W}
    {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'} {c' : Z₂' ⟶ W} (h : a ≫ b ≅ a' ≫ b' ≫ c') :
    (𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ b) ≅ (𝟙 X ⊗ₘ a') ≫ (𝟙 X ⊗ₘ b') ≫ (𝟙 X ⊗ₘ c') :=
  tensorLeftComp X a b ≪≫ tlWhisk X h ≪≫ (tensorLeftComp₃ X a' b' c').symm

/-- `𝟙 X ⊗ −` on a rewriting of three events into two. -/
def tlComp₃₂ (X : B) {Y Z₁ Z₂ Z' W : B} {a : Y ⟶ Z₁} {b : Z₁ ⟶ Z₂} {c : Z₂ ⟶ W}
    {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (h : a ≫ b ≫ c ≅ a' ≫ b') :
    (𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ b) ≫ (𝟙 X ⊗ₘ c) ≅ (𝟙 X ⊗ₘ a') ≫ (𝟙 X ⊗ₘ b') :=
  tensorLeftComp₃ X a b c ≪≫ tlWhisk X h ≪≫ (tensorLeftComp X a' b').symm

/-- `𝟙 X ⊗ −` on a rewriting of one event into three. -/
def tlComp₁₃ (X : B) {Y Z₁' Z₂' W : B} {a : Y ⟶ W} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'} {c' : Z₂' ⟶ W}
    (h : a ≅ a' ≫ b' ≫ c') : 𝟙 X ⊗ₘ a ≅ (𝟙 X ⊗ₘ a') ≫ (𝟙 X ⊗ₘ b') ≫ (𝟙 X ⊗ₘ c') :=
  tlWhisk X h ≪≫ (tensorLeftComp₃ X a' b' c').symm

/-- `𝟙 X ⊗ −` on a rewriting of three events into one. -/
def tlComp₃₁ (X : B) {Y Z₁ Z₂ W : B} {a : Y ⟶ Z₁} {b : Z₁ ⟶ Z₂} {c : Z₂ ⟶ W} {d : Y ⟶ W}
    (h : a ≫ b ≫ c ≅ d) : (𝟙 X ⊗ₘ a) ≫ (𝟙 X ⊗ₘ b) ≫ (𝟙 X ⊗ₘ c) ≅ 𝟙 X ⊗ₘ d :=
  tensorLeftComp₃ X a b c ≪≫ tlWhisk X h

/-- `− ⊗ 𝟙 W` on a 2-cell between two single events. -/
abbrev trWhisk {Y Z : B} {a a' : Y ⟶ Z} (h : a ≅ a') (W : B) : a ⊗ₘ 𝟙 W ≅ a' ⊗ₘ 𝟙 W :=
  (tensorFun B).map₂Iso (Iso.prod h (Iso.refl (𝟙 W)))

/-- `− ⊗ 𝟙 W` on a rewriting of two events into two. -/
def trComp₂₂ {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b') (W : B) : (a ⊗ₘ 𝟙 W) ≫ (b ⊗ₘ 𝟙 W) ≅ (a' ⊗ₘ 𝟙 W) ≫ (b' ⊗ₘ 𝟙 W) :=
  tensorRightComp a b W ≪≫ trWhisk h W ≪≫ (tensorRightComp a' b' W).symm

/-- `− ⊗ 𝟙 W` on a rewriting of one event into two. -/
def trComp₁₂ {Y Z' V : B} {a : Y ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} (h : a ≅ a' ≫ b') (W : B) :
    a ⊗ₘ 𝟙 W ≅ (a' ⊗ₘ 𝟙 W) ≫ (b' ⊗ₘ 𝟙 W) :=
  trWhisk h W ≪≫ (tensorRightComp a' b' W).symm

/-- `− ⊗ 𝟙 W` on a rewriting of two events into one. -/
def trComp₂₁ {Y Z V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {c : Y ⟶ V} (h : a ≫ b ≅ c) (W : B) :
    (a ⊗ₘ 𝟙 W) ≫ (b ⊗ₘ 𝟙 W) ≅ c ⊗ₘ 𝟙 W :=
  tensorRightComp a b W ≪≫ trWhisk h W

/-- `− ⊗ 𝟙 W` on a rewriting of three events into three. -/
def trComp₃₃ {Y Z₁ Z₂ Z₁' Z₂' V : B} {a : Y ⟶ Z₁} {b : Z₁ ⟶ Z₂} {c : Z₂ ⟶ V}
    {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'} {c' : Z₂' ⟶ V} (h : a ≫ b ≫ c ≅ a' ≫ b' ≫ c') (W : B) :
    (a ⊗ₘ 𝟙 W) ≫ (b ⊗ₘ 𝟙 W) ≫ (c ⊗ₘ 𝟙 W) ≅ (a' ⊗ₘ 𝟙 W) ≫ (b' ⊗ₘ 𝟙 W) ≫ (c' ⊗ₘ 𝟙 W) :=
  tensorRightComp₃ a b c W ≪≫ trWhisk h W ≪≫ (tensorRightComp₃ a' b' c' W).symm

/-- `− ⊗ 𝟙 W` on a rewriting of one event into three. -/
def trComp₁₃ {Y Z₁' Z₂' V : B} {a : Y ⟶ V} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'} {c' : Z₂' ⟶ V}
    (h : a ≅ a' ≫ b' ≫ c') (W : B) : a ⊗ₘ 𝟙 W ≅ (a' ⊗ₘ 𝟙 W) ≫ (b' ⊗ₘ 𝟙 W) ≫ (c' ⊗ₘ 𝟙 W) :=
  trWhisk h W ≪≫ (tensorRightComp₃ a' b' c' W).symm

/-- `− ⊗ 𝟙 W` on a rewriting of three events into one. -/
def trComp₃₁ {Y Z₁ Z₂ V : B} {a : Y ⟶ Z₁} {b : Z₁ ⟶ Z₂} {c : Z₂ ⟶ V} {d : Y ⟶ V}
    (h : a ≫ b ≫ c ≅ d) (W : B) : (a ⊗ₘ 𝟙 W) ≫ (b ⊗ₘ 𝟙 W) ≫ (c ⊗ₘ 𝟙 W) ≅ d ⊗ₘ 𝟙 W :=
  tensorRightComp₃ a b c W ≪≫ trWhisk h W

/-- `− ⊗ 𝟙 W` on a rewriting of two events into three. -/
def trComp₂₃ {Y Z Z₁' Z₂' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'} {c' : Z₂' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b' ≫ c') (W : B) :
    (a ⊗ₘ 𝟙 W) ≫ (b ⊗ₘ 𝟙 W) ≅ (a' ⊗ₘ 𝟙 W) ≫ (b' ⊗ₘ 𝟙 W) ≫ (c' ⊗ₘ 𝟙 W) :=
  tensorRightComp a b W ≪≫ trWhisk h W ≪≫ (tensorRightComp₃ a' b' c' W).symm

/-- `− ⊗ 𝟙 W` on a rewriting of three events into two. -/
def trComp₃₂ {Y Z₁ Z₂ Z' V : B} {a : Y ⟶ Z₁} {b : Z₁ ⟶ Z₂} {c : Z₂ ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (h : a ≫ b ≫ c ≅ a' ≫ b') (W : B) :
    (a ⊗ₘ 𝟙 W) ≫ (b ⊗ₘ 𝟙 W) ≫ (c ⊗ₘ 𝟙 W) ≅ (a' ⊗ₘ 𝟙 W) ≫ (b' ⊗ₘ 𝟙 W) :=
  tensorRightComp₃ a b c W ≪≫ trWhisk h W ≪≫ (tensorRightComp a' b' W).symm

/-- A top insertion nested one strand deeper, un-nested: `U_x ⊗ (R•_W ⊙ (U_W ⊗ S)) ≅ R•_{x⊗W} ⊙ (U_{x⊗W} ⊗ S) ⊙ a_{x,W,Z}`
(`runitInvTensor`, the naturality of `a` at `(U, U, S)`, the unit constraint). -/
def topInsertUnnest (x W : B) {Z : B} (S : unitObj B ⟶ Z) :
    𝟙 x ⊗ₘ (runitInv W ≫ (𝟙 W ⊗ₘ S)) ≅ runitInv (x ⊗ W) ≫ (𝟙 (x ⊗ W) ⊗ₘ S) ≫ assoc x W Z :=
  (tensorLeftComp x (runitInv W) (𝟙 W ⊗ₘ S)).symm ≪⊗≫
    whiskerRightIso (runitInvTensor x W) (𝟙 x ⊗ₘ (𝟙 W ⊗ₘ S)) ≪⊗≫
    whiskerLeftIso (runitInv (x ⊗ W))
      ((assocNat (𝟙 x) (𝟙 W) S).symm ≪≫ whiskerRightIso (tensorIdLeft x W S) (assoc x W Z)) ≪⊗≫
    Iso.refl _

/-! ### Commuting a bottom source or a bottom sink with an event above it -/


/-- The naturality of `L•` at `E`: `E ⊙ L•_{R'} ≅ L•_R ⊙ (U_I ⊗ E)` (the (k5) cell of
`def_shadow_rearrangement_either_side` at an arbitrary 1-cell). -/
abbrev lunitInvNaturality {R R' : B} (E : R ⟶ R') : E ≫ lunitInv R' ≅ lunitInv R ≫ (𝟙 (unitObj B) ⊗ₘ E) :=
  (lunitEquiv B).inv.naturality E

/-- The naturality of `R•` at `E`: `E ⊙ R•_{R'} ≅ R•_R ⊙ (E ⊗ U_I)`. -/
abbrev runitInvNaturality {R R' : B} (E : R ⟶ R') : E ≫ runitInv R' ≅ runitInv R ≫ (E ⊗ₘ 𝟙 (unitObj B)) :=
  (runitEquiv B).inv.naturality E

/-- Two sources into the empty stacking commuted: `S ⊙ (L•_Z ⊙ (S' ⊗ U_Z) ⊙ a) ≅ S' ⊙ (U_{z₁} ⊗ (R•_{z₂} ⊙ (U_{z₂} ⊗ S)))`
(the (B3) move at the first source of the word: the naturality of `L•` and `R•`, `blockInterchange`, `υ_I` for the
inverses, `topInsertUnnest`). -/
def srcEmptyPast {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    S ≫ (lunitInv Z ≫ (S' ⊗ₘ 𝟙 Z) ≫ assoc z₁ z₂ Z) ≅
      S' ≫ (𝟙 z₁ ⊗ₘ (runitInv z₂ ≫ (𝟙 z₂ ⊗ₘ S))) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (lunitInvNaturality S) ((S' ⊗ₘ 𝟙 Z) ≫ assoc z₁ z₂ Z) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (blockInterchange S' S) (assoc z₁ z₂ Z)) ≪⊗≫
    whiskerRightIso
      (whiskerRightIso Swallowtail.lunitInvIsoRunitInv (S' ⊗ₘ 𝟙 (unitObj B)) ≪≫ (runitInvNaturality S').symm)
      ((𝟙 (z₁ ⊗ z₂) ⊗ₘ S) ≫ assoc z₁ z₂ Z) ≪⊗≫
    whiskerLeftIso S' (topInsertUnnest z₁ z₂ S).symm ≪⊗≫
    Iso.refl _

/-- A source `S : I → z₁ ⊗ z₂` inserted at the bottom of the stacking commutes with an event `E` on the
strands above it ((B2)/(B3) of the nodes): `E ⊙ (L•_{R'} ⊙ (S ⊗ U_{R'}) ⊙ a) ≅ (L•_R ⊙ (S ⊗ U_R) ⊙ a) ⊙ (U_{z₁} ⊗ (U_{z₂} ⊗ E))`,
by the naturality of `L•` at `E`, the interchange `blockInterchange S E`, the naturality of `a` at `(U, U, E)` and
the unit constraint. -/
def srcBottomPast {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    E ≫ (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R') ≅
      (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (lunitInvNaturality E) ((S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R') ≪⊗≫
    whiskerLeftIso (lunitInv R) (whiskerRightIso (blockInterchange S E) (assoc z₁ z₂ R')) ≪⊗≫
    whiskerLeftIso (lunitInv R) (whiskerLeftIso (S ⊗ₘ 𝟙 R)
      (whiskerRightIso (tensorIdLeft z₁ z₂ E).symm (assoc z₁ z₂ R') ≪≫ assocNat (𝟙 z₁) (𝟙 z₂) E)) ≪⊗≫
    Iso.refl _

/-- A sink `F : y₁ ⊗ y₂ → I` on the two bottom strands commutes with an event `E` on the strands above it
((B2) of the nodes): `(U_{y₁} ⊗ (U_{y₂} ⊗ E)) ⊙ (a• ⊙ (F ⊗ U_{R'}) ⊙ L_{R'}) ≅ (a• ⊙ (F ⊗ U_R) ⊙ L_R) ⊙ E`, by the
naturality of `a•` at `(U, U, E)` and the unit constraint, the interchange `blockInterchange F E`, and the
naturality of `L` at `E`. -/
def sinkBottomPast {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ (assocInv y₁ y₂ R' ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R') ≅
      (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ E :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (assocInvNat (𝟙 y₁) (𝟙 y₂) E ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ E))
      ((F ⊗ₘ 𝟙 R') ≫ lunit R') ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (blockInterchange F E) (lunit R')) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ R) (whiskerLeftIso (F ⊗ₘ 𝟙 R) (lunitNat E)) ≪⊗≫
    Iso.refl _

/-! ### Two further pentagon and unitor forms -/

/-- `a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ≅ (U_X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}`: `π• = pentRev` with its first
factor carried to the other side by the unit of `U_X ⊗ a_{Y,Z,W}` ((V1), `whiskerLeftEquivUnit`). -/
def pentRevShift (X Y Z W : B) :
    assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≅
      (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W :=
  varSrcFirst (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm (pentRev X Y Z W)

/-- `R•_X ⊗ U_Y ≅ (U_X ⊗ L•_Y) ⊙ a•_{X,I,Y}`: Stay's `μ_{X,Y}` for the adjoint inverses, from `middleTwoUnitorMirror`
by (V3) along `R_X ⊗ U_Y` and (V2) along `U_X ⊗ L_Y`. -/
def middleTwoUnitorRev (X Y : B) :
    runitInv X ⊗ₘ 𝟙 Y ≅ (𝟙 X ⊗ₘ lunitInv Y) ≫ assocInv X (unitObj B) Y :=
  (varTgtFirst (whiskerLeftEquivCounit X (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) Y))
    (varSrcLast (whiskerRightEquivUnit (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X) Y)
      (middleTwoUnitorMirror X Y).symm)).symm


/-- `U_X ⊗ L•_Y ≅ (R•_X ⊗ U_Y) ⊙ a_{X,I,Y}`: `middleTwoUnitorRev` read from the other side (the counit of `a`). -/
def middleTwoUnitorRev' (X Y : B) :
    𝟙 X ⊗ₘ lunitInv Y ≅ (runitInv X ⊗ₘ 𝟙 Y) ≫ assoc X (unitObj B) Y :=
  varSrcLast (assocCounit X (unitObj B) Y).symm (middleTwoUnitorRev X Y).symm

/-- `L•_{X⊗Y} ≅ (L•_X ⊗ U_Y) ⊙ a_{I,X,Y}`: Stay's `λ` for `L•` (`lunitInvTensor`) read from the other side. -/
def lunitInvTensor' (X Y : B) : lunitInv (X ⊗ Y) ≅ (lunitInv X ⊗ₘ 𝟙 Y) ≫ assoc (unitObj B) X Y :=
  (varTgtLast (assocCounit (unitObj B) X Y).symm (lunitInvTensor X Y)).symm

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- The lower triangle `T_A = L•_A ⊙ (C ⊗ U_A) ⊙ a ⊙ (U_A ⊗ E) ⊙ R_A` on a strand `A` with the stacking `R` above it,
opened into the canonical source event `C` at the bottom and the canonical sink event `E` on `(A*, A)` at depth 1
(stage (1) of the nodes for `X_T`): the tensorators splitting `T_A ⊗ U_R`, Stay's `λ` for `L•` (`lunitInvTensor`), the
naturality of `a•` at `(C, U, U)`, the mirrored `π_2` (`pentVar₂Mirror`), the naturality of `a•` at `(U_A, E, U_R)`,
the mirrored `μ` (`middleTwoUnitorMirror`), and `tensorLeftComp₃`. -/
def lowerTriangleOpen (R : B) :
    d.T ⊗ₘ 𝟙 R ≅
      (lunitInv (A ⊗ R) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ R)) ≫ assoc A d.dual (A ⊗ R)) ≫
        (𝟙 A ⊗ₘ (assocInv d.dual A R ≫ (d.ev ⊗ₘ 𝟙 R) ≫ lunit R)) :=
  ((tensorRightComp (lunitInv A) _ R).symm ≪≫
    whiskerLeftIso (lunitInv A ⊗ₘ 𝟙 R)
      ((tensorRightComp (d.coev ⊗ₘ 𝟙 A) _ R).symm ≪≫
        whiskerLeftIso ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R)
          ((tensorRightComp (assoc A d.dual A) _ R).symm ≪≫
            whiskerLeftIso (assoc A d.dual A ⊗ₘ 𝟙 R)
              (tensorRightComp (𝟙 A ⊗ₘ d.ev) (runit A) R).symm))) ≪⊗≫
    whiskerRightIso (lunitInvTensor A R)
      (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R) ≫ (assoc A d.dual A ⊗ₘ 𝟙 R) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 R) ≫
        (runit A ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (lunitInv (A ⊗ R))
      (whiskerRightIso
        ((assocInvNat d.coev (𝟙 A) (𝟙 R)).symm ≪≫
          whiskerRightIso (tensorIdRight d.coev A R) (assocInv (A ⊗ d.dual) A R))
        ((assoc A d.dual A ⊗ₘ 𝟙 R) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 R) ≫ (runit A ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (lunitInv (A ⊗ R)) (whiskerLeftIso (d.coev ⊗ₘ 𝟙 (A ⊗ R))
      (whiskerRightIso (pentVar₂Mirror A d.dual A R) (((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 R) ≫ (runit A ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (lunitInv (A ⊗ R)) (whiskerLeftIso (d.coev ⊗ₘ 𝟙 (A ⊗ R))
      (whiskerLeftIso (assoc A d.dual (A ⊗ R)) (whiskerLeftIso (𝟙 A ⊗ₘ assocInv d.dual A R)
        (whiskerRightIso (assocInvNat (𝟙 A) d.ev (𝟙 R)).symm (runit A ⊗ₘ 𝟙 R))))) ≪⊗≫
    whiskerLeftIso (lunitInv (A ⊗ R)) (whiskerLeftIso (d.coev ⊗ₘ 𝟙 (A ⊗ R))
      (whiskerLeftIso (assoc A d.dual (A ⊗ R)) (whiskerLeftIso (𝟙 A ⊗ₘ assocInv d.dual A R)
        (whiskerLeftIso (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 R)) (middleTwoUnitorMirror A R).symm)))) ≪⊗≫
    whiskerLeftIso (lunitInv (A ⊗ R)) (whiskerLeftIso (d.coev ⊗ₘ 𝟙 (A ⊗ R))
      (whiskerLeftIso (assoc A d.dual (A ⊗ R))
        (tensorLeftComp₃ A (assocInv d.dual A R) (d.ev ⊗ₘ 𝟙 R) (lunit R)))) ≪⊗≫
    Iso.refl _

/-- The upper triangle `T*_A = R•_A ⊙ (U_A ⊗ E*) ⊙ a• ⊙ (C* ⊗ U_A) ⊙ L_A` (`d.TStar`) on a strand `A` with the stacking
`R` above it, opened into the canonical source event `E*` inserted above `A` (depth 1) and the canonical sink event
`C*` on `(A, A*)` at the bottom (stage (1) of the nodes for `X_{T*}`): the tensorators splitting `T*_A ⊗ U_R`,
`middleTwoUnitorRev`, the naturality of `a•` at `(U_A, E*, U_R)`, `pentRevShift`, the naturality of `a•` at
`(C*, U, U)`, Stay's `λ` (`leftTwoUnitorAssocInv`), and `tensorLeftComp₃`. -/
def upperTriangleOpen (R : B) :
    d.TStar ⊗ₘ 𝟙 R ≅
      (𝟙 A ⊗ₘ (lunitInv R ≫ (d.evDual ⊗ₘ 𝟙 R) ≫ assoc d.dual A R)) ≫
        (assocInv A d.dual (A ⊗ R) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ R)) ≫ lunit (A ⊗ R)) :=
  ((tensorRightComp _ (lunit A) R).symm ≪≫
    whiskerRightIso
      ((tensorRightComp _ (d.coevDual ⊗ₘ 𝟙 A) R).symm ≪≫
        whiskerRightIso
          ((tensorRightComp _ (assocInv A d.dual A) R).symm ≪≫
            whiskerRightIso (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) R).symm
              (assocInv A d.dual A ⊗ₘ 𝟙 R))
          ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R))
      (lunit A ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev A R)
      (((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 R) ≫ (assocInv A d.dual A ⊗ₘ 𝟙 R) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R) ≫
        (lunit A ⊗ₘ 𝟙 R)) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ lunitInv R)
      (whiskerRightIso (assocInvNat (𝟙 A) d.evDual (𝟙 R)).symm
        ((assocInv A d.dual A ⊗ₘ 𝟙 R) ≫ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R) ≫ (lunit A ⊗ₘ 𝟙 R))) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 R))
      (whiskerRightIso (pentRevShift A d.dual A R)
        (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 R) ≫ (lunit A ⊗ₘ 𝟙 R)))) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A R) (whiskerLeftIso (assocInv A d.dual (A ⊗ R))
        (whiskerRightIso
          ((assocInvNat d.coevDual (𝟙 A) (𝟙 R)).symm ≪≫
            whiskerRightIso (tensorIdRight d.coevDual A R) (assocInv (unitObj B) A R))
          (lunit A ⊗ₘ 𝟙 R))))) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 A ⊗ₘ assoc d.dual A R) (whiskerLeftIso (assocInv A d.dual (A ⊗ R))
        (whiskerLeftIso (d.coevDual ⊗ₘ 𝟙 (A ⊗ R)) (leftTwoUnitorAssocInv A R))))) ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ A (lunitInv R) (d.evDual ⊗ₘ 𝟙 R) (assoc d.dual A R))
      (assocInv A d.dual (A ⊗ R) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ R)) ≫ lunit (A ⊗ R)) ≪⊗≫
    Iso.refl _

end TwoDualizableData


namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Slides

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The sink slide (the node's (4-b)): a sink `F : Y → I` with the bundle `Z` above it fires after the block crossing
`b_{Y,Z}` instead: `(F ⊗ U_Z) ⊙ L_Z ≅ b_{Y,Z} ⊙ (U_Z ⊗ F) ⊙ R_Z`, the pseudonaturality 2-cell `b_{(F,U_Z)}` with
`b_{I,Z}` removed by the unit cell of `lem_braiding_unit` (`braidUnitUIso`). -/
def sinkSlideUp {Y : B} (F : Y ⟶ unitObj B) (Z : B) :
    (F ⊗ₘ 𝟙 Z) ≫ lunit Z ≅ braid Y Z ≫ (𝟙 Z ⊗ₘ F) ≫ runit Z :=
  whiskerLeftIso (F ⊗ₘ 𝟙 Z) (braidUnitUIso Z).symm ≪⊗≫
    whiskerRightIso (braidNat F (𝟙 Z)) (runit Z) ≪⊗≫ Iso.refl _

/-- The mirror sink slide: a sink `F : Y → I` with the bundle `Z` below it fires after `b_{Z,Y}`:
`(U_Z ⊗ F) ⊙ R_Z ≅ b_{Z,Y} ⊙ (F ⊗ U_Z) ⊙ L_Z` (`b_{(U_Z,F)}` and `braidUnitZetaIso`). -/
def sinkSlideDown {Y : B} (F : Y ⟶ unitObj B) (Z : B) :
    (𝟙 Z ⊗ₘ F) ≫ runit Z ≅ braid Z Y ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z :=
  whiskerLeftIso (𝟙 Z ⊗ₘ F) (braidUnitZetaIso Z).symm ≪⊗≫
    whiskerRightIso (braidNat (𝟙 Z) F) (lunit Z) ≪⊗≫ Iso.refl _

/-- The sink slide with the bundle `Z` (one 0-cell) above the pair and the stacking `T` above `Z` (the node's (4-b)):
`a• ⊙ (F ⊗ U_{Z⊗T}) ⊙ L_{Z⊗T} ≅ ⟦(y₁ y₂) ▷ Z⟧ ⊙ (U_Z ⊗ ((F ⊗ U_T) ⊙ L_T))`, the block crossing being `a• ⊙ a• ⊙ (b_{Y,Z} ⊗ U_T) ⊙ a`:
the unit constraint, the naturality of `a•` at `(F, U, U)`, Stay's `λ_{Z,T}`, `sinkSlideUp` under `− ⊗ U_T`, Stay's
`μ_{Z,T}`, the naturality of `a` at `(U_Z, F, U_T)`, the tensorator. -/
def sinkSlideUpT {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) :
    assocInv y₁ y₂ (Z ⊗ T) ≫ (F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ lunit (Z ⊗ T) ≅
      (assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫
          assoc Z (y₁ ⊗ y₂) T) ≫
        (𝟙 Z ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T))
      (whiskerRightIso
        ((tensorIdRight F Z T).symm ≪≫
          varSrcLast (assocCounit (unitObj B) Z T).symm (assocInvNat F (𝟙 Z) (𝟙 T)))
        (lunit (Z ⊗ T))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T)) (whiskerLeftIso (assocInv (y₁ ⊗ y₂) Z T)
      (whiskerLeftIso ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) (leftTwoUnitor Z T).symm)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T)) (whiskerLeftIso (assocInv (y₁ ⊗ y₂) Z T)
      (trComp₂₃ (sinkSlideUp F Z) T)) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T)) (whiskerLeftIso (assocInv (y₁ ⊗ y₂) Z T)
      (whiskerLeftIso (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) (whiskerLeftIso ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T)
        (middleTwoUnitor Z T)))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T)) (whiskerLeftIso (assocInv (y₁ ⊗ y₂) Z T)
      (whiskerLeftIso (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T)
        (whiskerRightIso (assocNat (𝟙 Z) F (𝟙 T)) (𝟙 Z ⊗ₘ lunit T)))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T)) (whiskerLeftIso (assocInv (y₁ ⊗ y₂) Z T)
      (whiskerLeftIso (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) (whiskerLeftIso (assoc Z (y₁ ⊗ y₂) T)
        (tensorLeftComp Z (F ⊗ₘ 𝟙 T) (lunit T))))) ≪⊗≫
    Iso.refl _

/-- The mirror sink slide with the bundle `Z` (one 0-cell) below the pair and `T` above (the node's (4-b)):
`U_Z ⊗ (a• ⊙ (F ⊗ U_T) ⊙ L_T) ≅ ⟦Z ▷ (y₁ y₂)⟧ ⊙ (F ⊗ U_{Z⊗T}) ⊙ L_{Z⊗T}`, the block crossing being
`(U_Z ⊗ a•) ⊙ a• ⊙ (b_{Z,Y} ⊗ U_T) ⊙ a`: the tensorator, the naturality of `a•` at `(U_Z, F, U_T)`, Stay's `μ_{Z,T}`,
`sinkSlideDown` under `− ⊗ U_T`, Stay's `λ_{Z,T}`, the naturality of `a` at `(F, U, U)`, the unit constraint. -/
def sinkSlideDownT {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) :
    𝟙 Z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T) ≅
      ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫
          assoc (y₁ ⊗ y₂) Z T) ≫
        ((F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ lunit (Z ⊗ T)) :=
  (tensorLeftComp₃ Z (assocInv y₁ y₂ T) (F ⊗ₘ 𝟙 T) (lunit T)).symm ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ assocInv y₁ y₂ T)
      (whiskerRightIso
        (varSrcLast (assocCounit Z (unitObj B) T).symm (assocInvNat (𝟙 Z) F (𝟙 T)))
        (𝟙 Z ⊗ₘ lunit T)) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ assocInv y₁ y₂ T) (whiskerLeftIso (assocInv Z (y₁ ⊗ y₂) T)
      (whiskerLeftIso ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T) (middleTwoUnitor Z T).symm)) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ assocInv y₁ y₂ T) (whiskerLeftIso (assocInv Z (y₁ ⊗ y₂) T)
      (trComp₂₃ (sinkSlideDown F Z) T)) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ assocInv y₁ y₂ T) (whiskerLeftIso (assocInv Z (y₁ ⊗ y₂) T)
      (whiskerLeftIso (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) (whiskerLeftIso ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T)
        (leftTwoUnitor Z T)))) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ assocInv y₁ y₂ T) (whiskerLeftIso (assocInv Z (y₁ ⊗ y₂) T)
      (whiskerLeftIso (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)
        (whiskerRightIso
          (assocNat F (𝟙 Z) (𝟙 T) ≪≫ whiskerLeftIso (assoc (y₁ ⊗ y₂) Z T) (tensorIdRight F Z T))
          (lunit (Z ⊗ T))))) ≪⊗≫
    Iso.refl _

/-- `R•_W ⊙ b_{W,I} ≅ L•_W`: the unit cell `ζ` of `lem_braiding_unit_modifications` (`braidUnitZetaIso`) solved along
the unit equivalences ((V3) with the unit of `L`, (V2) with the counit of `R`). -/
def braidUnitInvZeta (W : B) : runitInv W ≫ braid W (unitObj B) ≅ lunitInv W :=
  varTgtFirst (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) W)
    (varSrcLast (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) W) (braidUnitZetaIso W))

/-- `L•_W ⊙ b_{I,W} ≅ R•_W`: the unit cell of `lem_braiding_unit` (`braidUnitUIso`) solved along the unit
equivalences. -/
def braidUnitInvU (W : B) : lunitInv W ≫ braid (unitObj B) W ≅ runitInv W :=
  varTgtFirst (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) W)
    (varSrcLast (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) W) (braidUnitUIso W))

end Slides

section Jumps

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The jump (B4) of `def_3_fold_twisting_gamma1` in its atomic form: a source `S : I → Z` inserted above the
0-cell `W` becomes `S` inserted below `W` followed by `b_{Z,W}`: `R•_W ⊙ (U_W ⊗ S) ≅ L•_W ⊙ (S ⊗ U_W) ⊙ b_{Z,W}`, by
`ν_{W,Z}⁻¹` (inserting `b_{W,Z} ⊙ b_{Z,W}`), the pseudonaturality 2-cell `b_{(U_W,S)}`, and `braidUnitInvZeta`. -/
def jumpUnderCell (W : B) {Z : B} (S : unitObj B ⟶ Z) :
    runitInv W ≫ (𝟙 W ⊗ₘ S) ≅ lunitInv W ≫ (S ⊗ₘ 𝟙 W) ≫ braid Z W :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (runitInv W ≫ (𝟙 W ⊗ₘ S)) (syllepsis W Z).symm ≪⊗≫
    whiskerLeftIso (runitInv W) (whiskerRightIso (braidNat (𝟙 W) S) (braid Z W)) ≪⊗≫
    whiskerRightIso (braidUnitInvZeta W) ((S ⊗ₘ 𝟙 W) ≫ braid Z W) ≪⊗≫ Iso.refl _

/-- The mirror jump (B4) in its atomic form: a source `S : I → Z` inserted below `W` becomes `S` inserted above `W`
followed by `b_{W,Z}`: `L•_W ⊙ (S ⊗ U_W) ≅ R•_W ⊙ (U_W ⊗ S) ⊙ b_{W,Z}`, by `ν_{Z,W}⁻¹`, `b_{(S,U_W)}` and
`braidUnitInvU`. -/
def jumpOverCell (W : B) {Z : B} (S : unitObj B ⟶ Z) :
    lunitInv W ≫ (S ⊗ₘ 𝟙 W) ≅ runitInv W ≫ (𝟙 W ⊗ₘ S) ≫ braid W Z :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (lunitInv W ≫ (S ⊗ₘ 𝟙 W)) (syllepsis Z W).symm ≪⊗≫
    whiskerLeftIso (lunitInv W) (whiskerRightIso (braidNat S (𝟙 W)) (braid W Z)) ≪⊗≫
    whiskerRightIso (braidUnitInvU W) ((𝟙 W ⊗ₘ S) ≫ braid W Z) ≪⊗≫ Iso.refl _

/-- The jump under one strand `w` with the stacking `T` above (the node's (J-b), (J-d), one strand at a time): the
canonical insertion of `S : I → z₁ ⊗ z₂` at depth 1 of `[w] ++ T` becomes the canonical insertion at the bottom
followed by the block crossing `⟦(z₁ z₂) ▷ w⟧` (associators to `(Z ⊗ w) ⊗ T`, `b_{Z,w} ⊗ U_T`, associators back):
`middleTwoUnitorRev'`, the naturality of `a` at `(U_w, S, U_T)`, `jumpUnderCell` under `− ⊗ U_T`, `lunitInvTensor`,
the naturality of `a•` at `(S, U, U)`, the unit of `a`. -/
def jumpUnderStrand (w T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    𝟙 w ⊗ₘ (lunitInv T ≫ (S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T) ≅
      (lunitInv (w ⊗ T) ≫ (S ⊗ₘ 𝟙 (w ⊗ T)) ≫ assoc z₁ z₂ (w ⊗ T)) ≫
        (assocInv z₁ z₂ (w ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫
          assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)) :=
  (tensorLeftComp₃ w (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev' w T) ((𝟙 w ⊗ₘ (S ⊗ₘ 𝟙 T)) ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
    whiskerLeftIso (runitInv w ⊗ₘ 𝟙 T)
      (whiskerRightIso (assocNat (𝟙 w) S (𝟙 T)).symm (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
    whiskerRightIso (trComp₂₁ (Iso.refl (runitInv w ≫ (𝟙 w ⊗ₘ S))) T ≪≫
        trComp₁₃ (jumpUnderCell w S) T)
      (assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
    whiskerRightIso (lunitInvTensor w T)
      (((S ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 T) ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫
        (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
    whiskerLeftIso (lunitInv (w ⊗ T))
      (whiskerRightIso
        ((assocInvNat S (𝟙 w) (𝟙 T)).symm ≪≫
          whiskerRightIso (tensorIdRight S w T) (assocInv (z₁ ⊗ z₂) w T))
        ((braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T))) ≪⊗≫
    whiskerLeftIso (lunitInv (w ⊗ T)) (whiskerLeftIso (S ⊗ₘ 𝟙 (w ⊗ T))
      (whiskerRightIso (assocUnit z₁ z₂ (w ⊗ T))
        (assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫
          (𝟙 w ⊗ₘ assoc z₁ z₂ T)))) ≪⊗≫
    Iso.refl _

/-- The mirror jump over one strand `w` with the stacking `T` above (the node's (J-c), one strand at a time): the
canonical insertion of `S` at the bottom of `[w] ++ T` becomes the canonical insertion at depth 1 followed by the
block crossing `⟦w ▷ (z₁ z₂)⟧`: `lunitInvTensor'`, the naturality of `a` at `(S, U, U)`, `jumpOverCell` under
`− ⊗ U_T`, `middleTwoUnitorRev`, the naturality of `a•` at `(U_w, S, U_T)`, the unit of `U_w ⊗ a`. -/
def jumpOverStrand (w T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    lunitInv (w ⊗ T) ≫ (S ⊗ₘ 𝟙 (w ⊗ T)) ≫ assoc z₁ z₂ (w ⊗ T) ≅
      (𝟙 w ⊗ₘ (lunitInv T ≫ (S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T)) ≫
        ((𝟙 w ⊗ₘ assocInv z₁ z₂ T) ≫ assocInv w (z₁ ⊗ z₂) T ≫ (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
          assoc (z₁ ⊗ z₂) w T ≫ assoc z₁ z₂ (w ⊗ T)) :=
  whiskerRightIso (lunitInvTensor' w T) ((S ⊗ₘ 𝟙 (w ⊗ T)) ≫ assoc z₁ z₂ (w ⊗ T)) ≪⊗≫
    whiskerLeftIso (lunitInv w ⊗ₘ 𝟙 T)
      (whiskerRightIso
        (whiskerLeftIso (assoc (unitObj B) w T) (tensorIdRight S w T).symm ≪≫ (assocNat S (𝟙 w) (𝟙 T)).symm)
        (assoc z₁ z₂ (w ⊗ T))) ≪⊗≫
    whiskerRightIso (trComp₂₁ (Iso.refl (lunitInv w ≫ (S ⊗ₘ 𝟙 w))) T ≪≫
        trComp₁₃ (jumpOverCell w S) T)
      (assoc (z₁ ⊗ z₂) w T ≫ assoc z₁ z₂ (w ⊗ T)) ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev w T)
      (((𝟙 w ⊗ₘ S) ⊗ₘ 𝟙 T) ≫ (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ z₂) w T ≫
        assoc z₁ z₂ (w ⊗ T)) ≪⊗≫
    whiskerLeftIso (𝟙 w ⊗ₘ lunitInv T)
      (whiskerRightIso (assocInvNat (𝟙 w) S (𝟙 T)).symm
        ((braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ z₂) w T ≫ assoc z₁ z₂ (w ⊗ T))) ≪⊗≫
    whiskerLeftIso (𝟙 w ⊗ₘ lunitInv T) (whiskerLeftIso (𝟙 w ⊗ₘ (S ⊗ₘ 𝟙 T))
      (whiskerRightIso (whiskerLeftEquivUnit w (assocUnit z₁ z₂ T))
        (assocInv w (z₁ ⊗ z₂) T ≫ (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ z₂) w T ≫
          assoc z₁ z₂ (w ⊗ T)))) ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ w (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T))
      ((𝟙 w ⊗ₘ assocInv z₁ z₂ T) ≫ assocInv w (z₁ ⊗ z₂) T ≫ (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
        assoc (z₁ ⊗ z₂) w T ≫ assoc z₁ z₂ (w ⊗ T)) ≪⊗≫
    Iso.refl _

/-- The jump under the top strand `w` (no stacking above): `R•_w ⊙ (U_w ⊗ S) ≅ (L•_w ⊙ (S ⊗ U_w) ⊙ a) ⊙ (a• ⊙ b_{Z,w})`,
`jumpUnderCell` with the unit of `a`. -/
def jumpUnderTop (w : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    runitInv w ≫ (𝟙 w ⊗ₘ S) ≅
      (lunitInv w ≫ (S ⊗ₘ 𝟙 w) ≫ assoc z₁ z₂ w) ≫ (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) :=
  jumpUnderCell w S ≪⊗≫
    whiskerLeftIso (lunitInv w) (whiskerLeftIso (S ⊗ₘ 𝟙 w)
      (whiskerRightIso (assocUnit z₁ z₂ w) (braid (z₁ ⊗ z₂) w))) ≪⊗≫ Iso.refl _

/-- The mirror jump over the top strand `w`: `L•_w ⊙ (S ⊗ U_w) ⊙ a ≅ (R•_w ⊙ (U_w ⊗ S)) ⊙ (b_{w,Z} ⊙ a)`,
`jumpOverCell` whiskered. -/
def jumpOverTop (w : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    lunitInv w ≫ (S ⊗ₘ 𝟙 w) ≫ assoc z₁ z₂ w ≅
      (runitInv w ≫ (𝟙 w ⊗ₘ S)) ≫ (braid w (z₁ ⊗ z₂) ≫ assoc z₁ z₂ w) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (jumpOverCell w S) (assoc z₁ z₂ w) ≪⊗≫ Iso.refl _

end Jumps

end BraidedMonoidalBicategory

end Cattrace
