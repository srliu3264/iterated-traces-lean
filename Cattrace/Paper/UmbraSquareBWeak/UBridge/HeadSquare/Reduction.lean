import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaAssembly
import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma1
import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma2
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkCut
import Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The head square against the prime tail, and the swap at the head

Three theorems over an ARBITRARY bicategory (namespace `KappaHeadPrimeAbstract`, Mathlib only), then, over a symmetric monoidal
bicategory of the weak class, one cell, one theorem, one proposition and the theorem that the proposition gives the head square; no
`sorry` (typed and proved by SHEAF G4 hand UH, 2026-12-02).

## The data

`dR : ShadowEventsUpper R`, `dS : ShadowEventsUpper S` are raw upper events at two 0-cells
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`), `M : R ⟶ S`, `N : S ⟶ R` arbitrary 1-cells (the boxes); `R' = dR.dual`,
`S' = dS.dual`, `b` is the braiding, `U_W` the identity 1-cell. The half-open words — the mirror head `halfOpenHeadMirror dR dS M N` and
tail `halfOpenTailMirror dR dS`, the lower head `halfOpenHeadLower dR dS M N`, the lower tail `ShadowEvents.halfOpenTail` — and the cell
`neckBridgeHead dR dS M N` between the two heads are those of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaHalfOpen`;
`ShadowEvents.halfOpenHead` and `ShadowEvents.headSwap` are those of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaSinkCut`; the prime
tail `tailSlidePrime dR dS` and the tail cell `tailBridgeSlidesB dR dS` are those of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`.

## The declarations

* `headSwapMirror dR dS M N : halfOpenHeadMirror dR dS M N ≅ halfOpenHeadMirror dS dR N M ≫ braid (dS.dual ⊗ R) (dR.dual ⊗ S)` — the
  mirror head swap: `s1Mirror dR dS` whiskered by the two boxes, then `s2Mirror dR dS M N` behind the sources. The mirror of
  `ShadowEvents.headSwap`.
* `headSwapSquare dR dS M N` — **the swap at the head**, the declaration docstrings' (H6). An equation of 2-isomorphisms
  `halfOpenHeadMirror dR dS M N ⊙ b_{R'⊗S,S'⊗R} ⊙ (b_{S',R} ⊗ b_{R',S}) ≅ halfOpenHeadLower dR dS M N ⊙ b_{S⊗R',R⊗S'}`. Left: the inverse of the
  pseudonaturality square of `b` at `(b_{R',S}, b_{S',R})` behind the mirror head, then `neckBridgeHead dR dS M N`. Right: the inverse
  mirror head swap of the EXCHANGED data `headSwapMirror dS dR N M`, then `neckBridgeHead dS dR N M`, then the lower head swap
  `ShadowEvents.headSwap dR.braided dS.braided M N`.
* `KappaHeadSquarePrime dR dS M N` — a PROPOSITION, not proved here; the declaration docstrings' (HEAD′), **the head square against the
  prime tail**. An equation of 2-isomorphisms from `dR.sh (M ≫ (dS.T ≫ N))` to
  `ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided`. Left: the inverse of
  `dR.transport _` (the docstring's `β_R⁻¹`), the mirror opening `kappaMirror dR dS M N` without its last cell `kappaMirrorTail_14` (the
  docstring's k1°…k13°), then `tailSlidePrime dR dS` on the tail, then the inverse of `headSwapMirror dS dR N M` and
  `neckBridgeHead dS dR N M` on the head. Right: `kappaHead dR dS M N` (the docstring's `h`) and the lower opening
  `ShadowEvents.kappaLower dR.braided dS.braided M N` without its last cell `ShadowEvents.kappaTail₁₄` (the docstring's k1…k13).
* `kappaHeadSquare_of_prime` — `KappaHeadSquarePrime dR dS M N` gives `KappaHeadSquare dR dS M N (tailBridgeSlidesB dR dS)`, the head
  square of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaAssembly` at that tail cell (the docstrings' (HEAD); it is the hypothesis from
  which that module derives its square `KappaSquare dR dS M N`, the docstrings' (A-κ)).

The docstrings' (J′) is the proposition `TailJunctionPrime dR dS` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`, whose
slide chain is `tailSlidePrime dR dS`; their "last cell of `δ₄`" is the inverse of the pseudonaturality square of `b` at
`(b_{R',S}, b_{S',R})`, the cell of `tailLastCell dR dS` of that module.

## The abstract part

One letter per 1-cell; the cells are 2-cells or 2-isomorphisms; every hypothesis and conclusion is a chain `𝟙 ⊗≫ … ⊗≫ 𝟙` of whiskered
cells.

* `KappaHeadPrimeAbstract.headSwap_comp`: from a square of the sources `hσ1` and a square of the boxes `hσ2`, the pasted square of the
  two (two interchanges, `whisker_exchange`).
* `KappaHeadPrimeAbstract.headSwap_abs`: the same with the two cells `s1m`, `s2m` of the mirror head swap, now isomorphisms, moved to
  the other side.
* `KappaHeadPrimeAbstract.assembly`: from the swap at the head `h6` and the prime square `hP`, the head square (one regrouping).

## The class and the proofs

The cell, the proposition and the two theorems bind `SymmetricMonoidalBicategoryWeak`.

* `headSwapSquare`: `KappaHeadPrimeAbstract.headSwap_abs` at the cells `s1Mirror dS dR`, `s2Mirror dS dR N M`, the inverses of the
  pseudonaturality squares of `b` at `(b_{R',S}, b_{S',R})` and at `(b_{R',R}, b_{S',S})`, `neckBoxes`, `neckSrc`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`), the inverse of `Swallowtail.lunitInvIsoRunitInv`
  (`Cattrace.Bicategory.Monoidal.CoherentDualPair`) and the two cells `ShadowEvents.s1`, `ShadowEvents.s2` of the lower head swap. Its
  two hypotheses are `sigma1Square dS dR` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma1`) and `sigma2Square dS dR N M`
  (`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigma2`), brought to the form of the chains; the tactic `bicategory` proves the
  re-bracketings.
* `kappaHeadSquare_of_prime`: `tailBridgeSlidesB_eq_prime` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.KappaTailJunction`: the tail cell
  is `tailSlidePrime dR dS` followed by `tailLastCell dR dS`), then `KappaHeadPrimeAbstract.assembly` with `headSwapSquare` and the
  hypothesis.

**Source.** No document states these squares; they are steps of the comparison of the mirror opening with the lower opening of the
shadow rearrangement, for raw events.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace KappaHeadPrimeAbstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **(H6), abstractly, composed form.** Letters: `A`, `L` (the two unit 1-cells), `cc`, `cc'` (the sources in the two orders), `BX`,
`BX'` (the mirror boxes), `pb`, `pb'`, `pc`, `pc'` (the pair braidings), `β1`, `β2`, `blk0`, `blk` (the block braidings), `LB`, `LB'` (the lower
boxes), `ch`, `ch'` (the braided sources). From the square of the sources `hσ1` and the square of the boxes `hσ2`. Two interchanges. -/
theorem headSwap_comp {o p q q' r r' qh qh' t t' : C} {A L : o ⟶ p} {cc : p ⟶ q} {cc' : p ⟶ q'} {β1 : q ⟶ q'}
    {BX : q ⟶ r} {BX' : q' ⟶ r'} {β2 : r ⟶ r'} {pb : r ⟶ t} {pb' : r' ⟶ t'} {blk : t ⟶ t'} {pc : q ⟶ qh}
    {pc' : q' ⟶ qh'} {blk0 : qh ⟶ qh'} {LB : qh ⟶ t} {LB' : qh' ⟶ t'} {ch : p ⟶ qh} {ch' : p ⟶ qh'}
    (s1m : A ≫ cc' ⟶ A ≫ cc ≫ β1) (s2m : β1 ≫ BX' ⟶ BX ≫ β2) (bnP : β2 ≫ pb' ⟶ pb ≫ blk) (bnC : β1 ≫ pc' ⟶ pc ≫ blk0)
    (nBx : BX ≫ pb ⟶ pc ≫ LB) (nBx' : BX' ≫ pb' ⟶ pc' ≫ LB') (nS : cc ≫ pc ⟶ ch) (nS' : cc' ≫ pc' ⟶ ch') (υ : A ⟶ L)
    (s1h : L ≫ ch' ⟶ L ≫ ch ≫ blk0) (s2h : blk0 ≫ LB' ⟶ LB ≫ blk)
    (hσ1 : 𝟙 (A ≫ cc' ≫ pc') ⊗≫ s1m ▷ pc' ⊗≫ (A ≫ cc) ◁ bnC ⊗≫ A ◁ (nS ▷ blk0) ⊗≫ υ ▷ (ch ≫ blk0) ⊗≫ 𝟙 (L ≫ ch ≫ blk0) =
      𝟙 (A ≫ cc' ≫ pc') ⊗≫ A ◁ nS' ⊗≫ υ ▷ ch' ⊗≫ s1h ⊗≫ 𝟙 (L ≫ ch ≫ blk0))
    (hσ2 : 𝟙 (β1 ≫ BX' ≫ pb') ⊗≫ s2m ▷ pb' ⊗≫ BX ◁ bnP ⊗≫ nBx ▷ blk ⊗≫ 𝟙 (pc ≫ LB ≫ blk) =
      𝟙 (β1 ≫ BX' ≫ pb') ⊗≫ β1 ◁ nBx' ⊗≫ bnC ▷ LB' ⊗≫ pc ◁ s2h ⊗≫ 𝟙 (pc ≫ LB ≫ blk)) :
    𝟙 (A ≫ cc' ≫ BX' ≫ pb') ⊗≫ s1m ▷ (BX' ≫ pb') ⊗≫ (A ≫ cc) ◁ (s2m ▷ pb') ⊗≫ (A ≫ cc ≫ BX) ◁ bnP ⊗≫
        (A ≫ cc) ◁ (nBx ▷ blk) ⊗≫ A ◁ (nS ▷ (LB ≫ blk)) ⊗≫ υ ▷ (ch ≫ LB ≫ blk) ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk) =
      𝟙 (A ≫ cc' ≫ BX' ≫ pb') ⊗≫ (A ≫ cc') ◁ nBx' ⊗≫ A ◁ (nS' ▷ LB') ⊗≫ υ ▷ (ch' ≫ LB') ⊗≫ s1h ▷ LB' ⊗≫
        (L ≫ ch) ◁ s2h ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk) := by
  obtain ⟨V, hV⟩ : ∃ V : A ≫ cc ≫ pc ⟶ L ≫ ch, V = 𝟙 _ ⊗≫ A ◁ nS ⊗≫ υ ▷ ch ⊗≫ 𝟙 (L ≫ ch) := ⟨_, rfl⟩
  calc _ = 𝟙 (A ≫ cc' ≫ BX' ≫ pb') ⊗≫ s1m ▷ (BX' ≫ pb') ⊗≫
          (A ≫ cc) ◁ (𝟙 (β1 ≫ BX' ≫ pb') ⊗≫ s2m ▷ pb' ⊗≫ BX ◁ bnP ⊗≫ nBx ▷ blk ⊗≫ 𝟙 (pc ≫ LB ≫ blk)) ⊗≫
          V ▷ (LB ≫ blk) ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk) := by
        rw [hV]
        bicategory
    _ = 𝟙 (A ≫ cc' ≫ BX' ≫ pb') ⊗≫ (s1m ▷ (BX' ≫ pb') ≫ (A ≫ cc ≫ β1) ◁ nBx') ⊗≫ (A ≫ cc) ◁ (bnC ▷ LB') ⊗≫
          ((A ≫ cc ≫ pc) ◁ s2h ≫ V ▷ (LB ≫ blk)) ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk) := by
        rw [hσ2]
        bicategory
    _ = 𝟙 (A ≫ cc' ≫ BX' ≫ pb') ⊗≫ ((A ≫ cc') ◁ nBx' ≫ s1m ▷ (pc' ≫ LB')) ⊗≫ (A ≫ cc) ◁ (bnC ▷ LB') ⊗≫
          (V ▷ (blk0 ≫ LB') ≫ (L ≫ ch) ◁ s2h) ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk) := by
        rw [← whisker_exchange s1m nBx', whisker_exchange V s2h]
    _ = 𝟙 (A ≫ cc' ≫ BX' ≫ pb') ⊗≫ (A ≫ cc') ◁ nBx' ⊗≫
          (𝟙 (A ≫ cc' ≫ pc') ⊗≫ s1m ▷ pc' ⊗≫ (A ≫ cc) ◁ bnC ⊗≫ A ◁ (nS ▷ blk0) ⊗≫ υ ▷ (ch ≫ blk0) ⊗≫
            𝟙 (L ≫ ch ≫ blk0)) ▷ LB' ⊗≫
          (L ≫ ch) ◁ s2h ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk) := by
        rw [hV]
        bicategory
    _ = _ := by
        rw [hσ1]
        bicategory

/-- **(H6), abstractly**: the composed form with the two cells of the mirror head swap moved to the other side (they are
isomorphisms). -/
theorem headSwap_abs {o p q q' r r' qh qh' t t' : C} {A L : o ⟶ p} {cc : p ⟶ q} {cc' : p ⟶ q'} {β1 : q ⟶ q'}
    {BX : q ⟶ r} {BX' : q' ⟶ r'} {β2 : r ⟶ r'} {pb : r ⟶ t} {pb' : r' ⟶ t'} {blk : t ⟶ t'} {pc : q ⟶ qh}
    {pc' : q' ⟶ qh'} {blk0 : qh ⟶ qh'} {LB : qh ⟶ t} {LB' : qh' ⟶ t'} {ch : p ⟶ qh} {ch' : p ⟶ qh'}
    (s1m : A ≫ cc' ≅ A ≫ cc ≫ β1) (s2m : β1 ≫ BX' ≅ BX ≫ β2) (bnP : β2 ≫ pb' ⟶ pb ≫ blk) (bnC : β1 ≫ pc' ⟶ pc ≫ blk0)
    (nBx : BX ≫ pb ⟶ pc ≫ LB) (nBx' : BX' ≫ pb' ⟶ pc' ≫ LB') (nS : cc ≫ pc ⟶ ch) (nS' : cc' ≫ pc' ⟶ ch') (υ : A ⟶ L)
    (s1h : L ≫ ch' ⟶ L ≫ ch ≫ blk0) (s2h : blk0 ≫ LB' ⟶ LB ≫ blk)
    (hσ1 : 𝟙 (A ≫ cc' ≫ pc') ⊗≫ s1m.hom ▷ pc' ⊗≫ (A ≫ cc) ◁ bnC ⊗≫ A ◁ (nS ▷ blk0) ⊗≫ υ ▷ (ch ≫ blk0) ⊗≫
        𝟙 (L ≫ ch ≫ blk0) =
      𝟙 (A ≫ cc' ≫ pc') ⊗≫ A ◁ nS' ⊗≫ υ ▷ ch' ⊗≫ s1h ⊗≫ 𝟙 (L ≫ ch ≫ blk0))
    (hσ2 : 𝟙 (β1 ≫ BX' ≫ pb') ⊗≫ s2m.hom ▷ pb' ⊗≫ BX ◁ bnP ⊗≫ nBx ▷ blk ⊗≫ 𝟙 (pc ≫ LB ≫ blk) =
      𝟙 (β1 ≫ BX' ≫ pb') ⊗≫ β1 ◁ nBx' ⊗≫ bnC ▷ LB' ⊗≫ pc ◁ s2h ⊗≫ 𝟙 (pc ≫ LB ≫ blk)) :
    𝟙 (A ≫ cc ≫ BX ≫ β2 ≫ pb') ⊗≫ (A ≫ cc ≫ BX) ◁ bnP ⊗≫ (A ≫ cc) ◁ (nBx ▷ blk) ⊗≫ A ◁ (nS ▷ (LB ≫ blk)) ⊗≫
        υ ▷ (ch ≫ LB ≫ blk) ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk) =
      𝟙 (A ≫ cc ≫ BX ≫ β2 ≫ pb') ⊗≫ (A ≫ cc) ◁ (s2m.inv ▷ pb') ⊗≫ s1m.inv ▷ (BX' ≫ pb') ⊗≫ (A ≫ cc') ◁ nBx' ⊗≫
        A ◁ (nS' ▷ LB') ⊗≫ υ ▷ (ch' ≫ LB') ⊗≫ s1h ▷ LB' ⊗≫ (L ≫ ch) ◁ s2h ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk) := by
  have key := headSwap_comp s1m.hom s2m.hom bnP bnC nBx nBx' nS nS' υ s1h s2h hσ1 hσ2
  calc _ = 𝟙 (A ≫ cc ≫ BX ≫ β2 ≫ pb') ⊗≫ (A ≫ cc) ◁ ((s2m.inv ≫ s2m.hom) ▷ pb') ⊗≫ (A ≫ cc ≫ BX) ◁ bnP ⊗≫
          (A ≫ cc) ◁ (nBx ▷ blk) ⊗≫ A ◁ (nS ▷ (LB ≫ blk)) ⊗≫ υ ▷ (ch ≫ LB ≫ blk) ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk) := by
        rw [s2m.inv_hom_id]
        bicategory
    _ = 𝟙 (A ≫ cc ≫ BX ≫ β2 ≫ pb') ⊗≫ (A ≫ cc) ◁ (s2m.inv ▷ pb') ⊗≫ (s1m.inv ≫ s1m.hom) ▷ (BX' ≫ pb') ⊗≫
          (A ≫ cc) ◁ (s2m.hom ▷ pb') ⊗≫ (A ≫ cc ≫ BX) ◁ bnP ⊗≫
          (A ≫ cc) ◁ (nBx ▷ blk) ⊗≫ A ◁ (nS ▷ (LB ≫ blk)) ⊗≫ υ ▷ (ch ≫ LB ≫ blk) ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk) := by
        rw [s1m.inv_hom_id]
        bicategory
    _ = 𝟙 (A ≫ cc ≫ BX ≫ β2 ≫ pb') ⊗≫ (A ≫ cc) ◁ (s2m.inv ▷ pb') ⊗≫ s1m.inv ▷ (BX' ≫ pb') ⊗≫
          (𝟙 (A ≫ cc' ≫ BX' ≫ pb') ⊗≫ s1m.hom ▷ (BX' ≫ pb') ⊗≫ (A ≫ cc) ◁ (s2m.hom ▷ pb') ⊗≫ (A ≫ cc ≫ BX) ◁ bnP ⊗≫
            (A ≫ cc) ◁ (nBx ▷ blk) ⊗≫ A ◁ (nS ▷ (LB ≫ blk)) ⊗≫ υ ▷ (ch ≫ LB ≫ blk) ⊗≫ 𝟙 (L ≫ ch ≫ LB ≫ blk)) := by
        bicategory
    _ = _ := by
        rw [key]
        bicategory

/-- **(HEAD) from (H6) and (HEAD′), abstractly.** Letters: `s` the source word, `hd`, `tl` the half-open mirror word, `hd'` the mirror
head of the exchanged data, `hl'` the lower head before the swap, `hl` after it, `tb` the lower tail, `β2`, `pb'`, `pb`, `blk` the
crossings. One regrouping. -/
theorem assembly {a b b' b₁ b₂ c : C} {s : a ⟶ c} {hd : a ⟶ b} {tl : b ⟶ c} {β2 : b ⟶ b'} {pb' : b' ⟶ b₂} {pb : b ⟶ b₁}
    {blk : b₁ ⟶ b₂} {tb : b₂ ⟶ c} {hd' : a ⟶ b'} {hl' : a ⟶ b₂} {hl : a ⟶ b₁}
    (K : s ⟶ hd ≫ tl) (τ' : tl ⟶ β2 ≫ pb' ≫ tb) (bnP : β2 ≫ pb' ⟶ pb ≫ blk) (nBH : hd ≫ pb ⟶ hl) (ρ : hd ≫ β2 ⟶ hd')
    (nBH' : hd' ≫ pb' ⟶ hl') (hS : hl' ⟶ hl ≫ blk) (K' : s ⟶ hl' ≫ tb)
    (h6 : 𝟙 (hd ≫ β2 ≫ pb') ⊗≫ hd ◁ bnP ⊗≫ nBH ▷ blk ⊗≫ 𝟙 (hl ≫ blk) =
      𝟙 (hd ≫ β2 ≫ pb') ⊗≫ ρ ▷ pb' ⊗≫ nBH' ⊗≫ hS ⊗≫ 𝟙 (hl ≫ blk))
    (hP : K ⊗≫ hd ◁ τ' ⊗≫ ρ ▷ (pb' ≫ tb) ⊗≫ nBH' ▷ tb ⊗≫ 𝟙 (hl' ≫ tb) = K') :
    K ⊗≫ hd ◁ τ' ⊗≫ hd ◁ (bnP ▷ tb) ⊗≫ nBH ▷ (blk ≫ tb) ⊗≫ 𝟙 (hl ≫ blk ≫ tb) =
      K' ⊗≫ hS ▷ tb ⊗≫ 𝟙 (hl ≫ blk ≫ tb) := by
  calc _ = K ⊗≫ hd ◁ τ' ⊗≫ (𝟙 (hd ≫ β2 ≫ pb') ⊗≫ hd ◁ bnP ⊗≫ nBH ▷ blk ⊗≫ 𝟙 (hl ≫ blk)) ▷ tb ⊗≫
          𝟙 (hl ≫ blk ≫ tb) := by
        bicategory
    _ = (K ⊗≫ hd ◁ τ' ⊗≫ ρ ▷ (pb' ≫ tb) ⊗≫ nBH' ▷ tb ⊗≫ 𝟙 (hl' ≫ tb)) ⊗≫ hS ▷ tb ⊗≫ 𝟙 (hl ≫ blk ≫ tb) := by
        rw [h6]
        bicategory
    _ = _ := by rw [hP]

end KappaHeadPrimeAbstract

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The mirror head swap `ŝ1°`, `ŝ2°` on the head of the half-open mirror word alone:
`H°(dR, dS; M, N) ≅ H°(dS, dR; N, M) ⊙ b_{S'⊗R,R'⊗S}` (`s1Mirror dR dS`, `s2Mirror dR dS M N`, whiskered); the mirror of
`ShadowEvents.headSwap`. -/
def headSwapMirror :
    halfOpenHeadMirror dR dS M N ≅ halfOpenHeadMirror dS dR N M ≫ braid (dS.dual ⊗ R) (dR.dual ⊗ S) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (s1Mirror dR dS) ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev) (s2Mirror dR dS M N)) ≪⊗≫
    Iso.refl _

/-- **(H6), the swap at the head**: the last cell of `δ₄` and `neckBridgeHead dR dS M N` against the inverse mirror head swap of the
exchanged data, `neckBridgeHead dS dR N M` and the lower head swap. Raw events, no triangle 2-cell, no syllepsis. -/
theorem headSwapSquare :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso (halfOpenHeadMirror dR dS M N) (braidNat (braid dR.dual S) (braid dS.dual R)).symm ≪⊗≫
        whiskerRightIso (neckBridgeHead dR dS M N) (braid (S ⊗ dR.dual) (R ⊗ dS.dual)) ≪⊗≫ Iso.refl _ :
      halfOpenHeadMirror dR dS M N ≫ braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ≅
        halfOpenHeadLower dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual)) =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (headSwapMirror dS dR N M).symm (braid dS.dual R ⊗ₘ braid dR.dual S) ≪⊗≫
        neckBridgeHead dS dR N M ≪⊗≫
        ShadowEvents.headSwap dR.braided dS.braided M N ≪⊗≫ Iso.refl _ := by
  have key := KappaHeadPrimeAbstract.headSwap_abs
    (s1Mirror dS dR) (s2Mirror dS dR N M)
    (braidNat (braid dR.dual S) (braid dS.dual R)).inv (braidNat (braid dR.dual R) (braid dS.dual S)).inv
    (neckBoxes dR.dual dS.dual M N).hom (neckBoxes dS.dual dR.dual N M).hom (neckSrc dR dS).hom (neckSrc dS dR).hom
    (Swallowtail.lunitInvIsoRunitInv (B := B)).inv
    (ShadowEvents.s1 dR.braided dS.braided).hom (ShadowEvents.s2 dR.braided dS.braided M N).hom
    (by
      have h := congrArg Iso.hom (sigma1Square dS dR)
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom] at h ⊢
      refine Eq.trans ?_ (h.trans ?_) <;> bicategory)
    (by
      have h := congrArg Iso.hom (sigma2Square dS dR N M)
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom] at h
      refine Eq.trans ?_ (h.trans ?_) <;> bicategory)
  apply Iso.ext
  have key' := congrArg
    (fun t : runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
          braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ⟶
        lunitInv (unitObj B) ≫ (dR.braided.coev ⊗ₘ dS.braided.coev) ≫ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫
          braid (S ⊗ dR.dual) (R ⊗ dS.dual) =>
      𝟙 (halfOpenHeadMirror dR dS M N ≫ braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S)) ⊗≫
        t ⊗≫ 𝟙 (halfOpenHeadLower dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual))) key
  beta_reduce at key'
  simp only [headSwapMirror, neckBridgeHead, ShadowEvents.headSwap, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

/-- **(HEAD′)** (a proposition; NOT proved here): the head square of (A-κ) against the PRIME tail `tailSlidePrime dR dS`, with the necklace
head in the order of the lower opening: the mirror opening k1°…k13° behind `β_R⁻¹`, the slide chain of (J′) on the tail, the inverse
mirror head swap of the exchanged data and `neckBridgeHead dS dR N M` on the head, equal `h ; k1…k13`. Raw events; no triangle
2-cell. -/
def KappaHeadSquarePrime : Prop :=
  ((dR.transport (M ≫ (dS.T ≫ N))).symm ≪≫ kappaMirror dR dS M N ≪≫ (kappaMirrorTail_14 dR dS M N).symm) ≪⊗≫
      whiskerLeftIso (halfOpenHeadMirror dR dS M N) (tailSlidePrime dR dS) ≪⊗≫
      whiskerRightIso (headSwapMirror dS dR N M).symm
        ((braid dS.dual R ⊗ₘ braid dR.dual S) ≫ ShadowEvents.halfOpenTail dR.braided dS.braided) ≪⊗≫
      whiskerRightIso (neckBridgeHead dS dR N M) (ShadowEvents.halfOpenTail dR.braided dS.braided) ≪⊗≫
      Iso.refl (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫
        ShadowEvents.halfOpenTail dR.braided dS.braided) =
    (kappaHead dR dS M N ≪≫ ShadowEvents.kappaLower dR.braided dS.braided M N ≪≫
        (ShadowEvents.kappaTail₁₄ dR.braided dS.braided M N).symm) ≪⊗≫
      Iso.refl (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫
        ShadowEvents.halfOpenTail dR.braided dS.braided)

/-- **(HEAD) from (HEAD′)**: `tailBridgeSlidesB_eq_prime`, the swap at the head (H6), coherence of `⊙`. -/
theorem kappaHeadSquare_of_prime (h : KappaHeadSquarePrime dR dS M N) :
    KappaHeadSquare dR dS M N (tailBridgeSlidesB dR dS) := by
  unfold KappaHeadSquare
  unfold KappaHeadSquarePrime at h
  rw [tailBridgeSlidesB_eq_prime]
  apply Iso.ext
  have h6 := congrArg Iso.hom (headSwapSquare dR dS M N)
  have h0 := congrArg Iso.hom h
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h0 h6
  have key := KappaHeadPrimeAbstract.assembly
    (((dR.transport (M ≫ (dS.T ≫ N))).inv ≫ (kappaMirror dR dS M N).hom ≫ (kappaMirrorTail_14 dR dS M N).inv) ⊗≫
      𝟙 (halfOpenHeadMirror dR dS M N ≫ halfOpenTailMirror dR dS))
    ((tailSlidePrime dR dS).hom ⊗≫
      𝟙 (braid (dR.dual ⊗ S) (dS.dual ⊗ R) ≫ (braid dS.dual R ⊗ₘ braid dR.dual S) ≫
        ShadowEvents.halfOpenTail dR.braided dS.braided))
    (braidNat (braid dR.dual S) (braid dS.dual R)).inv (neckBridgeHead dR dS M N).hom
    ((headSwapMirror dS dR N M).inv ⊗≫ 𝟙 (halfOpenHeadMirror dS dR N M))
    ((neckBridgeHead dS dR N M).hom ⊗≫ 𝟙 (ShadowEvents.halfOpenHead dR.braided dS.braided M N))
    ((ShadowEvents.headSwap dR.braided dS.braided M N).hom ⊗≫
      𝟙 (halfOpenHeadLower dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual)))
    (((kappaHead dR dS M N).hom ≫ (ShadowEvents.kappaLower dR.braided dS.braided M N).hom ≫
        (ShadowEvents.kappaTail₁₄ dR.braided dS.braided M N).inv) ⊗≫
      𝟙 (ShadowEvents.halfOpenHead dR.braided dS.braided M N ≫ ShadowEvents.halfOpenTail dR.braided dS.braided))
    (by refine Eq.trans ?_ (h6.trans ?_) <;> bicategory)
    (by refine Eq.trans ?_ (h0.trans ?_) <;> bicategory)
  have key' := congrArg
    (fun t : dR.sh (M ≫ (dS.T ≫ N)) ⟶ halfOpenHeadLower dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
        ShadowEvents.halfOpenTail dR.braided dS.braided =>
      t ⊗≫ 𝟙 (halfOpenHeadLower dR dS M N ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) ≫
        ShadowEvents.halfOpenTail dR.braided dS.braided)) key
  beta_reduce at key'
  simp only [halfOpenBridge, tailLastCell, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key'.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
