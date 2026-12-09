import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The seam square of the scalar box, abstractly: three pasting lemmas over an arbitrary bicategory

Three theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure
(proved by SHEAF G2 hand sg for G4, 2026-12-02; the text is generated, by G2's script
`lean/.sandbox/G2/swaps_residue_sg/g4loan/gen_seam.py`). One letter per 1-cell and per 2-cell; the facts of the monoidal bicategory
enter as hypotheses, each written as an equation of two flat chains of whiskered cells joined by `⊗≫`. The only application is the
proof of the seam square `ShadowEventsUpper.scBoxSeamCore` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCoreProof`).
There `I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `ν` the syllepsis, `[s]_W` the right scalar box of a scalar
`s : I ⟶ I` at the 0-cell `W` and `S_x : [s] ≫ x ≅ x ≫ [s]` its centrality at a 1-cell `x`; with `A'` the second 0-cell of the events,
`h : A ⟶ A` the composite box and `p = A' ⊗ A`, `q = A ⊗ A'`, the letters are (read off the types of the cells that the application
passes):

`b' = b_{A',A} : p ⟶ q`, `b = b_{A,A'} : q ⟶ p`, `hx = h ⊗ U_{A'}`, `bs = [s]_A ⊗ U_{A'}`, `th = U_{A'} ⊗ h`, `bt = U_{A'} ⊗ [s]_A`,
`BB = [s]_{A'⊗A}`, `BA = [s]_{A⊗A'}`, `BI = [s]_I`, `sI = s`, `c'` the source and `e'` the sink of the events, `mx` the box
`(f ⊙ [s] ⊙ g) ⊗ U_{A'}` with the scalar box between its two parts;

`ν' = ν_{A',A} : b' ≫ b ≅ 𝟙`, `ν = ν_{A,A'} : b ≫ b' ≅ 𝟙`, `bnL`, `bnR`, `bnh` the pseudonaturality squares of the braiding at
`(U_{A'}, [s]_A)`, `([s]_A, U_{A'})`, `(U_{A'}, h)`, `stl : bt ≅ BB` the reading of the small box under `U_{A'} ⊗ −` as the big box,
`TS : bs ≫ hx ⟶ hx ≫ bs` and `Tth : bt ≫ th ⟶ th ≫ bt` the centrality `S_h` under `− ⊗ U_{A'}` and under `U_{A'} ⊗ −`, `Sth`, `Su`, `Sb'`,
`Shx`, `Sb`, `Sc'`, `Se'`, `SW`, `Se` the centralities at `th`, at `b' ≫ hx ≫ b`, at `b'`, `hx`, `b`, `c'`, `e'`, at the whole upper word
`c' ≫ b' ≫ hx ≫ e'` and at `b' ≫ e'`, `su : BI ≅ sI` the scalar box at the unit 0-cell read as the scalar, `SL : mx ⟶ bs ≫ hx` and
`SR : mx ⟶ hx ≫ bs` the two ways of bringing the scalar box to an end of the box and splitting the box by the tensorator.

* `scBoxSeam_crossings_abs` — THE TWO CROSSINGS OF THE SEAM. On the word `b' ≫ bs ≫ hx ≫ b`: `TS`, then the crossing `bnR` to the right of the seam,
  then `stl`, equals the crossing `bnL` inverted to the left of the seam, then `stl`, then the centrality `Su` of the big box at
  `b' ≫ hx ≫ b`. Hypotheses: `hm12` the interchange of the braiding with the product of an identity square and the centrality square at
  `h`; `hm3` the modification axiom of the syllepsis `ν'` at `(U_{A'}, [s]_A)`; `hQ4` the centrality of the big box at `th` through `stl`;
  `hN` the naturality of the centrality of the big box at the 2-cell `bnh⁻¹ ▷ b ; th ◁ ν'` from `b' ≫ hx ≫ b` to `th`. Proof: the pairs
  `bnL⁻¹ ; bnL` and `bnh⁻¹ ; bnh` are inserted in front, `hm12`; two interchanges; the pair `ν' ; ν'⁻¹` is inserted, `hm3`; two
  interchanges, `hQ4`; two interchanges, `hN`; the pairs of `ν'` and of `bnh` cancel.
* `scBoxSeam_core_abs` — THE CORE. On the word `b' ≫ bs ≫ hx ≫ b ≫ b'`: closing the two braidings by `ν`, then `bnL⁻¹`, `stl`, `Sb'`, `Shx`,
  equals `TS`, `bnR`, `stl`, `Sb'`, then `ν`. Hypotheses: `hK` the conclusion of `scBoxSeam_crossings_abs`; `hFu` the centrality at `b' ≫ hx ≫ b` as
  the pasting of `Sb'`, `Shx`, `Sb`; `hNν` the pasting of `Sb`, `Sb'` followed by `ν` equals `ν` (the multiplicativity of the centrality,
  its naturality at `ν` and its value at an identity 1-cell, in one equation). Proof: `hK`, `hFu`, `hNν`, then `ν` passes four cells by
  interchange.
* `scBoxSeam_square_abs` — THE SEAM SQUARE, both sides as flat chains on the word `c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e'`. Left: `ν`, `SL`, `bnL⁻¹`, `stl`, the
  centrality at the source inverted (`Sc'⁻¹`), `su`, then `su⁻¹`, the centrality `SW` at the whole upper word, `su`. Right: `SR`, `bnR`,
  `stl`, the centrality `Se` at `b' ≫ e'`, `su`, then `ν`. Hypotheses: `hcore` the conclusion of `scBoxSeam_core_abs`; `hslot` the slot fact
  `SL ; TS = SR`; `hFW`, `hFe` the centralities `SW`, `Se` as pastings of `Sc'`, `Sb'`, `Shx`, `Se'`. Proof: the pair of `su` cancels,
  `hFW`, the pair of `Sc'` cancels, `ν` passes `SL`, `hcore`, `hslot`, `ν` passes `Se'` and `su`, `hFe`.

Every step of a proof is a regrouping by the tactic `bicategory` followed by ONE rewriting: an interchange (`whisker_exchange`), a
hypothesis, or `Iso.hom_inv_id` / `Iso.inv_hom_id` to cancel or to insert an inverse pair.

**Source.** No document states them; they are the bookkeeping of the seam square, separated from the monoidal bicategory so that each
step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

/-- **The two crossings of the seam** (letters: `b' = b_{A′,A}`, `b = b_{A,A′}`, `hx = h ⊗ U`, `bs = [s] ⊗ U`, `th = U ⊗ h`, `bt = U ⊗ [s]`, `BB` the big box). The slot centrality `TS`, the crossing `bnR` to the right of the seam and the reading `stl` of the small box as the big box are the crossing `bnL` inverted to the left of the seam, `stl`, and the centrality `Su` of the big box at `b' ≫ hx ≫ b`. Hypotheses: `hm12` the interchange of the braiding with the product square (the landed `braidNat_interchange`, hom form), `hm3` the modification axiom of the syllepsis `ν'` at `(U, [s])`, `hQ4` the centrality of the big box at `th` through `stl`, `hN` the naturality of the centrality at `ι = bnh⁻¹ ▷ b ; th ◁ ν'`. Proof: insert `bnL⁻¹ ; bnL` and `bnh⁻¹ ; bnh` in front, `hm12`; two interchanges; insert `ν' ; ν'⁻¹`, `hm3`; `hQ4`; `hN`; the two inserted pairs cancel. -/
theorem scBoxSeam_crossings_abs {C : Type u} [Bicategory.{w, v} C] {p q : C} {b' : p ⟶ q} {b : q ⟶ p} {hx bs : q ⟶ q} {th bt BB : p ⟶ p}
    {ν' : b' ≫ b ≅ 𝟙 p} {bnL : bt ≫ b' ≅ b' ≫ bs} {bnR : bs ≫ b ≅ b ≫ bt} {bnh : th ≫ b' ≅ b' ≫ hx} {stl : bt ≅ BB}
    {TS : bs ≫ hx ⟶ hx ≫ bs} {Tth : bt ≫ th ⟶ th ≫ bt} {Sth : BB ≫ th ⟶ th ≫ BB} {Su : BB ≫ b' ≫ hx ≫ b ⟶ (b' ≫ hx ≫ b) ≫ BB}
    (hm12 : 𝟙 (bt ≫ th ≫ b') ⊗≫ bt ◁ bnh.hom ⊗≫ bnL.hom ▷ hx ⊗≫ b' ◁ TS ⊗≫ 𝟙 (b' ≫ hx ≫ bs) = 𝟙 (bt ≫ th ≫ b') ⊗≫ Tth ▷ b' ⊗≫ th ◁ bnL.hom ⊗≫ bnh.hom ▷ bs
          ⊗≫ 𝟙 (b' ≫ hx ≫ bs))
    (hm3 : 𝟙 (bt ≫ b' ≫ b) ⊗≫ bt ◁ ν'.hom ⊗≫ 𝟙 (bt) = 𝟙 (bt ≫ b' ≫ b) ⊗≫ bnL.hom ▷ b ⊗≫ b' ◁ bnR.hom ⊗≫ ν'.hom ▷ bt ⊗≫ 𝟙 (bt))
    (hQ4 : 𝟙 (bt ≫ th) ⊗≫ stl.hom ▷ th ⊗≫ Sth ⊗≫ 𝟙 (th ≫ BB) = 𝟙 (bt ≫ th) ⊗≫ Tth ⊗≫ th ◁ stl.hom ⊗≫ 𝟙 (th ≫ BB))
    (hN : 𝟙 (BB ≫ b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ bnh.inv ▷ (b ≫ BB) ⊗≫ th ◁ (ν'.hom ▷ BB) ⊗≫ 𝟙 (th ≫ BB) = 𝟙 (BB ≫ b' ≫ hx ≫ b) ⊗≫ BB ◁ (bnh.inv ▷ b) ⊗≫
          (BB ≫ th) ◁ ν'.hom ⊗≫ Sth ⊗≫ 𝟙 (th ≫ BB)) :
    𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ b' ◁ (TS ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) =
      𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by
  calc 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ b' ◁ (TS ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB)
      = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ b' ◁ (TS ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := rfl
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ (𝟙 (b' ≫ bs) ▷ (hx ≫ b)) ⊗≫ b' ◁ (TS ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ ((bnL.inv ≫ bnL.hom) ▷ (hx ≫ b)) ⊗≫ b' ◁ (TS ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx
          ≫ b ≫ BB) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ (bt ◁ (𝟙 (b' ≫ hx) ▷ b)) ⊗≫ bnL.hom ▷ (hx ≫ b) ⊗≫ b' ◁ (TS ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom ⊗≫
          (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ (bt ◁ ((bnh.inv ≫ bnh.hom) ▷ b)) ⊗≫ bnL.hom ▷ (hx ≫ b) ⊗≫ b' ◁ (TS ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom
          ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ ((𝟙 (bt ≫ th ≫ b') ⊗≫ bt ◁ bnh.hom ⊗≫ bnL.hom ▷ hx ⊗≫ b' ◁ TS ⊗≫ 𝟙 (b'
          ≫ hx ≫ bs)) ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ ((𝟙 (bt ≫ th ≫ b') ⊗≫ Tth ▷ b' ⊗≫ th ◁ bnL.hom ⊗≫ bnh.hom ▷ bs ⊗≫ 𝟙
          (b' ≫ hx ≫ bs)) ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [hm12]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ Tth ▷ (b' ≫ b) ⊗≫ th ◁ (bnL.hom ▷ b) ⊗≫ (((bnh.hom) ▷ (bs ≫ b) ≫ (b' ≫ hx) ◁
          (bnR.hom))) ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ Tth ▷ (b' ≫ b) ⊗≫ th ◁ (bnL.hom ▷ b) ⊗≫ (((th ≫ b') ◁ (bnR.hom) ≫
          (bnh.hom) ▷ (b ≫ bt))) ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [← whisker_exchange]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ Tth ▷ (b' ≫ b) ⊗≫ th ◁ (bnL.hom ▷ b) ⊗≫ (th ≫ b') ◁ bnR.hom ⊗≫
          (((bnh.hom ▷ b) ▷ (bt) ≫ ((b' ≫ hx) ≫ b) ◁ (stl.hom))) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ Tth ▷ (b' ≫ b) ⊗≫ th ◁ (bnL.hom ▷ b) ⊗≫ (th ≫ b') ◁ bnR.hom ⊗≫ ((((th
          ≫ b') ≫ b) ◁ (stl.hom) ≫ (bnh.hom ▷ b) ▷ (BB))) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [← whisker_exchange]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ Tth ▷ (b' ≫ b) ⊗≫ th ◁ (bnL.hom ▷ b) ⊗≫ (th ≫ b') ◁ bnR.hom ⊗≫ (th ◁
          (𝟙 (b' ≫ b) ▷ bt)) ⊗≫ (th ≫ b' ≫ b) ◁ stl.hom ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ Tth ▷ (b' ≫ b) ⊗≫ th ◁ (bnL.hom ▷ b) ⊗≫ (th ≫ b') ◁ bnR.hom ⊗≫ (th ◁
          ((ν'.hom ≫ ν'.inv) ▷ bt)) ⊗≫ (th ≫ b' ≫ b) ◁ stl.hom ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ Tth ▷ (b' ≫ b) ⊗≫ (th ◁ (𝟙 (bt ≫ b' ≫ b) ⊗≫ bnL.hom ▷ b ⊗≫ b' ◁ bnR.hom
          ⊗≫ ν'.hom ▷ bt ⊗≫ 𝟙 (bt))) ⊗≫ th ◁ (ν'.inv ▷ bt) ⊗≫ (th ≫ b' ≫ b) ◁ stl.hom ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ Tth ▷ (b' ≫ b) ⊗≫ (th ◁ (𝟙 (bt ≫ b' ≫ b) ⊗≫ bt ◁ ν'.hom ⊗≫ 𝟙 (bt))) ⊗≫ th ◁
          (ν'.inv ▷ bt) ⊗≫ (th ≫ b' ≫ b) ◁ stl.hom ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [← hm3]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ (((Tth) ▷ (b' ≫ b) ≫ (th ≫ bt) ◁ (ν'.hom))) ⊗≫ th ◁ (ν'.inv ▷ bt) ⊗≫
          (th ≫ b' ≫ b) ◁ stl.hom ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ (((bt ≫ th) ◁ (ν'.hom) ≫ (Tth) ▷ (𝟙 p))) ⊗≫ th ◁ (ν'.inv ▷ bt) ⊗≫ (th
          ≫ b' ≫ b) ◁ stl.hom ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [← whisker_exchange]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ (bt ≫ th) ◁ ν'.hom ⊗≫ Tth ⊗≫ (th ◁ ((ν'.inv) ▷ (bt) ≫ (b' ≫ b) ◁
          (stl.hom))) ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ (bt ≫ th) ◁ ν'.hom ⊗≫ Tth ⊗≫ (th ◁ ((𝟙 p) ◁ (stl.hom) ≫ (ν'.inv) ▷
          (BB))) ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [← whisker_exchange]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ (bt ≫ th) ◁ ν'.hom ⊗≫ ((𝟙 (bt ≫ th) ⊗≫ Tth ⊗≫ th ◁ stl.hom ⊗≫ 𝟙 (th ≫ BB)))
          ⊗≫ th ◁ (ν'.inv ▷ BB) ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ (bt ≫ th) ◁ ν'.hom ⊗≫ ((𝟙 (bt ≫ th) ⊗≫ stl.hom ▷ th ⊗≫ Sth ⊗≫ 𝟙 (th ≫ BB)))
          ⊗≫ th ◁ (ν'.inv ▷ BB) ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [← hQ4]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ ((((bt) ≫ th) ◁ (ν'.hom) ≫ (stl.hom ▷ th) ▷ (𝟙 p))) ⊗≫ Sth ⊗≫ th ◁
          (ν'.inv ▷ BB) ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ bt ◁ (bnh.inv ▷ b) ⊗≫ (((stl.hom ▷ th) ▷ (b' ≫ b) ≫ ((BB) ≫ th) ◁ (ν'.hom))) ⊗≫ Sth ⊗≫ th ◁
          (ν'.inv ▷ BB) ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [whisker_exchange]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ ((((bt) ◁ (bnh.inv) ≫ (stl.hom) ▷ (th ≫ b')) ▷ b)) ⊗≫ (BB ≫ th) ◁ ν'.hom ⊗≫ Sth ⊗≫ th ◁
          (ν'.inv ▷ BB) ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ ((((stl.hom) ▷ (b' ≫ hx) ≫ (BB) ◁ (bnh.inv)) ▷ b)) ⊗≫ (BB ≫ th) ◁ ν'.hom ⊗≫ Sth ⊗≫ th ◁
          (ν'.inv ▷ BB) ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [whisker_exchange]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b) ⊗≫ ((𝟙 (BB ≫ b' ≫ hx ≫ b) ⊗≫ BB ◁ (bnh.inv ▷ b) ⊗≫ (BB ≫ th) ◁ ν'.hom
          ⊗≫ Sth ⊗≫ 𝟙 (th ≫ BB))) ⊗≫ th ◁ (ν'.inv ▷ BB) ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b) ⊗≫ ((𝟙 (BB ≫ b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ bnh.inv ▷ (b ≫ BB) ⊗≫ th ◁
          (ν'.hom ▷ BB) ⊗≫ 𝟙 (th ≫ BB))) ⊗≫ th ◁ (ν'.inv ▷ BB) ⊗≫ bnh.hom ▷ (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [← hN]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ bnh.inv ▷ (b ≫ BB) ⊗≫ (th ◁ ((ν'.hom ≫ ν'.inv) ▷ BB)) ⊗≫ bnh.hom ▷
          (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ bnh.inv ▷ (b ≫ BB) ⊗≫ (th ◁ (𝟙 (b' ≫ b) ▷ BB)) ⊗≫ bnh.hom ▷
          (b ≫ BB) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ ((bnh.inv ≫ bnh.hom) ▷ (b ≫ BB)) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ (𝟙 (b' ≫ hx) ▷ (b ≫ BB)) ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) := by bicategory

/-- **The core of the seam square from its two crossings**: on the word `b' ≫ bs ≫ hx ≫ b ≫ b'`, closing the two braidings by `ν` and carrying the box across the seam to the LEFT (`bnL⁻¹`, `stl`), then through `b'` and `hx` by the centralities `Sb'`, `Shx`, is the slot centrality `TS`, the crossing to the RIGHT (`bnR`, `stl`), the centrality `Sb'` and then `ν`. Hypotheses: `hK` the conclusion of `scBoxSeam_crossings_abs`, `hFu` the multiplicativity of the centrality along `b' ≫ hx ≫ b`, `hNν` its multiplicativity along `b ≫ b'` with its naturality at `ν` and its value at the identity 1-cell. Proof: `hK`, `hFu`, `hNν`, then `ν` passes four disjoint cells. -/
theorem scBoxSeam_core_abs {C : Type u} [Bicategory.{w, v} C] {p q : C} {b' : p ⟶ q} {b : q ⟶ p} {hx bs BA : q ⟶ q} {bt BB : p ⟶ p}
    {ν : b ≫ b' ≅ 𝟙 q} {bnL : bt ≫ b' ≅ b' ≫ bs} {bnR : bs ≫ b ≅ b ≫ bt} {stl : bt ≅ BB}
    {TS : bs ≫ hx ⟶ hx ≫ bs} {Su : BB ≫ b' ≫ hx ≫ b ⟶ (b' ≫ hx ≫ b) ≫ BB}
    {Sb' : BB ≫ b' ⟶ b' ≫ BA} {Shx : BA ≫ hx ⟶ hx ≫ BA} {Sb : BA ≫ b ⟶ b ≫ BB}
    (hK : 𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ b' ◁ (TS ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) = 𝟙 (b' ≫ bs ≫ hx ≫ b)
          ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB))
    (hFu : 𝟙 (BB ≫ b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB) = 𝟙 (BB ≫ b' ≫ hx ≫ b) ⊗≫ Sb' ▷ (hx ≫ b) ⊗≫ b' ◁ (Shx ▷ b) ⊗≫ (b' ≫ hx) ◁ Sb ⊗≫ 𝟙
          (b' ≫ hx ≫ b ≫ BB))
    (hNν : 𝟙 (BA ≫ b ≫ b') ⊗≫ Sb ▷ b' ⊗≫ b ◁ Sb' ⊗≫ ν.hom ▷ BA ⊗≫ 𝟙 (BA) = 𝟙 (BA ≫ b ≫ b') ⊗≫ BA ◁ ν.hom ⊗≫ 𝟙 (BA)) :
    𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ (b' ≫ bs ≫ hx) ◁ ν.hom ⊗≫ bnL.inv ▷ hx ⊗≫ stl.hom ▷ (b' ≫ hx) ⊗≫ Sb' ▷ hx ⊗≫ b' ◁ Shx ⊗≫ 𝟙 (b' ≫ hx ≫ BA) =
      𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ b' ◁ (TS ▷ (b ≫ b')) ⊗≫ (b' ≫ hx) ◁ (bnR.hom ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ (stl.hom ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ Sb' ⊗≫
            (b' ≫ hx) ◁ (ν.hom ▷ BA) ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by
  refine Eq.symm ?_
  calc 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ b' ◁ (TS ▷ (b ≫ b')) ⊗≫ (b' ≫ hx) ◁ (bnR.hom ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ (stl.hom ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ Sb' ⊗≫
        (b' ≫ hx) ◁ (ν.hom ▷ BA) ⊗≫ 𝟙 (b' ≫ hx ≫ BA)
      = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ b' ◁ (TS ▷ (b ≫ b')) ⊗≫ (b' ≫ hx) ◁ (bnR.hom ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ (stl.hom ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ Sb'
            ⊗≫ (b' ≫ hx) ◁ (ν.hom ▷ BA) ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := rfl
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ ((𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ b' ◁ (TS ▷ b) ⊗≫ (b' ≫ hx) ◁ bnR.hom ⊗≫ (b' ≫ hx ≫ b) ◁ stl.hom ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB)) ▷ b')
          ⊗≫ (b' ≫ hx ≫ b) ◁ Sb' ⊗≫ (b' ≫ hx) ◁ (ν.hom ▷ BA) ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ ((𝟙 (b' ≫ bs ≫ hx ≫ b) ⊗≫ bnL.inv ▷ (hx ≫ b) ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB)) ▷ b')
          ⊗≫ (b' ≫ hx ≫ b) ◁ Sb' ⊗≫ (b' ≫ hx) ◁ (ν.hom ▷ BA) ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by rw [hK]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ bnL.inv ▷ (hx ≫ b ≫ b') ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b ≫ b') ⊗≫ ((𝟙 (BB ≫ b' ≫ hx ≫ b) ⊗≫ Su ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB)) ▷ b')
          ⊗≫ (b' ≫ hx ≫ b) ◁ Sb' ⊗≫ (b' ≫ hx) ◁ (ν.hom ▷ BA) ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ bnL.inv ▷ (hx ≫ b ≫ b') ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b ≫ b') ⊗≫ ((𝟙 (BB ≫ b' ≫ hx ≫ b) ⊗≫ Sb' ▷ (hx ≫ b) ⊗≫ b' ◁
          (Shx ▷ b) ⊗≫ (b' ≫ hx) ◁ Sb ⊗≫ 𝟙 (b' ≫ hx ≫ b ≫ BB)) ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ Sb' ⊗≫ (b' ≫ hx) ◁ (ν.hom ▷ BA) ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by rw [hFu]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ bnL.inv ▷ (hx ≫ b ≫ b') ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b ≫ b') ⊗≫ Sb' ▷ (hx ≫ b ≫ b') ⊗≫ b' ◁ (Shx ▷ (b ≫ b')) ⊗≫
          ((b' ≫ hx) ◁ (𝟙 (BA ≫ b ≫ b') ⊗≫ Sb ▷ b' ⊗≫ b ◁ Sb' ⊗≫ ν.hom ▷ BA ⊗≫ 𝟙 (BA))) ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ bnL.inv ▷ (hx ≫ b ≫ b') ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b ≫ b') ⊗≫ Sb' ▷ (hx ≫ b ≫ b') ⊗≫ b' ◁ (Shx ▷ (b ≫ b')) ⊗≫
          ((b' ≫ hx) ◁ (𝟙 (BA ≫ b ≫ b') ⊗≫ BA ◁ ν.hom ⊗≫ 𝟙 (BA))) ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by rw [hNν]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ bnL.inv ▷ (hx ≫ b ≫ b') ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b ≫ b') ⊗≫ Sb' ▷ (hx ≫ b ≫ b') ⊗≫ (b' ◁ ((Shx) ▷ (b ≫ b') ≫
          (hx ≫ BA) ◁ (ν.hom))) ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ bnL.inv ▷ (hx ≫ b ≫ b') ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b ≫ b') ⊗≫ Sb' ▷ (hx ≫ b ≫ b') ⊗≫ (b' ◁ ((BA ≫ hx) ◁ (ν.hom)
          ≫ (Shx) ▷ (𝟙 q))) ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by rw [← whisker_exchange]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ bnL.inv ▷ (hx ≫ b ≫ b') ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b ≫ b') ⊗≫ (((Sb' ▷ hx) ▷ (b ≫ b') ≫ ((b' ≫ BA) ≫ hx) ◁
          (ν.hom))) ⊗≫ b' ◁ Shx ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ bnL.inv ▷ (hx ≫ b ≫ b') ⊗≫ stl.hom ▷ (b' ≫ hx ≫ b ≫ b') ⊗≫ ((((BB ≫ b') ≫ hx) ◁ (ν.hom) ≫ (Sb' ▷ hx) ▷ (𝟙 q)))
          ⊗≫ b' ◁ Shx ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by rw [← whisker_exchange]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ bnL.inv ▷ (hx ≫ b ≫ b') ⊗≫ (((stl.hom ▷ (b' ≫ hx)) ▷ (b ≫ b') ≫ ((BB) ≫ (b' ≫ hx)) ◁ (ν.hom))) ⊗≫ Sb' ▷ hx ⊗≫ b' ◁ Shx
          ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ bnL.inv ▷ (hx ≫ b ≫ b') ⊗≫ ((((bt) ≫ (b' ≫ hx)) ◁ (ν.hom) ≫ (stl.hom ▷ (b' ≫ hx)) ▷ (𝟙 q))) ⊗≫ Sb' ▷ hx ⊗≫ b' ◁ Shx
          ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by rw [← whisker_exchange]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ (((bnL.inv ▷ hx) ▷ (b ≫ b') ≫ ((bt ≫ b') ≫ hx) ◁ (ν.hom))) ⊗≫ stl.hom ▷ (b' ≫ hx) ⊗≫ Sb' ▷ hx ⊗≫ b' ◁ Shx ⊗≫ 𝟙
          (b' ≫ hx ≫ BA) := by bicategory
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ ((((b' ≫ bs) ≫ hx) ◁ (ν.hom) ≫ (bnL.inv ▷ hx) ▷ (𝟙 q))) ⊗≫ stl.hom ▷ (b' ≫ hx) ⊗≫ Sb' ▷ hx ⊗≫ b' ◁ Shx ⊗≫ 𝟙
          (b' ≫ hx ≫ BA) := by rw [← whisker_exchange]
    _ = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ (b' ≫ bs ≫ hx) ◁ ν.hom ⊗≫ bnL.inv ▷ hx ⊗≫ stl.hom ▷ (b' ≫ hx) ⊗≫ Sb' ▷ hx ⊗≫ b' ◁ Shx ⊗≫ 𝟙 (b' ≫ hx ≫ BA) := by bicategory

/-- **The seam square from its core**, both sides as flat chains of cells on the word `c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e'` (`mx` the box `(f ⊙ [s] ⊙ g) ⊗ U`). LEFT: `ν`, the slot move `SL`, the crossing `bnL⁻¹`, `stl`, back through the source (`Sc'⁻¹`), `su`, then `su⁻¹`, the centrality `SW` at the whole upper word, `su`. RIGHT: the slot move `SR`, the crossing `bnR`, `stl`, the centrality `Se` at the sink `b' ≫ e'`, `su`, `ν`. Hypotheses: `hcore` (`scBoxSeam_core_abs`), `hslot` the slot fact `SL ; TS = SR`, `hFW`, `hFe` the multiplicativity of the centrality along the upper word and along `b' ≫ e'`. Proof: `su` and `Sc'` cancel, `ν` passes `SL`, `hcore`, `hslot`, `ν` passes `Se'` and `su`, `hFe`. -/
theorem scBoxSeam_square_abs {C : Type u} [Bicategory.{w, v} C] {i p q : C} {c' : i ⟶ p} {b' : p ⟶ q} {b : q ⟶ p} {e' : q ⟶ i} {mx hx bs BA : q ⟶ q}
    {bt BB : p ⟶ p} {BI sI : i ⟶ i} {ν : b ≫ b' ≅ 𝟙 q} {bnL : bt ≫ b' ≅ b' ≫ bs} {bnR : bs ≫ b ≅ b ≫ bt} {stl : bt ≅ BB}
    {su : BI ≅ sI} {Sc' : BI ≫ c' ≅ c' ≫ BB} {TS : bs ≫ hx ⟶ hx ≫ bs} {Sb' : BB ≫ b' ⟶ b' ≫ BA} {Shx : BA ≫ hx ⟶ hx ≫ BA}
    {Se' : BA ≫ e' ⟶ e' ≫ BI} {SL : mx ⟶ bs ≫ hx} {SR : mx ⟶ hx ≫ bs}
    {SW : BI ≫ c' ≫ b' ≫ hx ≫ e' ⟶ (c' ≫ b' ≫ hx ≫ e') ≫ BI} {Se : BB ≫ b' ≫ e' ⟶ (b' ≫ e') ≫ BI}
    (hcore : 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ (b' ≫ bs ≫ hx) ◁ ν.hom ⊗≫ bnL.inv ▷ hx ⊗≫ stl.hom ▷ (b' ≫ hx) ⊗≫ Sb' ▷ hx ⊗≫ b' ◁ Shx ⊗≫ 𝟙 (b' ≫ hx ≫ BA)
          = 𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ b' ◁ (TS ▷ (b ≫ b')) ⊗≫ (b' ≫ hx) ◁ (bnR.hom ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ (stl.hom ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ Sb'
          ⊗≫ (b' ≫ hx) ◁ (ν.hom ▷ BA) ⊗≫ 𝟙 (b' ≫ hx ≫ BA))
    (hslot : 𝟙 (mx) ⊗≫ SL ⊗≫ TS ⊗≫ 𝟙 (hx ≫ bs) = 𝟙 (mx) ⊗≫ SR ⊗≫ 𝟙 (hx ≫ bs))
    (hFW : 𝟙 (BI ≫ c' ≫ b' ≫ hx ≫ e') ⊗≫ SW ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ BI) = 𝟙 (BI ≫ c' ≫ b' ≫ hx ≫ e') ⊗≫ Sc'.hom ▷ (b' ≫ hx ≫ e') ⊗≫ c' ◁ (Sb' ▷
          (hx ≫ e')) ⊗≫ (c' ≫ b') ◁ (Shx ▷ e') ⊗≫ (c' ≫ b' ≫ hx) ◁ Se' ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ BI))
    (hFe : 𝟙 (BB ≫ b' ≫ e') ⊗≫ Se ⊗≫ 𝟙 (b' ≫ e' ≫ BI) = 𝟙 (BB ≫ b' ≫ e') ⊗≫ Sb' ▷ e' ⊗≫ b' ◁ Se' ⊗≫ 𝟙 (b' ≫ e' ≫ BI)) :
    𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b' ≫ mx) ◁ (ν.hom ▷ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ e') ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁ (stl.hom ▷ (b'
          ≫ hx ≫ e')) ⊗≫ Sc'.inv ▷ (b' ≫ hx ≫ e') ⊗≫ su.hom ▷ (c' ≫ b' ≫ hx ≫ e') ⊗≫ su.inv ▷ (c' ≫ b' ≫ hx ≫ e') ⊗≫ SW ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom
          ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) =
      𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b') ◁ (SR ▷ (b ≫ b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ (bnR.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁
            (stl.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁ Se ⊗≫ (c' ≫ b' ≫ hx ≫ b ≫ b' ≫ e') ◁ su.hom ⊗≫ (c' ≫ b' ≫ hx) ◁ (ν.hom ▷ (e' ≫ sI)) ⊗≫ 𝟙
            (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by
  calc 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b' ≫ mx) ◁ (ν.hom ▷ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ e') ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁ (stl.hom ▷
        (b' ≫ hx ≫ e')) ⊗≫ Sc'.inv ▷ (b' ≫ hx ≫ e') ⊗≫ su.hom ▷ (c' ≫ b' ≫ hx ≫ e') ⊗≫ su.inv ▷ (c' ≫ b' ≫ hx ≫ e') ⊗≫ SW ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom
        ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI)
      = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b' ≫ mx) ◁ (ν.hom ▷ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ e') ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁ (stl.hom ▷
            (b' ≫ hx ≫ e')) ⊗≫ Sc'.inv ▷ (b' ≫ hx ≫ e') ⊗≫ su.hom ▷ (c' ≫ b' ≫ hx ≫ e') ⊗≫ su.inv ▷ (c' ≫ b' ≫ hx ≫ e') ⊗≫ SW ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom
            ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := rfl
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b' ≫ mx) ◁ (ν.hom ▷ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ e') ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁ (stl.hom ▷
          (b' ≫ hx ≫ e')) ⊗≫ Sc'.inv ▷ (b' ≫ hx ≫ e') ⊗≫ ((su.hom ≫ su.inv) ▷ (c' ≫ b' ≫ hx ≫ e')) ⊗≫ SW ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom ⊗≫ 𝟙 (c'
          ≫ b' ≫ hx ≫ e' ≫ sI) := by bicategory
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b' ≫ mx) ◁ (ν.hom ▷ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ e') ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁ (stl.hom ▷
          (b' ≫ hx ≫ e')) ⊗≫ Sc'.inv ▷ (b' ≫ hx ≫ e') ⊗≫ (𝟙 (BI) ▷ (c' ≫ b' ≫ hx ≫ e')) ⊗≫ SW ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e'
          ≫ sI) := by rw [Iso.hom_inv_id]
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b' ≫ mx) ◁ (ν.hom ▷ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ e') ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁ (stl.hom ▷
          (b' ≫ hx ≫ e')) ⊗≫ Sc'.inv ▷ (b' ≫ hx ≫ e') ⊗≫ ((𝟙 (BI ≫ c' ≫ b' ≫ hx ≫ e') ⊗≫ SW ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ BI))) ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom
          ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by bicategory
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b' ≫ mx) ◁ (ν.hom ▷ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ e') ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁ (stl.hom ▷
          (b' ≫ hx ≫ e')) ⊗≫ Sc'.inv ▷ (b' ≫ hx ≫ e') ⊗≫ ((𝟙 (BI ≫ c' ≫ b' ≫ hx ≫ e') ⊗≫ Sc'.hom ▷ (b' ≫ hx ≫ e') ⊗≫ c' ◁ (Sb' ▷ (hx ≫ e')) ⊗≫ (c'
          ≫ b') ◁ (Shx ▷ e') ⊗≫ (c' ≫ b' ≫ hx) ◁ Se' ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ BI))) ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by rw [hFW]
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b' ≫ mx) ◁ (ν.hom ▷ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ e') ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁ (stl.hom ▷
          (b' ≫ hx ≫ e')) ⊗≫ ((Sc'.inv ≫ Sc'.hom) ▷ (b' ≫ hx ≫ e')) ⊗≫ c' ◁ (Sb' ▷ (hx ≫ e')) ⊗≫ (c' ≫ b') ◁ (Shx ▷ e') ⊗≫ (c' ≫ b' ≫ hx) ◁ Se' ⊗≫
          (c' ≫ b' ≫ hx ≫ e') ◁ su.hom ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by bicategory
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b' ≫ mx) ◁ (ν.hom ▷ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ e') ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁ (stl.hom ▷
          (b' ≫ hx ≫ e')) ⊗≫ (𝟙 (c' ≫ BB) ▷ (b' ≫ hx ≫ e')) ⊗≫ c' ◁ (Sb' ▷ (hx ≫ e')) ⊗≫ (c' ≫ b') ◁ (Shx ▷ e') ⊗≫ (c' ≫ b' ≫ hx) ◁ Se' ⊗≫ (c' ≫ b'
          ≫ hx ≫ e') ◁ su.hom ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ ((c' ≫ b') ◁ (((mx) ◁ (ν.hom) ≫ (SL) ▷ (𝟙 q)) ▷ e')) ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁ (stl.hom ▷
          (b' ≫ hx ≫ e')) ⊗≫ c' ◁ (Sb' ▷ (hx ≫ e')) ⊗≫ (c' ≫ b') ◁ (Shx ▷ e') ⊗≫ (c' ≫ b' ≫ hx) ◁ Se' ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom ⊗≫ 𝟙 (c' ≫ b'
          ≫ hx ≫ e' ≫ sI) := by bicategory
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ ((c' ≫ b') ◁ (((SL) ▷ (b ≫ b') ≫ (bs ≫ hx) ◁ (ν.hom)) ▷ e')) ⊗≫ c' ◁ (bnL.inv ▷ (hx ≫ e')) ⊗≫ c' ◁
          (stl.hom ▷ (b' ≫ hx ≫ e')) ⊗≫ c' ◁ (Sb' ▷ (hx ≫ e')) ⊗≫ (c' ≫ b') ◁ (Shx ▷ e') ⊗≫ (c' ≫ b' ≫ hx) ◁ Se' ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom
          ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by rw [whisker_exchange]
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ (b ≫ b' ≫ e')) ⊗≫ (c' ◁ ((𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ (b' ≫ bs ≫ hx) ◁ ν.hom ⊗≫ bnL.inv ▷ hx
          ⊗≫ stl.hom ▷ (b' ≫ hx) ⊗≫ Sb' ▷ hx ⊗≫ b' ◁ Shx ⊗≫ 𝟙 (b' ≫ hx ≫ BA)) ▷ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ Se' ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom ⊗≫ 𝟙
          (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by bicategory
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b') ◁ (SL ▷ (b ≫ b' ≫ e')) ⊗≫ (c' ◁ ((𝟙 (b' ≫ bs ≫ hx ≫ b ≫ b') ⊗≫ b' ◁ (TS ▷ (b ≫ b')) ⊗≫ (b' ≫ hx) ◁
          (bnR.hom ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ (stl.hom ▷ b') ⊗≫ (b' ≫ hx ≫ b) ◁ Sb' ⊗≫ (b' ≫ hx) ◁ (ν.hom ▷ BA) ⊗≫ 𝟙 (b' ≫ hx ≫ BA)) ▷ e')) ⊗≫ (c' ≫ b'
          ≫ hx) ◁ Se' ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by rw [hcore]
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ ((c' ≫ b') ◁ ((𝟙 (mx) ⊗≫ SL ⊗≫ TS ⊗≫ 𝟙 (hx ≫ bs)) ▷ (b ≫ b' ≫ e'))) ⊗≫ (c' ≫ b' ≫ hx) ◁ (bnR.hom ▷ (b' ≫ e'))
          ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁ (stl.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁ (Sb' ▷ e') ⊗≫ (c' ≫ b' ≫ hx) ◁ (ν.hom ▷ (BA ≫ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ Se'
          ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by bicategory
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ ((c' ≫ b') ◁ ((𝟙 (mx) ⊗≫ SR ⊗≫ 𝟙 (hx ≫ bs)) ▷ (b ≫ b' ≫ e'))) ⊗≫ (c' ≫ b' ≫ hx) ◁ (bnR.hom ▷ (b' ≫ e'))
          ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁ (stl.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁ (Sb' ▷ e') ⊗≫ (c' ≫ b' ≫ hx) ◁ (ν.hom ▷ (BA ≫ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ Se'
          ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by rw [hslot]
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b') ◁ (SR ▷ (b ≫ b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ (bnR.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁
          (stl.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁ (Sb' ▷ e') ⊗≫ ((c' ≫ b' ≫ hx) ◁ ((ν.hom) ▷ (BA ≫ e') ≫ (𝟙 q) ◁ (Se'))) ⊗≫ (c' ≫ b' ≫ hx ≫ e') ◁ su.hom
          ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by bicategory
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b') ◁ (SR ▷ (b ≫ b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ (bnR.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁
          (stl.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁ (Sb' ▷ e') ⊗≫ ((c' ≫ b' ≫ hx) ◁ ((b ≫ b') ◁ (Se') ≫ (ν.hom) ▷ (e' ≫ BI))) ⊗≫ (c' ≫ b' ≫ hx
          ≫ e') ◁ su.hom ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by rw [← whisker_exchange]
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b') ◁ (SR ▷ (b ≫ b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ (bnR.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁
          (stl.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁ (Sb' ▷ e') ⊗≫ (c' ≫ b' ≫ hx ≫ b ≫ b') ◁ Se' ⊗≫ ((c' ≫ b' ≫ hx) ◁ ((ν.hom ▷ e') ▷ (BI) ≫
          ((𝟙 q) ≫ e') ◁ (su.hom))) ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by bicategory
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b') ◁ (SR ▷ (b ≫ b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ (bnR.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁
          (stl.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁ (Sb' ▷ e') ⊗≫ (c' ≫ b' ≫ hx ≫ b ≫ b') ◁ Se' ⊗≫ ((c' ≫ b' ≫ hx) ◁ (((b ≫ b') ≫ e') ◁
          (su.hom) ≫ (ν.hom ▷ e') ▷ (sI))) ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by rw [← whisker_exchange]
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b') ◁ (SR ▷ (b ≫ b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ (bnR.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁
          (stl.hom ▷ (b' ≫ e')) ⊗≫ ((c' ≫ b' ≫ hx ≫ b) ◁ (𝟙 (BB ≫ b' ≫ e') ⊗≫ Sb' ▷ e' ⊗≫ b' ◁ Se' ⊗≫ 𝟙 (b' ≫ e' ≫ BI))) ⊗≫ (c' ≫ b' ≫ hx ≫ b ≫ b'
          ≫ e') ◁ su.hom ⊗≫ (c' ≫ b' ≫ hx) ◁ (ν.hom ▷ (e' ≫ sI)) ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by bicategory
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b') ◁ (SR ▷ (b ≫ b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ (bnR.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁
          (stl.hom ▷ (b' ≫ e')) ⊗≫ ((c' ≫ b' ≫ hx ≫ b) ◁ (𝟙 (BB ≫ b' ≫ e') ⊗≫ Se ⊗≫ 𝟙 (b' ≫ e' ≫ BI))) ⊗≫ (c' ≫ b' ≫ hx ≫ b ≫ b' ≫ e') ◁ su.hom ⊗≫
          (c' ≫ b' ≫ hx) ◁ (ν.hom ▷ (e' ≫ sI)) ⊗≫ 𝟙 (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by rw [← hFe]
    _ = 𝟙 (c' ≫ b' ≫ mx ≫ b ≫ b' ≫ e') ⊗≫ (c' ≫ b') ◁ (SR ▷ (b ≫ b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx) ◁ (bnR.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁
          (stl.hom ▷ (b' ≫ e')) ⊗≫ (c' ≫ b' ≫ hx ≫ b) ◁ Se ⊗≫ (c' ≫ b' ≫ hx ≫ b ≫ b' ≫ e') ◁ su.hom ⊗≫ (c' ≫ b' ≫ hx) ◁ (ν.hom ▷ (e' ≫ sI)) ⊗≫ 𝟙
          (c' ≫ b' ≫ hx ≫ e' ≫ sI) := by bicategory

end Cattrace
