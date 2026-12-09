import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The frame junction of the top square of the junction head core, abstractly

Five theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G2 hand fc for
G4, 2026-12-02; the text is generated, by the script `lean/.sandbox/G2/faceC_fc/g4loan/gen/gen_q1c.py`). One letter per 1-cell and
per 2-isomorphism; the facts of the monoidal bicategory enter as hypotheses. The only application is `jHeadFrameSquare`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.JHeadFrameSquare`). There `b` is the braiding, `a`, `a•` the associator
and its adjoint inverse, `U_W` the identity 1-cell, and at four 0-cells `(R, R', S, S')`, with `Z = R' ⊗ S`, `V = S ⊗ S'`, `W = R ⊗ R'`,
`Y = S' ⊗ R`, the letters are (read off the types of the cells that the application passes):

`ha = a_{R',S,Y}`, `hb = U_{R'} ⊗ a•_{S,S',R}`, `c = a•_{R',V,R}`, `β = b_{R'⊗V,R}`, `d = a•_{R,R',V}` (the source word `ha ≫ hb ≫ c ≫ β ≫ d`),
`p = a•_{Z,S',R}`, `q = a_{R',S,S'} ⊗ U_R`, `q' = a•_{R',S,S'} ⊗ U_R`, `β' = b_{Z⊗S',R}`, `r = U_R ⊗ a_{R',S,S'}`, `r' = U_R ⊗ a•_{R',S,S'}`,
`e = a_{R,Z,S'}`, `e' = a•_{R,Z,S'}`, `f = a_{W,S,S'}`, `f' = a•_{W,S,S'}`, `t' = a•_{R,R',S} ⊗ U_{S'}`, `m = a_{Z,S',R}`,
`hb' = U_{R'} ⊗ a_{S,S',R}`, `ha' = a•_{R',S,Y}`, and `σ` the source word of the cell `P : σ ≅ p ≫ β' ≫ e'`, which is a letter;

`R3`, `R0` the two pentagon cells of the mirror cyclic shift, `π`, `π2` the reversed pentagon at `(R, R', S, S')` and at `(R', S, S', R)`,
`pc` the pentagon cell at `(R', S, S', R)`, `na`, `na'` the pseudonaturality cells of the braiding at `(a_{R',S,S'}, U_R)` and at
`(a•_{R',S,S'}, U_R)`, the units `um`, `ua`, `ue`, `Ur` and the counits `Ce`, `Cf`, `Lb`, `Cq`, `Cr` of the associator and of its whiskerings.

* `jHeadFrame_tail_abs`: behind the source word, `Cf⁻¹`, `π⁻¹`, the units `ue`, `Ur`, `π` and `Cf` compose to `Cr⁻¹` followed by `Ce⁻¹` —
  given the right triangle identities `triE` of `e ⊣ e'` and `triR` of `r ⊣ r'`. Four interchanges, two inverse pairs.
* `jHeadFrame_mid_abs`: `Cq⁻¹` followed by `na` is `Cr⁻¹` followed by `na'⁻¹` — given `hLand`, a relation between `na'⁻¹`, `na⁻¹`, `Cr` and
  `Cq⁻¹` on the word `β ≫ r' ≫ r`. Two inverse pairs.
* `jHeadFrameSquare_left_abs`, `jHeadFrameSquare_right_abs`: each side of the frame junction equals the common chain `Cr⁻¹`, `Ce⁻¹`,
  `na'⁻¹`, `π2`, `ua⁻¹`, `P⁻¹` — the left side by `hR3` (`R3` is `Cq⁻¹`, `π2`, `ua⁻¹`), the middle lemma and interchanges; the right side
  by `hR0` (`R0` is `ue`, `Ur`, `π`, `Cf`), `P⁻¹` carried to the end (it is disjoint from the four cells behind it), the tail lemma, and
  `hπ2` (`π2` is `um`, `pc`, `Lb`).
* `jHeadFrameSquare_abs`: the two sides agree.

Every step replaces a slice of a chain by ONE fact, and the tactic `bicategory` proves the two re-bracketings.

**Source.** No document states it; it is the bookkeeping of `jHeadFrameSquare`, separated from the monoidal bicategory so that each
step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.JHeadFrameSquareAbstract

/-- (T) The tail: `Cf⁻¹`, `π⁻¹`, the units of `e` and of `r`, `π` and `Cf` behind `d` insert `r' ≫ r` and `e' ≫ e` by the inverted counits. -/
theorem jHeadFrame_tail_abs {C : Type u} [Bicategory.{w, v} C] {O4 O5 O7 O8 O9 : C}
    {d : O4 ⟶ O5} {r : O7 ⟶ O4} {r' : O4 ⟶ O7} {e' : O7 ⟶ O8} {e : O8 ⟶ O7} {f' : O5 ⟶ O9} {f : O9 ⟶ O5} {t' : O8 ⟶ O9}
    (Ce : e' ≫ e ≅ 𝟙 O7) (Cf : f' ≫ f ≅ 𝟙 O5) (π : r' ≫ e' ≫ t' ≅ d ≫ f') (Cr : r' ≫ r ≅ 𝟙 O4) (ue : 𝟙 O8 ≅ e ≫ e') (Ur : 𝟙 O7 ≅ r ≫ r')
    (triE : 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ Ce.hom ▷ e' ⊗≫ 𝟙 (e') = 𝟙 (e'))
    (triR : 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ Cr.hom ▷ r' ⊗≫ 𝟙 (r') = 𝟙 (r')) :
    𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ π.inv ▷ f ⊗≫ (r' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) =
      𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by
  have hE1 : 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ Ce.hom ▷ e' ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e') =
      𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ 𝟙 (e' ≫ e ≫ e') := by
    calc 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ Ce.hom ▷ e' ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e')
        = 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ Ce.hom ▷ e' ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e') := rfl
      _ = 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ ((Ce.hom ≫ Ce.inv) ▷ e') ⊗≫ 𝟙 (e' ≫ e ≫ e') := by bicategory
      _ = 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ (𝟙 (e' ≫ e) ▷ e') ⊗≫ 𝟙 (e' ≫ e ≫ e') := by rw [Iso.hom_inv_id]
      _ = 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ 𝟙 (e' ≫ e ≫ e') := by bicategory
  have hE2 : 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ Ce.hom ▷ e' ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e') =
      𝟙 (e') ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e') := by
    calc 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ Ce.hom ▷ e' ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e')
        = 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ Ce.hom ▷ e' ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e') := rfl
      _ = 𝟙 (e') ⊗≫ ((𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ Ce.hom ▷ e' ⊗≫ 𝟙 (e'))) ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e') := by bicategory
      _ = 𝟙 (e') ⊗≫ ((𝟙 (e'))) ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e') := by rw [triE]
      _ = 𝟙 (e') ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e') := by bicategory
  have hEmove : 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ 𝟙 (e' ≫ e ≫ e') = 𝟙 (e') ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e') := hE1.symm.trans hE2
  have hR1 : 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ Cr.hom ▷ r' ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r') =
      𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ 𝟙 (r' ≫ r ≫ r') := by
    calc 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ Cr.hom ▷ r' ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r')
        = 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ Cr.hom ▷ r' ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r') := rfl
      _ = 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ ((Cr.hom ≫ Cr.inv) ▷ r') ⊗≫ 𝟙 (r' ≫ r ≫ r') := by bicategory
      _ = 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ (𝟙 (r' ≫ r) ▷ r') ⊗≫ 𝟙 (r' ≫ r ≫ r') := by rw [Iso.hom_inv_id]
      _ = 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ 𝟙 (r' ≫ r ≫ r') := by bicategory
  have hR2 : 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ Cr.hom ▷ r' ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r') =
      𝟙 (r') ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r') := by
    calc 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ Cr.hom ▷ r' ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r')
        = 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ Cr.hom ▷ r' ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r') := rfl
      _ = 𝟙 (r') ⊗≫ ((𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ Cr.hom ▷ r' ⊗≫ 𝟙 (r'))) ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r') := by bicategory
      _ = 𝟙 (r') ⊗≫ ((𝟙 (r'))) ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r') := by rw [triR]
      _ = 𝟙 (r') ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r') := by bicategory
  have hRmove : 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ 𝟙 (r' ≫ r ≫ r') = 𝟙 (r') ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r') := hR1.symm.trans hR2
  calc 𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ π.inv ▷ f ⊗≫ (r' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d)
      = 𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ π.inv ▷ f ⊗≫ (r' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := rfl
    _ = 𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ π.inv ▷ f ⊗≫ (r' ◁ ((𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ 𝟙 (e' ≫ e ≫ e')) ▷ (t' ≫ f))) ⊗≫ (r' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ π.inv ▷ f ⊗≫ (r' ◁ ((𝟙 (e') ⊗≫ Ce.inv ▷ e' ⊗≫ 𝟙 (e' ≫ e ≫ e')) ▷ (t' ≫ f))) ⊗≫ (r' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by rw [hEmove]
    _ = 𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ π.inv ▷ f ⊗≫ (r' ◁ (((Ce.inv) ▷ (𝟙 O7) ≫ (e' ≫ e) ◁ (Ur.hom)) ▷ (e' ≫ t' ≫ f))) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ π.inv ▷ f ⊗≫ (r' ◁ (((𝟙 O7) ◁ (Ur.hom) ≫ (Ce.inv) ▷ (r ≫ r')) ▷ (e' ≫ t' ≫ f))) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
    _ = 𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ π.inv ▷ f ⊗≫ ((𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ 𝟙 (r' ≫ r ≫ r')) ▷ (e' ≫ t' ≫ f)) ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ r' ≫ e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ π.inv ▷ f ⊗≫ ((𝟙 (r') ⊗≫ Cr.inv ▷ r' ⊗≫ 𝟙 (r' ≫ r ≫ r')) ▷ (e' ≫ t' ≫ f)) ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ r' ≫ e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by rw [hRmove]
    _ = 𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ ((((𝟙 O4) ◁ (π.inv) ≫ (Cr.inv) ▷ (r' ≫ e' ≫ t')) ▷ f)) ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ r' ≫ e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ ((((Cr.inv) ▷ (d ≫ f') ≫ (r' ≫ r) ◁ (π.inv)) ▷ f)) ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ r' ≫ e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by rw [whisker_exchange]
    _ = 𝟙 (d) ⊗≫ ((((𝟙 O4) ≫ d) ◁ (Cf.inv) ≫ (Cr.inv ▷ d) ▷ (f' ≫ f))) ⊗≫ (r' ≫ r) ◁ (π.inv ▷ f) ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ r' ≫ e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (d) ⊗≫ (((Cr.inv ▷ d) ▷ (𝟙 O5) ≫ ((r' ≫ r) ≫ d) ◁ (Cf.inv))) ⊗≫ (r' ≫ r) ◁ (π.inv ▷ f) ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ r' ≫ e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by rw [whisker_exchange]
    _ = 𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ (r' ≫ r ≫ d) ◁ Cf.inv ⊗≫ (r' ◁ ((((𝟙 O7) ≫ r) ◁ (π.inv) ≫ (Ce.inv ▷ r) ▷ (r' ≫ e' ≫ t')) ▷ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ (r' ≫ r ≫ d) ◁ Cf.inv ⊗≫ (r' ◁ (((Ce.inv ▷ r) ▷ (d ≫ f') ≫ ((e' ≫ e) ≫ r) ◁ (π.inv)) ▷ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by rw [whisker_exchange]
    _ = 𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ (r' ◁ (((𝟙 O7) ≫ (r ≫ d)) ◁ (Cf.inv) ≫ (Ce.inv ▷ (r ≫ d)) ▷ (f' ≫ f))) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.inv ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ (r' ◁ ((Ce.inv ▷ (r ≫ d)) ▷ (𝟙 O5) ≫ ((e' ≫ e) ≫ (r ≫ d)) ◁ (Cf.inv))) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.inv ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by rw [whisker_exchange]
    _ = 𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.inv ⊗≫ ((r' ≫ e' ≫ e ≫ r) ◁ ((π.inv ≫ π.hom) ▷ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.inv ⊗≫ ((r' ≫ e' ≫ e ≫ r) ◁ (𝟙 (d ≫ f') ▷ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ ((r' ≫ e' ≫ e ≫ r ≫ d) ◁ (Cf.inv ≫ Cf.hom)) ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ ((r' ≫ e' ≫ e ≫ r ≫ d) ◁ 𝟙 (𝟙 O5)) ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d) := by bicategory

/-- (M) The middle: `Cq⁻¹` then `na` is `Cr⁻¹` then `na'⁻¹`. -/
theorem jHeadFrame_mid_abs {C : Type u} [Bicategory.{w, v} C] {O3 O4 O6 O7 : C}
    {β : O3 ⟶ O4} {q : O6 ⟶ O3} {q' : O3 ⟶ O6} {β' : O6 ⟶ O7} {r : O7 ⟶ O4} {r' : O4 ⟶ O7}
    (na : q ≫ β ≅ β' ≫ r) (na' : q' ≫ β' ≅ β ≫ r') (Cq : q' ≫ q ≅ 𝟙 O3) (Cr : r' ≫ r ≅ 𝟙 O4)
    (hLand : 𝟙 (β ≫ r' ≫ r) ⊗≫ na'.inv ▷ r ⊗≫ q' ◁ na.inv ⊗≫ 𝟙 (q' ≫ q ≫ β) = 𝟙 (β ≫ r' ≫ r) ⊗≫ β ◁ Cr.hom ⊗≫ Cq.inv ▷ β ⊗≫ 𝟙 (q' ≫ q ≫ β)) :
    𝟙 (β) ⊗≫ Cq.inv ▷ β ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) =
      𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by
  have hA : 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ q' ◁ na.inv ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) =
      𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by
    calc 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ q' ◁ na.inv ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r)
        = 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ q' ◁ na.inv ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) := rfl
      _ = 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ (q' ◁ (na.inv ≫ na.hom)) ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by bicategory
      _ = 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ (q' ◁ 𝟙 (β' ≫ r)) ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by bicategory
  have hB : 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ q' ◁ na.inv ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) =
      𝟙 (β) ⊗≫ Cq.inv ▷ β ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by
    calc 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ q' ◁ na.inv ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r)
        = 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ q' ◁ na.inv ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) := rfl
      _ = 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ ((𝟙 (β ≫ r' ≫ r) ⊗≫ na'.inv ▷ r ⊗≫ q' ◁ na.inv ⊗≫ 𝟙 (q' ≫ q ≫ β))) ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by bicategory
      _ = 𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ ((𝟙 (β ≫ r' ≫ r) ⊗≫ β ◁ Cr.hom ⊗≫ Cq.inv ▷ β ⊗≫ 𝟙 (q' ≫ q ≫ β))) ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by rw [hLand]
      _ = 𝟙 (β) ⊗≫ (β ◁ (Cr.inv ≫ Cr.hom)) ⊗≫ Cq.inv ▷ β ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by bicategory
      _ = 𝟙 (β) ⊗≫ (β ◁ 𝟙 (𝟙 O4)) ⊗≫ Cq.inv ▷ β ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by rw [Iso.inv_hom_id]
      _ = 𝟙 (β) ⊗≫ Cq.inv ▷ β ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r) := by bicategory
  exact hB.symm.trans hA

/-- The left side of the frame junction in the common form. -/
theorem jHeadFrameSquare_left_abs {C : Type u} [Bicategory.{w, v} C] {O0 O1 O2 O3 O4 O5 O6 O7 O8 : C}
    {ha : O0 ⟶ O1} {hb : O1 ⟶ O2} {c : O2 ⟶ O3} {β : O3 ⟶ O4} {d : O4 ⟶ O5} {p : O0 ⟶ O6} {q : O6 ⟶ O3} {q' : O3 ⟶ O6} {β' : O6 ⟶ O7}
    {r : O7 ⟶ O4} {r' : O4 ⟶ O7} {e' : O7 ⟶ O8} {e : O8 ⟶ O7} {ha' : O1 ⟶ O0} {σ : O0 ⟶ O8}
    (R3 : ha ≫ hb ≫ c ≅ p ≫ q) (na : q ≫ β ≅ β' ≫ r) (Ce : e' ≫ e ≅ 𝟙 O7) (P : σ ≅ p ≫ β' ≫ e') (na' : q' ≫ β' ≅ β ≫ r')
    (ua : 𝟙 O0 ≅ ha ≫ ha') (Cq : q' ≫ q ≅ 𝟙 O3) (π2 : hb ≫ c ≫ q' ≅ ha' ≫ p) (Cr : r' ≫ r ≅ 𝟙 O4)
    (hR3 : 𝟙 (ha ≫ hb ≫ c) ⊗≫ R3.hom ⊗≫ 𝟙 (p ≫ q) = 𝟙 (ha ≫ hb ≫ c) ⊗≫ (ha ≫ hb ≫ c) ◁ Cq.inv ⊗≫ ha ◁ (π2.hom ▷ q) ⊗≫ ua.inv ▷ (p ≫ q) ⊗≫ 𝟙 (p ≫ q))
    (hLand : 𝟙 (β ≫ r' ≫ r) ⊗≫ na'.inv ▷ r ⊗≫ q' ◁ na.inv ⊗≫ 𝟙 (q' ≫ q ≫ β) = 𝟙 (β ≫ r' ≫ r) ⊗≫ β ◁ Cr.hom ⊗≫ Cq.inv ▷ β ⊗≫ 𝟙 (q' ≫ q ≫ β)) :
    𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ R3.hom ▷ (β ≫ d) ⊗≫ p ◁ (na.hom ▷ d) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) =
      𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ r') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ e ≫ r ≫ d)) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by
  have hM := jHeadFrame_mid_abs na na' Cq Cr hLand
  calc 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ R3.hom ▷ (β ≫ d) ⊗≫ p ◁ (na.hom ▷ d) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d)
      = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ R3.hom ▷ (β ≫ d) ⊗≫ p ◁ (na.hom ▷ d) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := rfl
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ ((𝟙 (ha ≫ hb ≫ c) ⊗≫ R3.hom ⊗≫ 𝟙 (p ≫ q)) ▷ (β ≫ d)) ⊗≫ p ◁ (na.hom ▷ d) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ ((𝟙 (ha ≫ hb ≫ c) ⊗≫ (ha ≫ hb ≫ c) ◁ Cq.inv ⊗≫ ha ◁ (π2.hom ▷ q) ⊗≫ ua.inv ▷ (p ≫ q) ⊗≫ 𝟙 (p ≫ q)) ▷ (β ≫ d)) ⊗≫ p ◁ (na.hom ▷ d) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [hR3]
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c) ◁ (Cq.inv ▷ (β ≫ d)) ⊗≫ ha ◁ (π2.hom ▷ (q ≫ β ≫ d)) ⊗≫ ((((ua.inv ▷ p) ▷ (q ≫ β) ≫ ((𝟙 O0) ≫ p) ◁ (na.hom)) ▷ d)) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c) ◁ (Cq.inv ▷ (β ≫ d)) ⊗≫ ha ◁ (π2.hom ▷ (q ≫ β ≫ d)) ⊗≫ (((((ha ≫ ha') ≫ p) ◁ (na.hom) ≫ (ua.inv ▷ p) ▷ (β' ≫ r)) ▷ d)) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c) ◁ (Cq.inv ▷ (β ≫ d)) ⊗≫ (ha ◁ (((π2.hom) ▷ (q ≫ β) ≫ (ha' ≫ p) ◁ (na.hom)) ▷ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ r ≫ d) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c) ◁ (Cq.inv ▷ (β ≫ d)) ⊗≫ (ha ◁ (((hb ≫ c ≫ q') ◁ (na.hom) ≫ (π2.hom) ▷ (β' ≫ r)) ▷ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ r ≫ d) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ ((ha ≫ hb ≫ c) ◁ ((𝟙 (β) ⊗≫ Cq.inv ▷ β ⊗≫ q' ◁ na.hom ⊗≫ 𝟙 (q' ≫ β' ≫ r)) ▷ d)) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ r ≫ d) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ ((ha ≫ hb ≫ c) ◁ ((𝟙 (β) ⊗≫ β ◁ Cr.inv ⊗≫ na'.inv ▷ r ⊗≫ 𝟙 (q' ≫ β' ≫ r)) ▷ d)) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ r ≫ d) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [hM]
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (r ≫ d)) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ r ≫ d)) ⊗≫ ((((ua.inv ▷ (p ≫ β')) ▷ (𝟙 O7) ≫ ((𝟙 O0) ≫ (p ≫ β')) ◁ (Ce.inv)) ▷ (r ≫ d))) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (r ≫ d)) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ r ≫ d)) ⊗≫ (((((ha ≫ ha') ≫ (p ≫ β')) ◁ (Ce.inv) ≫ (ua.inv ▷ (p ≫ β')) ▷ (e' ≫ e)) ▷ (r ≫ d))) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (r ≫ d)) ⊗≫ (ha ◁ (((π2.hom ▷ β') ▷ (𝟙 O7) ≫ ((ha' ≫ p) ≫ β') ◁ (Ce.inv)) ▷ (r ≫ d))) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (r ≫ d)) ⊗≫ (ha ◁ ((((hb ≫ c ≫ q') ≫ β') ◁ (Ce.inv) ≫ (π2.hom ▷ β') ▷ (e' ≫ e)) ▷ (r ≫ d))) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ ((ha ≫ hb ≫ c) ◁ (((na'.inv) ▷ (𝟙 O7) ≫ (q' ≫ β') ◁ (Ce.inv)) ▷ (r ≫ d))) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ ((ha ≫ hb ≫ c) ◁ (((β ≫ r') ◁ (Ce.inv) ≫ (na'.inv) ▷ (e' ≫ e)) ▷ (r ≫ d))) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
    _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ r') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ e ≫ r ≫ d)) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory

/-- The right side of the frame junction in the common form. -/
theorem jHeadFrameSquare_right_abs {C : Type u} [Bicategory.{w, v} C] {O0 O1 O2 O3 O4 O5 O6 O7 O8 O9 : C}
    {ha : O0 ⟶ O1} {hb : O1 ⟶ O2} {c : O2 ⟶ O3} {β : O3 ⟶ O4} {d : O4 ⟶ O5} {p : O0 ⟶ O6} {q' : O3 ⟶ O6} {β' : O6 ⟶ O7} {r : O7 ⟶ O4}
    {r' : O4 ⟶ O7} {e' : O7 ⟶ O8} {e : O8 ⟶ O7} {f' : O5 ⟶ O9} {f : O9 ⟶ O5} {t' : O8 ⟶ O9} {m : O6 ⟶ O0} {hb' : O2 ⟶ O1} {ha' : O1 ⟶ O0}
    {σ : O0 ⟶ O8}
    (Ce : e' ≫ e ≅ 𝟙 O7) (P : σ ≅ p ≫ β' ≫ e') (Cf : f' ≫ f ≅ 𝟙 O5) (π : r' ≫ e' ≫ t' ≅ d ≫ f') (na' : q' ≫ β' ≅ β ≫ r') (um : 𝟙 O6 ≅ m ≫ p)
    (pc : c ≫ q' ≫ m ≅ hb' ≫ ha') (Lb : hb ≫ hb' ≅ 𝟙 O1) (ua : 𝟙 O0 ≅ ha ≫ ha') (R0 : t' ≫ f ≅ e ≫ r ≫ d) (π2 : hb ≫ c ≫ q' ≅ ha' ≫ p)
    (Cr : r' ≫ r ≅ 𝟙 O4) (ue : 𝟙 O8 ≅ e ≫ e') (Ur : 𝟙 O7 ≅ r ≫ r')
    (hR0 : 𝟙 (t' ≫ f) ⊗≫ R0.hom ⊗≫ 𝟙 (e ≫ r ≫ d) = 𝟙 (t' ≫ f) ⊗≫ ue.hom ▷ (t' ≫ f) ⊗≫ e ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (e ≫ r ≫ d))
    (hπ2 : 𝟙 (hb ≫ c ≫ q') ⊗≫ π2.hom ⊗≫ 𝟙 (ha' ≫ p) = 𝟙 (hb ≫ c ≫ q') ⊗≫ (hb ≫ c ≫ q') ◁ um.hom ⊗≫ hb ◁ (pc.hom ▷ p) ⊗≫ Lb.hom ▷ (ha' ≫ p) ⊗≫ 𝟙 (ha' ≫ p))
    (triE : 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ Ce.hom ▷ e' ⊗≫ 𝟙 (e') = 𝟙 (e'))
    (triR : 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ Cr.hom ▷ r' ⊗≫ 𝟙 (r') = 𝟙 (r')) :
    𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q' ≫ m) ◁ (P.inv ▷ (t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (σ ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ σ ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ σ ◁ R0.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) =
      𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ r') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ e ≫ r ≫ d)) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by
  have hT := jHeadFrame_tail_abs Ce Cf π Cr ue Ur triE triR
  have h1 : 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q' ≫ m) ◁ (P.inv ▷ (t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (σ ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ σ ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ σ ◁ R0.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) =
      𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by
    calc 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q' ≫ m) ◁ (P.inv ▷ (t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (σ ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ σ ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ σ ◁ R0.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d)
        = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q' ≫ m) ◁ (P.inv ▷ (t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (σ ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ σ ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ σ ◁ R0.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := rfl
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q' ≫ m) ◁ (P.inv ▷ (t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (σ ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ σ ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ (σ ◁ (𝟙 (t' ≫ f) ⊗≫ R0.hom ⊗≫ 𝟙 (e ≫ r ≫ d))) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q' ≫ m) ◁ (P.inv ▷ (t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (σ ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ σ ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ (σ ◁ (𝟙 (t' ≫ f) ⊗≫ ue.hom ▷ (t' ≫ f) ⊗≫ e ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (e ≫ r ≫ d))) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [hR0]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ ((ha ≫ hb) ◁ (((c ≫ q' ≫ m) ◁ (P.inv) ≫ (pc.hom) ▷ (σ)) ▷ (t' ≫ f))) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ σ ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ σ ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (σ ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (σ ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ ((ha ≫ hb) ◁ (((pc.hom) ▷ (p ≫ β' ≫ e') ≫ (hb' ≫ ha') ◁ (P.inv)) ▷ (t' ≫ f))) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ σ ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ σ ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (σ ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (σ ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [whisker_exchange]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ◁ ((((hb ≫ hb') ≫ ha') ◁ (P.inv) ≫ (Lb.hom ▷ ha') ▷ (σ)) ▷ (t' ≫ f))) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ σ ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (σ ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (σ ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ◁ (((Lb.hom ▷ ha') ▷ (p ≫ β' ≫ e') ≫ ((𝟙 O1) ≫ ha') ◁ (P.inv)) ▷ (t' ≫ f))) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ σ ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (σ ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (σ ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [whisker_exchange]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ((((ha ≫ ha') ◁ (P.inv) ≫ (ua.inv) ▷ (σ)) ▷ (t' ≫ f))) ⊗≫ σ ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (σ ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (σ ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ((((ua.inv) ▷ (p ≫ β' ≫ e') ≫ (𝟙 O0) ◁ (P.inv)) ▷ (t' ≫ f))) ⊗≫ σ ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (σ ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (σ ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [whisker_exchange]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ ((((P.inv) ▷ (𝟙 O8) ≫ (σ) ◁ (ue.hom)) ▷ (t' ≫ f))) ⊗≫ (σ ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (σ ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ ((((p ≫ β' ≫ e') ◁ (ue.hom) ≫ (P.inv) ▷ (e ≫ e')) ▷ (t' ≫ f))) ⊗≫ (σ ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (σ ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ ((((P.inv ▷ e) ▷ (𝟙 O7) ≫ ((σ) ≫ e) ◁ (Ur.hom)) ▷ (e' ≫ t' ≫ f))) ⊗≫ (σ ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (((((p ≫ β' ≫ e') ≫ e) ◁ (Ur.hom) ≫ (P.inv ▷ e) ▷ (r ≫ r')) ▷ (e' ≫ t' ≫ f))) ⊗≫ (σ ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ ((((P.inv ▷ (e ≫ r)) ▷ (r' ≫ e' ≫ t') ≫ ((σ) ≫ (e ≫ r)) ◁ (π.hom)) ▷ f)) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (((((p ≫ β' ≫ e') ≫ (e ≫ r)) ◁ (π.hom) ≫ (P.inv ▷ (e ≫ r)) ▷ (d ≫ f')) ▷ f)) ⊗≫ (σ ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (((P.inv ▷ (e ≫ r ≫ d)) ▷ (f' ≫ f) ≫ ((σ) ≫ (e ≫ r ≫ d)) ◁ (Cf.hom))) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ ((((p ≫ β' ≫ e') ≫ (e ≫ r ≫ d)) ◁ (Cf.hom) ≫ (P.inv ▷ (e ≫ r ≫ d)) ▷ (𝟙 O5))) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
  have h2 : 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) =
      𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ r') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ e ≫ r ≫ d)) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by
    calc 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d)
        = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ t' ≫ f) ⊗≫ (p ≫ β' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := rfl
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ ((((𝟙 (ha ≫ hb ≫ c ≫ β ≫ r') ⊗≫ (ha ≫ hb ≫ c) ◁ na'.inv ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ β') ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β')) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β')) ⊗≫ ua.inv ▷ (p ≫ β') ⊗≫ 𝟙 (p ≫ β')) ▷ e') ▷ (t' ≫ f) ≫ ((p ≫ β') ≫ e') ◁ ((𝟙 (t' ≫ f) ⊗≫ ue.hom ▷ (t' ≫ f) ⊗≫ e ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (e ≫ r ≫ d))))) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ ((((ha ≫ hb ≫ c ≫ β ≫ r') ≫ e') ◁ ((𝟙 (t' ≫ f) ⊗≫ ue.hom ▷ (t' ≫ f) ⊗≫ e ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (e ≫ r ≫ d))) ≫ ((𝟙 (ha ≫ hb ≫ c ≫ β ≫ r') ⊗≫ (ha ≫ hb ≫ c) ◁ na'.inv ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ β') ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β')) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β')) ⊗≫ ua.inv ▷ (p ≫ β') ⊗≫ 𝟙 (p ≫ β')) ▷ e') ▷ (e ≫ r ≫ d))) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← whisker_exchange]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ ((ha ≫ hb ≫ c ≫ β) ◁ (𝟙 (d) ⊗≫ d ◁ Cf.inv ⊗≫ π.inv ▷ f ⊗≫ (r' ≫ e') ◁ (ue.hom ▷ (t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e) ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (r' ≫ e' ≫ e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (r' ≫ e' ≫ e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d))) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ e ≫ r ≫ d)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ ((ha ≫ hb ≫ c ≫ β) ◁ (𝟙 (d) ⊗≫ Cr.inv ▷ d ⊗≫ r' ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ 𝟙 (r' ≫ e' ≫ e ≫ r ≫ d))) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ e ≫ r ≫ d)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ p ≫ β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [hT]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ r') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ e ≫ r ≫ d)) ⊗≫ (ha ◁ ((𝟙 (hb ≫ c ≫ q') ⊗≫ (hb ≫ c ≫ q') ◁ um.hom ⊗≫ hb ◁ (pc.hom ▷ p) ⊗≫ Lb.hom ▷ (ha' ≫ p) ⊗≫ 𝟙 (ha' ≫ p)) ▷ (β' ≫ e' ≫ e ≫ r ≫ d))) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ r') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ e ≫ r ≫ d)) ⊗≫ (ha ◁ ((𝟙 (hb ≫ c ≫ q') ⊗≫ π2.hom ⊗≫ 𝟙 (ha' ≫ p)) ▷ (β' ≫ e' ≫ e ≫ r ≫ d))) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by rw [← hπ2]
      _ = 𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (Cr.inv ▷ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ r') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ e ≫ r ≫ d)) ⊗≫ ha ◁ (π2.hom ▷ (β' ≫ e' ≫ e ≫ r ≫ d)) ⊗≫ ua.inv ▷ (p ≫ β' ≫ e' ≫ e ≫ r ≫ d) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) := by bicategory
  exact h1.trans h2

/-- The frame junction: the two sides agree (see the module docstring). -/
theorem jHeadFrameSquare_abs {C : Type u} [Bicategory.{w, v} C] {O0 O1 O2 O3 O4 O5 O6 O7 O8 O9 : C}
    {ha : O0 ⟶ O1} {hb : O1 ⟶ O2} {c : O2 ⟶ O3} {β : O3 ⟶ O4} {d : O4 ⟶ O5} {p : O0 ⟶ O6} {q : O6 ⟶ O3} {q' : O3 ⟶ O6} {β' : O6 ⟶ O7}
    {r : O7 ⟶ O4} {r' : O4 ⟶ O7} {e' : O7 ⟶ O8} {e : O8 ⟶ O7} {f' : O5 ⟶ O9} {f : O9 ⟶ O5} {t' : O8 ⟶ O9} {m : O6 ⟶ O0} {hb' : O2 ⟶ O1}
    {ha' : O1 ⟶ O0} {σ : O0 ⟶ O8}
    (R3 : ha ≫ hb ≫ c ≅ p ≫ q) (na : q ≫ β ≅ β' ≫ r) (Ce : e' ≫ e ≅ 𝟙 O7) (P : σ ≅ p ≫ β' ≫ e') (Cf : f' ≫ f ≅ 𝟙 O5)
    (π : r' ≫ e' ≫ t' ≅ d ≫ f') (na' : q' ≫ β' ≅ β ≫ r') (um : 𝟙 O6 ≅ m ≫ p) (pc : c ≫ q' ≫ m ≅ hb' ≫ ha') (Lb : hb ≫ hb' ≅ 𝟙 O1)
    (ua : 𝟙 O0 ≅ ha ≫ ha') (R0 : t' ≫ f ≅ e ≫ r ≫ d) (Cq : q' ≫ q ≅ 𝟙 O3) (π2 : hb ≫ c ≫ q' ≅ ha' ≫ p) (Cr : r' ≫ r ≅ 𝟙 O4)
    (ue : 𝟙 O8 ≅ e ≫ e') (Ur : 𝟙 O7 ≅ r ≫ r')
    (hR3 : 𝟙 (ha ≫ hb ≫ c) ⊗≫ R3.hom ⊗≫ 𝟙 (p ≫ q) = 𝟙 (ha ≫ hb ≫ c) ⊗≫ (ha ≫ hb ≫ c) ◁ Cq.inv ⊗≫ ha ◁ (π2.hom ▷ q) ⊗≫ ua.inv ▷ (p ≫ q) ⊗≫ 𝟙 (p ≫ q))
    (hπ2 : 𝟙 (hb ≫ c ≫ q') ⊗≫ π2.hom ⊗≫ 𝟙 (ha' ≫ p) = 𝟙 (hb ≫ c ≫ q') ⊗≫ (hb ≫ c ≫ q') ◁ um.hom ⊗≫ hb ◁ (pc.hom ▷ p) ⊗≫ Lb.hom ▷ (ha' ≫ p) ⊗≫ 𝟙 (ha' ≫ p))
    (hR0 : 𝟙 (t' ≫ f) ⊗≫ R0.hom ⊗≫ 𝟙 (e ≫ r ≫ d) = 𝟙 (t' ≫ f) ⊗≫ ue.hom ▷ (t' ≫ f) ⊗≫ e ◁ (Ur.hom ▷ (e' ≫ t' ≫ f)) ⊗≫ (e ≫ r) ◁ (π.hom ▷ f) ⊗≫ (e ≫ r ≫ d) ◁ Cf.hom ⊗≫ 𝟙 (e ≫ r ≫ d))
    (triE : 𝟙 (e') ⊗≫ e' ◁ ue.hom ⊗≫ Ce.hom ▷ e' ⊗≫ 𝟙 (e') = 𝟙 (e'))
    (triR : 𝟙 (r') ⊗≫ r' ◁ Ur.hom ⊗≫ Cr.hom ▷ r' ⊗≫ 𝟙 (r') = 𝟙 (r'))
    (hLand : 𝟙 (β ≫ r' ≫ r) ⊗≫ na'.inv ▷ r ⊗≫ q' ◁ na.inv ⊗≫ 𝟙 (q' ≫ q ≫ β) = 𝟙 (β ≫ r' ≫ r) ⊗≫ β ◁ Cr.hom ⊗≫ Cq.inv ▷ β ⊗≫ 𝟙 (q' ≫ q ≫ β)) :
    𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ R3.hom ▷ (β ≫ d) ⊗≫ p ◁ (na.hom ▷ d) ⊗≫ (p ≫ β') ◁ (Ce.inv ▷ (r ≫ d)) ⊗≫ P.inv ▷ (e ≫ r ≫ d) ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) =
      𝟙 (ha ≫ hb ≫ c ≫ β ≫ d) ⊗≫ (ha ≫ hb ≫ c ≫ β ≫ d) ◁ Cf.inv ⊗≫ (ha ≫ hb ≫ c ≫ β) ◁ (π.inv ▷ f) ⊗≫ (ha ≫ hb ≫ c) ◁ (na'.inv ▷ (e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q') ◁ (um.hom ▷ (β' ≫ e' ≫ t' ≫ f)) ⊗≫ (ha ≫ hb ≫ c ≫ q' ≫ m) ◁ (P.inv ▷ (t' ≫ f)) ⊗≫ (ha ≫ hb) ◁ (pc.hom ▷ (σ ≫ t' ≫ f)) ⊗≫ ha ◁ (Lb.hom ▷ (ha' ≫ σ ≫ t' ≫ f)) ⊗≫ ua.inv ▷ (σ ≫ t' ≫ f) ⊗≫ σ ◁ R0.hom ⊗≫ 𝟙 (σ ≫ e ≫ r ≫ d) :=
  (jHeadFrameSquare_left_abs R3 na Ce P na' ua Cq π2 Cr hR3 hLand).trans
    (jHeadFrameSquare_right_abs Ce P Cf π na' um pc Lb ua R0 π2 Cr ue Ur hR0 hπ2 triE triR).symm

end Cattrace.JHeadFrameSquareAbstract
