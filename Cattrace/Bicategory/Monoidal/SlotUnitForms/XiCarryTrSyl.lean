import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding

/-!
# XiCarry: `Word.transport` along a word containing a double crossing against its syllepsis cancellation (frozen statement, G3 → taker)

The Word-level packaging of the transport-reduction layer: an event's 1-cell `f : H ⟶ H'` on the hole of a one-hole word is carried
along the word by `Word.transport f w` (ThreeFoldBraidCompat.Words; G4's source/sink/box carries are its instances once the brick is
identified with a transport — `g1eRASrcWAcross1 = srcAcrossWL₀'' …`, `g1eRASinkZAcross1 = sinkAcrossZ₀' …`, the box carries
`tlComp₂₂`/`tlWhisk` on `braidNat`). The letters `X Y Z : Obj (Option B)` are arbitrary (the hole may sit in any of them), the context
`pre`/`post` is free, both sides are filled at `H'` (after) and `H` (before). `Word.transport f` of a composite word is the `compNat` of
the transports (rfl), of `Word.braid s t` is `braidNat (s.hom f) (t.hom f)` (rfl), of `Word.whiskerL p g` is `whiskerNatLeft (p.hom f) _`
and of `Word.whiskerR g q` is `whiskerNatRight _ (q.hom f)` (rfl, as `transport_crossJW_eq` in BoxAcrossCross), so the square reduces by
`IsModif.compNat_left/right` (the `ctxIso` whiskers `pre.eval ◁ (_ ▷ post.eval)`) to the landed modification law at the letter's
1-cells `X.hom f`, `Y.hom f`, `Z.hom f`. Profile: rebr (bookkeeping around one landed law).
Here the letters are `b_{X,Y} ⊙ b_{Y,X}` and the Ξ cell the syllepsis `ν_{X,Y} = nuW X Y` to `Word.id (X.tensor Y)`; the law is
`syllepsis_isModif (X.hom f) (Y.hom f)` (ThreeBlockBraiding: `IsModif (syllepsisSrcNat f g) (idNat (f ⊗ₘ g)) (syllepsis X' Y').hom
(syllepsis X Y).hom`, with `syllepsisSrcNat f g = compNat (braidNat f g) (braidNat g f)` = the transport of the double crossing and
`idNat (f ⊗ₘ g) = ρ_ ≪≫ (λ_).symm` = the transport of `Word.id`, both rfl). Serves the carries past the slot's round trips
(Compare1A1 `NU×2` of `(3 4)` with 8, Compare2A1 `NU×4` with 8, 9, 10) and γ₁'s B2, C4, D7.

Route (a3502's common route, the XiCarry layer): (1) normal-form the brick into a `compNat` chain of pseudonaturality 2-cells
(here the statement is already in that form; at the instance the brick is identified by its `_eq_core`/`_eq_conj`/rfl lemma and
`tlComp₂₂_eq_whiskerNatLeft` for the depth); (2) the one non-structural fact = the landed modification law of the cell at the brick's
1-cells; (3) transport the `IsModif` along the conjugations (`IsModif.of_conj`, `IsModif.conj_eq`, `IsModif.compNat_left/right`,
`IsModif.tlComp₂₂`, `IsModif.tlComp₁₂`, `IsModif.whiskerLeft/whiskerRight`), identify idle factors; (4) `ext; simp only [compNat_hom,
Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]; bicategory`. Watch: no `_` placeholders in the statements
(typeclass search stalls), cells parenthesised in `whisker_exchange`, parts ≤ 40 s.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section XiCarryTrSyl

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **`Word.transport` commutes with the syllepsis cancellation of a double crossing** (statement frozen by G3; route in the module
docstring). -/
theorem xaTr_syl {H H' : B} (f : H ⟶ H') {a b : Obj (Option B)} (X Y : Obj (Option B))
    (pre : Word a (X.tensor Y)) (post : Word (X.tensor Y) b) :
    IsModif (Word.transport f (pre.comp (((Word.braid X Y).comp (Word.braid Y X)).comp post)))
      (Word.transport f (pre.comp ((Word.id (X.tensor Y)).comp post)))
      (ctxIso (pre.fill H') (nuW (X.fill H') (Y.fill H')) (post.fill H')).hom
      (ctxIso (pre.fill H) (nuW (X.fill H) (Y.fill H)) (post.fill H)).hom := by
  exact IsModif.compNat_right (Word.transport f pre)
    (IsModif.compNat_left (syllepsis_isModif (X.hom f) (Y.hom f)) (Word.transport f post))

end XiCarryTrSyl

end Cattrace
