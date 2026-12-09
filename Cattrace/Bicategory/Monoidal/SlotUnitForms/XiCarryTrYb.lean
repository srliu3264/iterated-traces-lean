import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-!
# XiCarry: `Word.transport` along a word containing a Yang–Baxter pair against the exchange `YB'` (frozen statement, G3 → taker)

The Word-level packaging of the transport-reduction layer: an event's 1-cell `f : H ⟶ H'` on the hole of a one-hole word is carried
along the word by `Word.transport f w` (ThreeFoldBraidCompat.Words; G4's source/sink/box carries are its instances once the brick is
identified with a transport — `g1eRASrcWAcross1 = srcAcrossWL₀'' …`, `g1eRASinkZAcross1 = sinkAcrossZ₀' …`, the box carries
`tlComp₂₂`/`tlWhisk` on `braidNat`). The letters `X Y Z : Obj (Option B)` are arbitrary (the hole may sit in any of them), the context
`pre`/`post` is free, both sides are filled at `H'` (after) and `H` (before). `Word.transport f` of a composite word is the `compNat` of
the transports (rfl), of `Word.braid s t` is `braidNat (s.hom f) (t.hom f)` (rfl), of `Word.whiskerL p g` is `whiskerNatLeft (p.hom f) _`
and of `Word.whiskerR g q` is `whiskerNatRight _ (q.hom f)` (rfl, as `transport_crossJW_eq` in BoxAcrossCross), so the square reduces by
`IsModif.compNat_left/right` (the `ctxIso` whiskers `pre.eval ◁ (_ ▷ post.eval)`) to the landed modification law at the letter's
1-cells `X.hom f`, `Y.hom f`, `Z.hom f`. Profile: rebr (bookkeeping around one landed law).
Here the letters are `(b_{X,Y} ▷ Z) ⊙ b_{Y⊗X,Z}` and the Ξ cell the exchange `YB'(X,Y,Z) = ybW' X Y Z = braidNat (braid X Y) (𝟙 Z)`
to `b_{X⊗Y,Z} ⊙ (Z ◁ b_{X,Y})` (XiNormalForm). The transports are `compNat (whiskerNatRight (braidNat (X.hom f) (Y.hom f)) (Z.hom f))
(braidNat (Y.hom f ⊗ₘ X.hom f) (Z.hom f))` and `compNat (braidNat (X.hom f ⊗ₘ Y.hom f) (Z.hom f)) (whiskerNatLeft (Z.hom f) (braidNat
(X.hom f) (Y.hom f)))` (rfl); the law is the pseudonaturality of `b` at the composite pair, `braidNat_comp` (SlotRemovalSteps l.1436)
in both orders — `((X.hom f ⊗ₘ Y.hom f) ≫ braid _ _, Z.hom f ≫ 𝟙 _)` and `(braid _ _ ≫ (Y.hom f ⊗ₘ X.hom f), 𝟙 _ ≫ Z.hom f)` — with
`braidNat_natural` at the 2-cell `(braidNat (X.hom f) (Y.hom f)).hom` and `whiskerNatRight_id`/`whiskerNatLeft_id` (XiYangBaxter, Hex)
for the idle factors. Serves the carries past Compare1B1's three Yang–Baxter moves and Compare2A1's one, and γ₁'s A1, D4 (the `ybW` form
`braidNat (𝟙 X) (braid Y Z)` is the mirror, `braidNat_comp` the other way round).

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

section XiCarryTrYb

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The core of `xaTr_yb` at the letters' 1-cells `u : X ⟶ X'`, `v : Y ⟶ Y'`, `w : Z ⟶ Z'`: the transport along `(b_{X,Y} ▷ Z) ⊙ b_{Y⊗X,Z}`
(`whiskerNatRight (braidNat u v) w` then `braidNat (v ⊗ u) w`) and the transport along `b_{X⊗Y,Z} ⊙ (Z ◁ b_{X,Y})` (`braidNat (u ⊗ v) w`
then `whiskerNatLeft w (braidNat u v)`) are a modification by the exchange cells `braidNat (braid X' Y') (𝟙 Z')`, `braidNat (braid X Y)
(𝟙 Z)`: `braidNat_natural` at the 2-cell `(braidNat u v).hom` and `ρ_ w ≫ λ_ w⁻¹`, both sides expanded by `braidNat_comp`, the
tensorators cancelled (`xaTr_yb_paste`), and the pastings `squarePaste`/`compNat` identified by coherence. -/
theorem xaTr_yb_paste {X X' Y Y' Z Z' : B} (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') :
    (whiskerNatRight (braidNat u v) w).hom ▷ braid (Y' ⊗ X') Z' ≫
        (squarePaste (braidNat (braid X Y) (𝟙 Z)) (braidNat (v ⊗ₘ u) w)).hom =
      (squarePaste (braidNat (u ⊗ₘ v) w) (braidNat (braid X' Y') (𝟙 Z'))).hom ≫
        braid (X ⊗ Y) Z ◁ (whiskerNatLeft w (braidNat u v)).hom := by
  have hN := braidNat_natural (braidNat u v).hom ((ρ_ w).hom ≫ (λ_ w).inv)
  rw [braidNat_comp (u ⊗ₘ v) (braid X' Y') w (𝟙 Z'), braidNat_comp (braid X Y) (v ⊗ₘ u) (𝟙 Z) w] at hN
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc] at hN
  have h := congrArg (fun z => z ≫ braid (X ⊗ Y) Z ◁ ((tensorFun B).mapComp (𝟙 Z ×ₘ braid X Y) (w ×ₘ (v ⊗ₘ u))).hom) hN
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id] at h
  simp only [whiskerNatRight, whiskerNatLeft, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [h]
  simp only [inv_hom_whiskerRight_assoc]

/-- The core of `xaTr_yb` as an `IsModif` of the two `compNat` transports (coherence from `xaTr_yb_paste`). -/
theorem xaTr_yb_core {X X' Y Y' Z Z' : B} (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') :
    IsModif (compNat (whiskerNatRight (braidNat u v) w) (braidNat (v ⊗ₘ u) w))
      (compNat (braidNat (u ⊗ₘ v) w) (whiskerNatLeft w (braidNat u v)))
      (braidNat (braid X' Y') (𝟙 Z')).hom (braidNat (braid X Y) (𝟙 Z)).hom := by
  have h := xaTr_yb_paste u v w
  simp only [squarePaste_hom, Category.assoc] at h
  unfold IsModif
  simp only [compNat_hom, Category.assoc]
  calc _ = 𝟙 _ ⊗≫
          ((α_ ((u ⊗ₘ v) ⊗ₘ w) (braid X' Y' ⊗ₘ 𝟙 Z') (braid (Y' ⊗ X') Z')).hom ≫
            ((u ⊗ₘ v) ⊗ₘ w) ◁ (braidNat (braid X' Y') (𝟙 Z')).hom ≫
            (α_ ((u ⊗ₘ v) ⊗ₘ w) (braid (X' ⊗ Y') Z') (𝟙 Z' ⊗ₘ braid X' Y')).inv ≫
            (braidNat (u ⊗ₘ v) w).hom ▷ (𝟙 Z' ⊗ₘ braid X' Y') ≫
            (α_ (braid (X ⊗ Y) Z) (w ⊗ₘ (u ⊗ₘ v)) (𝟙 Z' ⊗ₘ braid X' Y')).hom ≫
            braid (X ⊗ Y) Z ◁ (whiskerNatLeft w (braidNat u v)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((whiskerNatRight (braidNat u v) w).hom ▷ braid (Y' ⊗ X') Z' ≫
            (α_ (braid X Y ⊗ₘ 𝟙 Z) ((v ⊗ₘ u) ⊗ₘ w) (braid (Y' ⊗ X') Z')).hom ≫
            (braid X Y ⊗ₘ 𝟙 Z) ◁ (braidNat (v ⊗ₘ u) w).hom ≫
            (α_ (braid X Y ⊗ₘ 𝟙 Z) (braid (Y ⊗ X) Z) (w ⊗ₘ (v ⊗ₘ u))).inv ≫
            (braidNat (braid X Y) (𝟙 Z)).hom ▷ (w ⊗ₘ (v ⊗ₘ u)) ≫
            (α_ (braid (X ⊗ Y) Z) (𝟙 Z ⊗ₘ braid X Y) (w ⊗ₘ (v ⊗ₘ u))).hom) ⊗≫ 𝟙 _ := by
        rw [h]
    _ = _ := by bicategory

/-- **`Word.transport` commutes with the Yang–Baxter exchange `YB'`** (statement frozen by G3; route in the module docstring). -/
theorem xaTr_yb {H H' : B} (f : H ⟶ H') {a b : Obj (Option B)} (X Y Z : Obj (Option B))
    (pre : Word a ((X.tensor Y).tensor Z)) (post : Word (Z.tensor (Y.tensor X)) b) :
    IsModif (Word.transport f (pre.comp (((Word.whiskerR (Word.braid X Y) Z).comp (Word.braid (Y.tensor X) Z)).comp post)))
      (Word.transport f (pre.comp (((Word.braid (X.tensor Y) Z).comp (Word.whiskerL Z (Word.braid X Y))).comp post)))
      (ctxIso (pre.fill H') (ybW' (X.fill H') (Y.fill H') (Z.fill H')) (post.fill H')).hom
      (ctxIso (pre.fill H) (ybW' (X.fill H) (Y.fill H) (Z.fill H)) (post.fill H)).hom :=
  IsModif.compNat_right (Word.transport f pre)
    (IsModif.compNat_left (xaTr_yb_core (X.hom f) (Y.hom f) (Z.hom f)) (Word.transport f post))

end XiCarryTrYb

end Cattrace
