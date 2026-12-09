import Cattrace.Bicategory.Monoidal.SlotUnitForms.Inserts
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words

/-! # Support (G4 worker `af`): the generic lemmas of the C/D hand-stage rungs

The proved generic support of the reading lemmas of phases C and D (`…HandRead.C.Rungs1`, `…HandRead.C`, `…HandRead.D`): the
box-transport cores (`hsAf_core2/3/4`), the prefix-frame rungs (`hsAf_rungPre`, `hsAf_rungInner`, `hsAf_rung5`), the box-block,
sink-split, triangle-close and sink-hand cores, and the structural isos `pentagonInvPair`, `connPent` as explicit formal cells
(`hsAfPentCell`, `hsAfConnPentG`). Every name is prefixed `hsAf`; `lean/Cattrace` and the G1/G3/G4 sandboxes were grepped before
each statement (`braidNat_two_events'` of `SlotUnitForms.Inserts` is the base of the box-transport cores). The two transport
statements of rows C9-C11 and C14-C18 are in `…HandRead.Support.Transports`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

/-! ### Generic (G4 worker `af`): `braidNat (𝟙 V) (p ≫ g)` inverted and split, the transport of one box past a 2-cell on the rest,
and the cores of the box-transport rungs (two, three, four boxes). -/

section HsAfGeneric

variable (V X : B)

/-- `braidNat (𝟙 V) (p ≫ g)` inverted (`braidNat_two_events'`): the tensorator after `b`, the transport of `p`, the transport of `g`,
the tensorator before `b`. -/
theorem hsAf_braidNat_comp_inv (p g : X ⟶ X) :
    (braidNat (𝟙 V) (p ≫ g)).inv =
      braid V X ◁ (tensorRightComp p g V).inv ≫ (α_ (braid V X) (p ⊗ₘ 𝟙 V) (g ⊗ₘ 𝟙 V)).inv ≫
        (braidNat (𝟙 V) p).inv ▷ (g ⊗ₘ 𝟙 V) ≫ (α_ (𝟙 V ⊗ₘ p) (braid V X) (g ⊗ₘ 𝟙 V)).hom ≫
        (𝟙 V ⊗ₘ p) ◁ (braidNat (𝟙 V) g).inv ≫ (α_ (𝟙 V ⊗ₘ p) (𝟙 V ⊗ₘ g) (braid V X)).inv ≫
        (tensorLeftComp V p g).hom ▷ braid V X := by
  rw [braidNat_two_events']
  simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]

/-- The transport `α⁻¹ ≫ η ▷ R ≫ α` of a 2-cell `η` between composites, past a 2-cell `θ` on the rest `R` (the interchange law
one associator deep). -/
@[reassoc]
theorem hsAf_tr_exchange {a b b' c e : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'} {g₂ : b' ⟶ c} (η : f₁ ≫ f₂ ⟶ g₁ ≫ g₂)
    {R R' : c ⟶ e} (θ : R ⟶ R') :
    ((α_ f₁ f₂ R).inv ≫ η ▷ R ≫ (α_ g₁ g₂ R).hom) ≫ g₁ ◁ (g₂ ◁ θ) =
      f₁ ◁ (f₂ ◁ θ) ≫ ((α_ f₁ f₂ R').inv ≫ η ▷ R' ≫ (α_ g₁ g₂ R').hom) := by
  calc _ = (α_ f₁ f₂ R).inv ≫ (η ▷ R ≫ (g₁ ≫ g₂) ◁ θ) ≫ (α_ g₁ g₂ R').hom := by bicategory
    _ = (α_ f₁ f₂ R).inv ≫ ((f₁ ≫ f₂) ◁ θ ≫ η ▷ R') ≫ (α_ g₁ g₂ R').hom := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The hand side of the two-box core: `braidNat (𝟙 V) (r ≫ s)` inverted, then the split of the merged box. -/
abbrev hsAfCore2L (r s : X ⟶ X) :
    braid V X ≫ ((r ≫ s) ⊗ₘ 𝟙 V) ⟶ ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s)) ≫ braid V X :=
  (braidNat (𝟙 V) (r ≫ s)).inv ≫ (tensorLeftComp V r s).inv ▷ braid V X

/-- The engine side of the two-box core: the split of the merged box, then the transports of `r` and of `s`. -/
abbrev hsAfCore2R (r s : X ⟶ X) :
    braid V X ≫ ((r ≫ s) ⊗ₘ 𝟙 V) ⟶ ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s)) ≫ braid V X :=
  braid V X ◁ (tensorRightComp r s V).inv ≫
    ((α_ (braid V X) (r ⊗ₘ 𝟙 V) (s ⊗ₘ 𝟙 V)).inv ≫ (braidNat (𝟙 V) r).inv ▷ (s ⊗ₘ 𝟙 V) ≫
      (α_ (𝟙 V ⊗ₘ r) (braid V X) (s ⊗ₘ 𝟙 V)).hom) ≫
    (𝟙 V ⊗ₘ r) ◁ (braidNat (𝟙 V) s).inv ≫ (α_ (𝟙 V ⊗ₘ r) (𝟙 V ⊗ₘ s) (braid V X)).inv

theorem hsAf_core2 (r s : X ⟶ X) : hsAfCore2L V X r s = hsAfCore2R V X r s := by
  simp only [hsAfCore2L, hsAfCore2R, hsAf_braidNat_comp_inv, Category.assoc, hom_inv_whiskerRight]
  simp only [Category.comp_id]

/-- The hand side of the three-box core. -/
abbrev hsAfCore3L (q r s : X ⟶ X) :
    braid V X ≫ ((q ≫ (r ≫ s)) ⊗ₘ 𝟙 V) ⟶ ((𝟙 V ⊗ₘ q) ≫ ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s))) ≫ braid V X :=
  (braidNat (𝟙 V) (q ≫ (r ≫ s))).inv ≫
    ((tensorLeftComp V q (r ≫ s)).inv ≫ (𝟙 V ⊗ₘ q) ◁ (tensorLeftComp V r s).inv) ▷ braid V X

/-- The engine side of the three-box core. -/
abbrev hsAfCore3R (q r s : X ⟶ X) :
    braid V X ≫ ((q ≫ (r ≫ s)) ⊗ₘ 𝟙 V) ⟶ ((𝟙 V ⊗ₘ q) ≫ ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s))) ≫ braid V X :=
  braid V X ◁ ((tensorRightComp q (r ≫ s) V).inv ≫ (q ⊗ₘ 𝟙 V) ◁ (tensorRightComp r s V).inv) ≫
    ((α_ (braid V X) (q ⊗ₘ 𝟙 V) ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V))).inv ≫
      (braidNat (𝟙 V) q).inv ▷ ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V)) ≫
      (α_ (𝟙 V ⊗ₘ q) (braid V X) ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V))).hom) ≫
    (𝟙 V ⊗ₘ q) ◁
      (((α_ (braid V X) (r ⊗ₘ 𝟙 V) (s ⊗ₘ 𝟙 V)).inv ≫ (braidNat (𝟙 V) r).inv ▷ (s ⊗ₘ 𝟙 V) ≫
          (α_ (𝟙 V ⊗ₘ r) (braid V X) (s ⊗ₘ 𝟙 V)).hom) ≫
        (𝟙 V ⊗ₘ r) ◁ (braidNat (𝟙 V) s).inv ≫ (α_ (𝟙 V ⊗ₘ r) (𝟙 V ⊗ₘ s) (braid V X)).inv) ≫
    (α_ (𝟙 V ⊗ₘ q) ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s)) (braid V X)).inv

theorem hsAf_core3 (q r s : X ⟶ X) : hsAfCore3L V X q r s = hsAfCore3R V X q r s := by
  calc hsAfCore3L V X q r s
      = braid V X ◁ (tensorRightComp q (r ≫ s) V).inv ≫
          ((α_ (braid V X) (q ⊗ₘ 𝟙 V) ((r ≫ s) ⊗ₘ 𝟙 V)).inv ≫ (braidNat (𝟙 V) q).inv ▷ ((r ≫ s) ⊗ₘ 𝟙 V) ≫
            (α_ (𝟙 V ⊗ₘ q) (braid V X) ((r ≫ s) ⊗ₘ 𝟙 V)).hom) ≫
          (𝟙 V ⊗ₘ q) ◁ hsAfCore2L V X r s ≫
          (α_ (𝟙 V ⊗ₘ q) ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s)) (braid V X)).inv := by
        simp only [hsAfCore3L, hsAfCore2L]
        rw [hsAf_braidNat_comp_inv V X q (r ≫ s)]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc]
        bicategory
    _ = braid V X ◁ (tensorRightComp q (r ≫ s) V).inv ≫
          ((α_ (braid V X) (q ⊗ₘ 𝟙 V) ((r ≫ s) ⊗ₘ 𝟙 V)).inv ≫ (braidNat (𝟙 V) q).inv ▷ ((r ≫ s) ⊗ₘ 𝟙 V) ≫
            (α_ (𝟙 V ⊗ₘ q) (braid V X) ((r ≫ s) ⊗ₘ 𝟙 V)).hom) ≫
          (𝟙 V ⊗ₘ q) ◁ (braid V X ◁ (tensorRightComp r s V).inv) ≫
          (𝟙 V ⊗ₘ q) ◁
            (((α_ (braid V X) (r ⊗ₘ 𝟙 V) (s ⊗ₘ 𝟙 V)).inv ≫ (braidNat (𝟙 V) r).inv ▷ (s ⊗ₘ 𝟙 V) ≫
                (α_ (𝟙 V ⊗ₘ r) (braid V X) (s ⊗ₘ 𝟙 V)).hom) ≫
              (𝟙 V ⊗ₘ r) ◁ (braidNat (𝟙 V) s).inv ≫ (α_ (𝟙 V ⊗ₘ r) (𝟙 V ⊗ₘ s) (braid V X)).inv) ≫
          (α_ (𝟙 V ⊗ₘ q) ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s)) (braid V X)).inv := by
        rw [hsAf_core2]
        simp only [hsAfCore2R, whiskerLeft_comp, Category.assoc]
    _ = _ := by
        simp only [Category.assoc]
        rw [hsAf_tr_exchange_assoc]
        simp only [hsAfCore3R, whiskerLeft_comp, Category.assoc]

/-- The hand side of the four-box core (row D3: `(braidNat (𝟙 A*) (P ≫ (N ≫ (T ≫ M)))).symm`, then the splits of `hsDDict3`). -/
abbrev hsAfCore4L (p q r s : X ⟶ X) :
    braid V X ≫ ((p ≫ (q ≫ (r ≫ s))) ⊗ₘ 𝟙 V) ⟶
      ((𝟙 V ⊗ₘ p) ≫ ((𝟙 V ⊗ₘ q) ≫ ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s)))) ≫ braid V X :=
  (braidNat (𝟙 V) (p ≫ (q ≫ (r ≫ s)))).inv ≫
    ((tensorLeftComp V p (q ≫ (r ≫ s))).inv ≫
      (𝟙 V ⊗ₘ p) ◁ ((tensorLeftComp V q (r ≫ s)).inv ≫ (𝟙 V ⊗ₘ q) ◁ (tensorLeftComp V r s).inv)) ▷ braid V X

/-- The engine side of the four-box core: the splits of `hsDDict2`, then the four transports (`hsDStep1`-`hsDStep4`). -/
abbrev hsAfCore4R (p q r s : X ⟶ X) :
    braid V X ≫ ((p ≫ (q ≫ (r ≫ s))) ⊗ₘ 𝟙 V) ⟶
      ((𝟙 V ⊗ₘ p) ≫ ((𝟙 V ⊗ₘ q) ≫ ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s)))) ≫ braid V X :=
  braid V X ◁ ((tensorRightComp p (q ≫ (r ≫ s)) V).inv ≫
      (p ⊗ₘ 𝟙 V) ◁ ((tensorRightComp q (r ≫ s) V).inv ≫ (q ⊗ₘ 𝟙 V) ◁ (tensorRightComp r s V).inv)) ≫
    ((α_ (braid V X) (p ⊗ₘ 𝟙 V) ((q ⊗ₘ 𝟙 V) ≫ ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V)))).inv ≫
      (braidNat (𝟙 V) p).inv ▷ ((q ⊗ₘ 𝟙 V) ≫ ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V))) ≫
      (α_ (𝟙 V ⊗ₘ p) (braid V X) ((q ⊗ₘ 𝟙 V) ≫ ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V)))).hom) ≫
    (𝟙 V ⊗ₘ p) ◁
      (((α_ (braid V X) (q ⊗ₘ 𝟙 V) ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V))).inv ≫
          (braidNat (𝟙 V) q).inv ▷ ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V)) ≫
          (α_ (𝟙 V ⊗ₘ q) (braid V X) ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V))).hom) ≫
        (𝟙 V ⊗ₘ q) ◁
          (((α_ (braid V X) (r ⊗ₘ 𝟙 V) (s ⊗ₘ 𝟙 V)).inv ≫ (braidNat (𝟙 V) r).inv ▷ (s ⊗ₘ 𝟙 V) ≫
              (α_ (𝟙 V ⊗ₘ r) (braid V X) (s ⊗ₘ 𝟙 V)).hom) ≫
            (𝟙 V ⊗ₘ r) ◁ (braidNat (𝟙 V) s).inv ≫ (α_ (𝟙 V ⊗ₘ r) (𝟙 V ⊗ₘ s) (braid V X)).inv) ≫
        (α_ (𝟙 V ⊗ₘ q) ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s)) (braid V X)).inv) ≫
    (α_ (𝟙 V ⊗ₘ p) ((𝟙 V ⊗ₘ q) ≫ ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s))) (braid V X)).inv

theorem hsAf_core4 (p q r s : X ⟶ X) : hsAfCore4L V X p q r s = hsAfCore4R V X p q r s := by
  calc hsAfCore4L V X p q r s
      = braid V X ◁ (tensorRightComp p (q ≫ (r ≫ s)) V).inv ≫
          ((α_ (braid V X) (p ⊗ₘ 𝟙 V) ((q ≫ (r ≫ s)) ⊗ₘ 𝟙 V)).inv ≫
            (braidNat (𝟙 V) p).inv ▷ ((q ≫ (r ≫ s)) ⊗ₘ 𝟙 V) ≫
            (α_ (𝟙 V ⊗ₘ p) (braid V X) ((q ≫ (r ≫ s)) ⊗ₘ 𝟙 V)).hom) ≫
          (𝟙 V ⊗ₘ p) ◁ hsAfCore3L V X q r s ≫
          (α_ (𝟙 V ⊗ₘ p) ((𝟙 V ⊗ₘ q) ≫ ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s))) (braid V X)).inv := by
        simp only [hsAfCore4L, hsAfCore3L]
        rw [hsAf_braidNat_comp_inv V X p (q ≫ (r ≫ s))]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc]
        bicategory
    _ = braid V X ◁ (tensorRightComp p (q ≫ (r ≫ s)) V).inv ≫
          ((α_ (braid V X) (p ⊗ₘ 𝟙 V) ((q ≫ (r ≫ s)) ⊗ₘ 𝟙 V)).inv ≫
            (braidNat (𝟙 V) p).inv ▷ ((q ≫ (r ≫ s)) ⊗ₘ 𝟙 V) ≫
            (α_ (𝟙 V ⊗ₘ p) (braid V X) ((q ≫ (r ≫ s)) ⊗ₘ 𝟙 V)).hom) ≫
          (𝟙 V ⊗ₘ p) ◁ (braid V X ◁ ((tensorRightComp q (r ≫ s) V).inv ≫ (q ⊗ₘ 𝟙 V) ◁ (tensorRightComp r s V).inv)) ≫
          (𝟙 V ⊗ₘ p) ◁
            (((α_ (braid V X) (q ⊗ₘ 𝟙 V) ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V))).inv ≫
                (braidNat (𝟙 V) q).inv ▷ ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V)) ≫
                (α_ (𝟙 V ⊗ₘ q) (braid V X) ((r ⊗ₘ 𝟙 V) ≫ (s ⊗ₘ 𝟙 V))).hom) ≫
              (𝟙 V ⊗ₘ q) ◁
                (((α_ (braid V X) (r ⊗ₘ 𝟙 V) (s ⊗ₘ 𝟙 V)).inv ≫ (braidNat (𝟙 V) r).inv ▷ (s ⊗ₘ 𝟙 V) ≫
                    (α_ (𝟙 V ⊗ₘ r) (braid V X) (s ⊗ₘ 𝟙 V)).hom) ≫
                  (𝟙 V ⊗ₘ r) ◁ (braidNat (𝟙 V) s).inv ≫ (α_ (𝟙 V ⊗ₘ r) (𝟙 V ⊗ₘ s) (braid V X)).inv) ≫
              (α_ (𝟙 V ⊗ₘ q) ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s)) (braid V X)).inv) ≫
          (α_ (𝟙 V ⊗ₘ p) ((𝟙 V ⊗ₘ q) ≫ ((𝟙 V ⊗ₘ r) ≫ (𝟙 V ⊗ₘ s))) (braid V X)).inv := by
        rw [hsAf_core3]
        simp only [hsAfCore3R, whiskerLeft_comp, Category.assoc]
    _ = _ := by
        simp only [Category.assoc]
        rw [hsAf_tr_exchange_assoc]
        simp only [hsAfCore4R, whiskerLeft_comp, Category.assoc]

end HsAfGeneric

/-! ### The rung of a row whose hand cell acts between a fixed prefix and a fixed suffix (phase C, rows C7-C13) -/

section HsAfRung

variable {B : Type u} [Bicategory.{w, v} B]

/-- **A rung from its core.** The hand word is `Pre ≫ s ≫ SufH`, the engine word `Pre ≫ aX ≫ t ≫ SufE`; the dictionaries are
`C : s ≅ aX ≫ (t ≫ aXi)` (the box part) followed by the suffix iso `SufIso : aXi ≫ SufH ≅ SufE` under `Pre ≫ aX ≫ t`; the hand cell
`η : s ⟶ s'`, the engine move `κ : t ⟶ t'`. The rung follows from the core `η ≫ C'.hom = C.hom ≫ aX ◁ (κ ▷ aXi)` by one interchange
(`κ` past `SufIso`). -/
theorem hsAf_rung5 {a w w' z : B} (Pre : a ⟶ w) (aX : w ⟶ w') (aXi : w' ⟶ w) (SufH : w ⟶ z) (SufE : w' ⟶ z)
    (SufIso : aXi ≫ SufH ≅ SufE) {s s' : w ⟶ w} {t t' : w' ⟶ w'} (η : s ⟶ s')
    (C : s ≅ aX ≫ (t ≫ aXi)) (C' : s' ≅ aX ≫ (t' ≫ aXi)) (κ : t ⟶ t')
    (core : η ≫ C'.hom = C.hom ≫ aX ◁ (κ ▷ aXi)) :
    Pre ◁ (η ▷ SufH) ≫ Pre ◁ (C'.hom ▷ SufH) ≫ Pre ◁ ((α_ aX (t' ≫ aXi) SufH).hom ≫ aX ◁ (α_ t' aXi SufH).hom) ≫
        Pre ◁ (aX ◁ (t' ◁ SufIso.hom)) =
      Pre ◁ (C.hom ▷ SufH) ≫ Pre ◁ ((α_ aX (t ≫ aXi) SufH).hom ≫ aX ◁ (α_ t aXi SufH).hom) ≫
        Pre ◁ (aX ◁ (t ◁ SufIso.hom)) ≫ Pre ◁ (aX ◁ (κ ▷ SufE)) := by
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, core, comp_whiskerRight, whiskerLeft_comp_assoc]
  congr 1
  calc _ = Pre ◁ ((α_ aX (t ≫ aXi) SufH).hom ≫ aX ◁ (α_ t aXi SufH).hom) ≫
        Pre ◁ (aX ◁ (κ ▷ (aXi ≫ SufH) ≫ t' ◁ SufIso.hom)) := by bicategory
    _ = Pre ◁ ((α_ aX (t ≫ aXi) SufH).hom ≫ aX ◁ (α_ t aXi SufH).hom) ≫
        Pre ◁ (aX ◁ (t ◁ SufIso.hom ≫ κ ▷ SufE)) := by rw [← whisker_exchange]
    _ = _ := by simp only [whiskerLeft_comp, Category.assoc]

end HsAfRung

/-! ### The core of row C8 (generic): the box block `(M ⊗ U) ⊗ (N ⊗ U)` split two ways past `a•` -/

section HsAfBoxBlock

/-- The modification law of the unit `η^a` at `(f, g, h)`, solved: the unit inserted after the block and `a_{(f,g,h)}` is the unit
inserted before the block and `a•_{(f,g,h)}⁻¹`. -/
theorem hsAf_unit_assocNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom ≫ (α_ _ _ _).inv ≫ (assocNat f g h).hom ▷ assocInv X' Y' Z' ≫ (α_ _ _ _).hom =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ (assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ _ _ _).hom ≫
        assoc X Y Z ◁ (assocInvNat f g h).inv := by
  have E := (assocUnit_isModif f g h).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at E
  rw [← cancel_mono (assoc X Y Z ◁ (assocInvNat f g h).hom ≫ (α_ _ _ _).inv)]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  exact E


/-- A 2-cell before a unit inserted by `λ⁻¹` passes to after it (the interchange law at the unit). -/
@[reassoc]
theorem hsAf_unit_exchange {a b : B} {s s' : a ⟶ b} (θ : s ⟶ s') {u : a ⟶ a} (η : 𝟙 a ⟶ u) :
    θ ≫ (λ_ s').inv ≫ η ▷ s' = (λ_ s).inv ≫ η ▷ s ≫ u ◁ θ := by
  rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]

variable (A V : B) (M N : A ⟶ A)

/-- The first tensorator of `assocInvNat_split` at `(U ⊙ M, U ⊙ U, (N ⊗ U) ⊙ U)` is the engine's split `unitBlockMerge⁻¹` with the
unit constraint `tensorIdRight`. -/
theorem hsAf_split_tensorator_T' :
    ((tensorFun B).map₂Iso (Iso.prod (λ_ M).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 V)).symm (ρ_ (N ⊗ₘ 𝟙 V)).symm) ≪≫
          (tensorFun B).mapComp (𝟙 V ×ₘ (N ⊗ₘ 𝟙 V)) (𝟙 V ×ₘ 𝟙 (A ⊗ V)))) ≪≫
        (tensorFun B).mapComp (𝟙 A ×ₘ (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))) (M ×ₘ (𝟙 V ⊗ₘ 𝟙 (A ⊗ V)))) ≪≫
      whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))) (tensorIdRight M V (A ⊗ V)) =
    (unitBlockMerge M (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))).symm := by
  ext
  simp only [unitBlockMerge, tensorIdRight, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [whiskerLeft_map₂_eq, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  apply Prod.ext
  · simp
  · show ((tensorFun B).map₂ ((λ_ (𝟙 V)).inv ×ₘ (ρ_ (N ⊗ₘ 𝟙 V)).inv) ≫
        ((tensorFun B).mapComp (𝟙 V ×ₘ (N ⊗ₘ 𝟙 V)) (𝟙 (V, A ⊗ V))).hom) ≫
        (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V)) ◁ ((tensorFun B).mapId (V, A ⊗ V)).hom = (ρ_ (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))).inv
    rw [Pseudofunctor.mapComp_id_right_hom]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id, ← PrelaxFunctor.map₂_comp_assoc]
    rw [show ((λ_ (𝟙 V)).inv ×ₘ (ρ_ (N ⊗ₘ 𝟙 V)).inv) ≫ (ρ_ (𝟙 V ×ₘ (N ⊗ₘ 𝟙 V))).hom = 𝟙 _ from
      Prod.ext (by simp [Bicategory.unitors_equal]) (by simp), PrelaxFunctor.map₂_id, Category.id_comp]

/-- The second tensorator of `assocInvNat_split` is the hand's split `unitBlockMerge⁻¹` with the unit constraint `tensorIdLeft`. -/
theorem hsAf_split_tensorator_S :
    ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ M).symm (λ_ (𝟙 V)).symm) ≪≫
          (tensorFun B).mapComp (𝟙 A ×ₘ 𝟙 V) (M ×ₘ 𝟙 V)) (ρ_ (N ⊗ₘ 𝟙 V)).symm) ≪≫
        (tensorFun B).mapComp ((𝟙 A ⊗ₘ 𝟙 V) ×ₘ (N ⊗ₘ 𝟙 V)) ((M ⊗ₘ 𝟙 V) ×ₘ 𝟙 (A ⊗ V))) =
      (unitBlockMerge (M ⊗ₘ 𝟙 V) (N ⊗ₘ 𝟙 V)).symm ≪≫
        whiskerRightIso (tensorIdLeft A V (N ⊗ₘ 𝟙 V)).symm ((M ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 (A ⊗ V)) := by
  ext
  simp only [unitBlockMerge, tensorIdLeft, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [map₂_whiskerRight_eq, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  apply Prod.ext
  · show (tensorFun B).map₂ ((λ_ M).inv ×ₘ (λ_ (𝟙 V)).inv) ≫ ((tensorFun B).mapComp (𝟙 (A, V)) (M ×ₘ 𝟙 V)).hom =
        (λ_ (M ⊗ₘ 𝟙 V)).inv ≫ ((tensorFun B).mapId (A, V)).inv ▷ (M ⊗ₘ 𝟙 V)
    rw [Pseudofunctor.mapComp_id_left_hom]
    simp only [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc]
    rw [show ((λ_ M).inv ×ₘ (λ_ (𝟙 V)).inv) ≫ (λ_ (M ×ₘ 𝟙 V)).hom = 𝟙 _ from Prod.ext (by simp) (by simp),
      PrelaxFunctor.map₂_id, Category.id_comp]
  · simp

/-- `hsAf_split_tensorator_T'` solved for the tensorator. -/
theorem hsAf_split_tensorator_T :
    ((tensorFun B).map₂Iso (Iso.prod (λ_ M).symm ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 V)).symm (ρ_ (N ⊗ₘ 𝟙 V)).symm) ≪≫
          (tensorFun B).mapComp (𝟙 V ×ₘ (N ⊗ₘ 𝟙 V)) (𝟙 V ×ₘ 𝟙 (A ⊗ V)))) ≪≫
        (tensorFun B).mapComp (𝟙 A ×ₘ (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))) (M ×ₘ (𝟙 V ⊗ₘ 𝟙 (A ⊗ V)))) =
      (unitBlockMerge M (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))).symm ≪≫
        (whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))) (tensorIdRight M V (A ⊗ V))).symm := by
  rw [← hsAf_split_tensorator_T' A V M N, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- The box pieces of `hsCDict7`, generic: the unit `a ≫ a•` inserted after the block, the block past `a` (`assocNat`), the block
split (`blockUnitMerge⁻¹`). -/
noncomputable def hsAfBCore7 :
    ((M ⊗ₘ 𝟙 V) ⊗ₘ (N ⊗ₘ 𝟙 V)) ≅
      assoc A V (A ⊗ V) ≫ (((M ⊗ₘ 𝟙 (V ⊗ (A ⊗ V))) ≫ (𝟙 A ⊗ₘ (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V)))) ≫ assocInv A V (A ⊗ V)) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso ((M ⊗ₘ 𝟙 V) ⊗ₘ (N ⊗ₘ 𝟙 V)) (assocUnit A V (A ⊗ V)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat M (𝟙 V) (N ⊗ₘ 𝟙 V)) (assocInv A V (A ⊗ V)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assoc A V (A ⊗ V))
      (whiskerRightIso (blockUnitMerge M (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))).symm (assocInv A V (A ⊗ V)))

/-- The box pieces of `hsCDict8`, generic: the unit `a ≫ a•` inserted before the split block, `N ⊗ U` past `a•` (`tensorIdLeft`,
`assocInvNat⁻¹`), `M ⊗ U` past `a•` (`assocInvNat⁻¹`, `tensorIdRight`). -/
noncomputable def hsAfBCore8 :
    ((𝟙 (A ⊗ V) ⊗ₘ (N ⊗ₘ 𝟙 V)) ≫ ((M ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 (A ⊗ V))) ≅
      assoc A V (A ⊗ V) ≫ (((𝟙 A ⊗ₘ (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))) ≫ (M ⊗ₘ 𝟙 (V ⊗ (A ⊗ V)))) ≫ assocInv A V (A ⊗ V)) :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocUnit A V (A ⊗ V)) ((𝟙 (A ⊗ V) ⊗ₘ (N ⊗ₘ 𝟙 V)) ≫ ((M ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 (A ⊗ V))) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc A V (A ⊗ V))
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerLeftIso (assocInv A V (A ⊗ V)) (tensorIdLeft A V (N ⊗ₘ 𝟙 V)).symm ≪≫
          (assocInvNat (𝟙 A) (𝟙 V) (N ⊗ₘ 𝟙 V)).symm) ((M ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 (A ⊗ V)) ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V)))
          ((assocInvNat M (𝟙 V) (𝟙 (A ⊗ V))).symm ≪≫
            whiskerRightIso (tensorIdRight M V (A ⊗ V)) (assocInv A V (A ⊗ V))) ≪≫
        (α_ _ _ _).symm)

/-- The joint `a•`-naturality at `(M, U, N ⊗ U)` inverted: the hand's split with `tensorIdLeft`, the two sequential naturalities,
the engine's split with `tensorIdRight`. -/
theorem hsAf_assocInvNat_block_inv :
    (assocInvNat M (𝟙 V) (N ⊗ₘ 𝟙 V)).inv =
      assocInv A V (A ⊗ V) ◁ ((unitBlockMerge (M ⊗ₘ 𝟙 V) (N ⊗ₘ 𝟙 V)).inv ≫
          (tensorIdLeft A V (N ⊗ₘ 𝟙 V)).inv ▷ ((M ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 (A ⊗ V))) ≫
        (squarePaste (assocInvNat (𝟙 A) (𝟙 V) (N ⊗ₘ 𝟙 V)) (assocInvNat M (𝟙 V) (𝟙 (A ⊗ V)))).inv ≫
        ((𝟙 A ⊗ₘ (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))) ◁ (tensorIdRight M V (A ⊗ V)).hom ≫
          (unitBlockMerge M (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))).hom) ▷ assocInv A V (A ⊗ V) := by
  rw [assocInvNat_split (λ_ M).symm (λ_ (𝟙 V)).symm (ρ_ (N ⊗ₘ 𝟙 V)).symm, hsAf_split_tensorator_T, hsAf_split_tensorator_S]
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]

/-- **The core of row C8, generic**: the block split `unitBlockMerge⁻¹` followed by the sequential box moves past `a•` is the joint move
(`assocNat M U (N ⊗ U)` with the unit `a ≫ a•`), the split `blockUnitMerge⁻¹` and the engine's swap `blockInterchange⁻¹`. -/
theorem hsAf_boxBlock_core :
    (unitBlockMerge (M ⊗ₘ 𝟙 V) (N ⊗ₘ 𝟙 V)).inv ≫ (hsAfBCore8 A V M N).hom =
      (hsAfBCore7 A V M N).hom ≫
        assoc A V (A ⊗ V) ◁ ((blockInterchange M (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))).inv ▷ assocInv A V (A ⊗ V)) := by
  have hκ : assoc A V (A ⊗ V) ◁ ((blockUnitMerge M (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))).inv ▷ assocInv A V (A ⊗ V)) ≫
      assoc A V (A ⊗ V) ◁ ((blockInterchange M (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))).inv ▷ assocInv A V (A ⊗ V)) =
      assoc A V (A ⊗ V) ◁ ((unitBlockMerge M (𝟙 V ⊗ₘ (N ⊗ₘ 𝟙 V))).inv ▷ assocInv A V (A ⊗ V)) := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight]
    simp [blockInterchange]
  have hM := hsAf_unit_assocNat M (𝟙 V) (N ⊗ₘ 𝟙 V)
  simp only [hsAfBCore7, hsAfBCore8, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [hκ, reassoc_of% hM, hsAf_assocInvNat_block_inv A V M N, hsAf_unit_exchange_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    comp_whiskerRight, whiskerLeft_comp, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_whiskerRight_assoc,
    whiskerLeft_hom_inv_whiskerRight, hom_inv_whiskerRight, Category.comp_id]
  bicategory

end HsAfBoxBlock

/-! ### Row C2's generic pieces: the unitor-agreement and the split of the sink block (`hsAf_sinkSplit_core`). -/

section HsAfSinkSplit

/-- The inverse form of the left triangle identity of an adjoint equivalence: `f ◁ ε⁻¹ ; α⁻¹ ; η⁻¹ ▷ f = ρ ; λ⁻¹`. -/
theorem hsAf_tri_inv {a b : B} (e : a ≌ b) :
    e.hom ◁ e.counit.inv ≫ (α_ e.hom e.inv e.hom).inv ≫ e.unit.inv ▷ e.hom = (ρ_ e.hom).hom ≫ (λ_ e.hom).inv := by
  have h := e.left_triangle_hom
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
    Category.id_comp, Category.assoc] at h
  rw [← cancel_epi (e.unit.hom ▷ e.hom ≫ (α_ e.hom e.inv e.hom).hom ≫ e.hom ◁ e.counit.hom)]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight]
  calc 𝟙 _ = ((λ_ e.hom).hom ≫ (ρ_ e.hom).inv) ≫ (ρ_ e.hom).hom ≫ (λ_ e.hom).inv := by simp
    _ = _ := by rw [← h]; simp only [Category.assoc, Category.comp_id]

/-! The unitor equivalences at `I` with their 1-cells, units and counits restated on the plain objects `I`, `I ⊗ I` (the components of
`lunitEquiv`, `runitEquiv` carry `(Pseudofunctor.id B).obj I`-shaped objects, on which `simp` fails). -/

def hsAfLun : unitObj B ⊗ unitObj B ⟶ unitObj B := lunit (unitObj B)
def hsAfLunInv : unitObj B ⟶ unitObj B ⊗ unitObj B := lunitInv (unitObj B)
def hsAfRun : unitObj B ⊗ unitObj B ⟶ unitObj B := runit (unitObj B)
def hsAfRunInv : unitObj B ⟶ unitObj B ⊗ unitObj B := runitInv (unitObj B)
def hsAfEtaL : 𝟙 (unitObj B ⊗ unitObj B) ≅ hsAfLun ≫ hsAfLunInv := Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)
def hsAfEpsL : hsAfLunInv ≫ hsAfLun ≅ 𝟙 (unitObj B) := Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)
def hsAfEtaR : 𝟙 (unitObj B ⊗ unitObj B) ≅ hsAfRun ≫ hsAfRunInv := Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)
def hsAfEpsR : hsAfRunInv ≫ hsAfRun ≅ 𝟙 (unitObj B) := Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)
def hsAfUps : (hsAfLun : unitObj B ⊗ unitObj B ⟶ unitObj B) ≅ hsAfRun := unitorsAgreeIso
def hsAfGamma : (hsAfLunInv : unitObj B ⟶ unitObj B ⊗ unitObj B) ≅ hsAfRunInv := Swallowtail.lunitInvIsoRunitInv

theorem hsAfGamma_eq :
    (hsAfGamma : (hsAfLunInv : unitObj B ⟶ unitObj B ⊗ unitObj B) ≅ hsAfRunInv) =
      (ρ_ hsAfLunInv).symm ≪≫ whiskerLeftIso hsAfLunInv (hsAfEtaR ≪≫ whiskerRightIso hsAfUps.symm hsAfRunInv) ≪≫
        (α_ hsAfLunInv hsAfLun hsAfRunInv).symm ≪≫ whiskerRightIso hsAfEpsL hsAfRunInv ≪≫ λ_ hsAfRunInv := rfl

theorem hsAf_triL :
    hsAfLun ◁ hsAfEpsL.inv ≫ (α_ hsAfLun hsAfLunInv hsAfLun).inv ≫ hsAfEtaL.inv ▷ hsAfLun =
      (ρ_ (hsAfLun : unitObj B ⊗ unitObj B ⟶ unitObj B)).hom ≫ (λ_ hsAfLun).inv :=
  hsAf_tri_inv ((lunitEquiv B).app (unitObj B))

theorem hsAf_triR :
    hsAfRun ◁ hsAfEpsR.inv ≫ (α_ hsAfRun hsAfRunInv hsAfRun).inv ≫ hsAfEtaR.inv ▷ hsAfRun =
      (ρ_ (hsAfRun : unitObj B ⊗ unitObj B ⟶ unitObj B)).hom ≫ (λ_ hsAfRun).inv :=
  hsAf_tri_inv ((runitEquiv B).app (unitObj B))

/-- The engine's `lunitIsoRunitUnit : L_I ≅ R_I` (the full mate of `Swallowtail.lunitInvIsoRunitInv`) is `υ_I = unitorsAgreeIso`:
de-mating twice, by the inverse triangle identities of `L` and `R` at `I` and two interchanges. -/
theorem hsAf_lunitIsoRunitUnit_eq : (lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)) = unitorsAgreeIso := by
  have e1 : (lunitIsoRunitUnit : lunit (unitObj B) ≅ runit (unitObj B)) = fullMate hsAfEtaL.symm hsAfEpsR.symm hsAfGamma := rfl
  rw [e1, hsAfGamma_eq]
  show fullMate hsAfEtaL.symm hsAfEpsR.symm _ = hsAfUps
  ext
  simp only [fullMate, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, Category.assoc]
  calc _ = 𝟙 hsAfLun ⊗≫ hsAfLun ◁ hsAfEpsR.inv ⊗≫ (hsAfLun ◁ hsAfEpsL.inv) ▷ (hsAfRunInv ≫ hsAfRun) ⊗≫
        (((hsAfLun ≫ hsAfLunInv) ◁ (hsAfUps.hom ▷ hsAfRunInv ≫ hsAfEtaR.inv)) ≫ hsAfEtaL.inv ▷ 𝟙 (unitObj B ⊗ unitObj B)) ▷ hsAfRun ⊗≫
        𝟙 hsAfRun := by
        bicategory
    _ = 𝟙 hsAfLun ⊗≫ hsAfLun ◁ hsAfEpsR.inv ⊗≫ (hsAfLun ◁ hsAfEpsL.inv) ▷ (hsAfRunInv ≫ hsAfRun) ⊗≫
        ((hsAfEtaL.inv ▷ (hsAfLun ≫ hsAfRunInv)) ≫ 𝟙 (unitObj B ⊗ unitObj B) ◁ (hsAfUps.hom ▷ hsAfRunInv ≫ hsAfEtaR.inv)) ▷ hsAfRun ⊗≫
        𝟙 hsAfRun := by
        rw [whisker_exchange]
    _ = 𝟙 hsAfLun ⊗≫ hsAfLun ◁ hsAfEpsR.inv ⊗≫
        (hsAfLun ◁ hsAfEpsL.inv ≫ (α_ hsAfLun hsAfLunInv hsAfLun).inv ≫ hsAfEtaL.inv ▷ hsAfLun) ▷ (hsAfRunInv ≫ hsAfRun) ⊗≫
        hsAfUps.hom ▷ (hsAfRunInv ≫ hsAfRun) ⊗≫ hsAfEtaR.inv ▷ hsAfRun ⊗≫ 𝟙 hsAfRun := by
        bicategory
    _ = 𝟙 hsAfLun ⊗≫ hsAfLun ◁ hsAfEpsR.inv ⊗≫ ((ρ_ hsAfLun).hom ≫ (λ_ hsAfLun).inv) ▷ (hsAfRunInv ≫ hsAfRun) ⊗≫
        hsAfUps.hom ▷ (hsAfRunInv ≫ hsAfRun) ⊗≫ hsAfEtaR.inv ▷ hsAfRun ⊗≫ 𝟙 hsAfRun := by
        rw [hsAf_triL]
    _ = 𝟙 hsAfLun ⊗≫ (hsAfLun ◁ hsAfEpsR.inv ≫ hsAfUps.hom ▷ (hsAfRunInv ≫ hsAfRun)) ⊗≫ hsAfEtaR.inv ▷ hsAfRun ⊗≫ 𝟙 hsAfRun := by
        bicategory
    _ = 𝟙 hsAfLun ⊗≫ (hsAfUps.hom ▷ 𝟙 (unitObj B) ≫ hsAfRun ◁ hsAfEpsR.inv) ⊗≫ hsAfEtaR.inv ▷ hsAfRun ⊗≫ 𝟙 hsAfRun := by
        rw [whisker_exchange]
    _ = hsAfUps.hom ≫ (𝟙 hsAfRun ⊗≫ (hsAfRun ◁ hsAfEpsR.inv ≫ (α_ hsAfRun hsAfRunInv hsAfRun).inv ≫ hsAfEtaR.inv ▷ hsAfRun) ⊗≫ 𝟙 hsAfRun) := by
        bicategory
    _ = hsAfUps.hom := by
        rw [hsAf_triR]
        bicategory

/-- A rung whose frame conversion acts on the prefix: `Pre_H ≅ PreE ≫ aIX` (natural in the rest), from the core on `aIX ≫ t`. -/
theorem hsAf_rungPre {a w w' z : B} {PreH : a ⟶ w} {PreE : a ⟶ w'} {aIX : w' ⟶ w} (PreIso : PreH ≅ PreE ≫ aIX)
    {t t' : w ⟶ z} (η : t ⟶ t') {c c' : w' ⟶ z} (R : aIX ≫ t ≅ c) (R' : aIX ≫ t' ≅ c') (κ : c ⟶ c')
    (core : aIX ◁ η ≫ R'.hom = R.hom ≫ κ) :
    PreH ◁ η ≫ (PreIso.hom ▷ t' ≫ (α_ PreE aIX t').hom) ≫ PreE ◁ R'.hom =
      (PreIso.hom ▷ t ≫ (α_ PreE aIX t).hom) ≫ PreE ◁ R.hom ≫ PreE ◁ κ := by
  calc _ = (PreH ◁ η ≫ PreIso.hom ▷ t') ≫ (α_ PreE aIX t').hom ≫ PreE ◁ R'.hom := by simp only [Category.assoc]
    _ = (PreIso.hom ▷ t ≫ (PreE ≫ aIX) ◁ η) ≫ (α_ PreE aIX t').hom ≫ PreE ◁ R'.hom := by rw [whisker_exchange]
    _ = PreIso.hom ▷ t ≫ (α_ PreE aIX t).hom ≫ PreE ◁ (aIX ◁ η ≫ R'.hom) := by bicategory
    _ = _ := by rw [core]; simp only [whiskerLeft_comp, Category.assoc]

/-- The inner rung: a hand cell `η` on the sink segment `s` after the braid word `W ≫ aa`, the dictionaries `D : s ≅ aa ≫ sp`,
`D' : s' ≅ aa ≫ sp'`, the bookkeeping `R : W ≫ aa ≅ CW` of the braid word and the engine move `κ : sp ⟶ sp'`, from the core
`η ≫ D'.hom = D.hom ≫ aa ◁ κ` by one interchange (`κ` past `R`). -/
theorem hsAf_rungInner {a b c z : B} (W : a ⟶ b) (aa : b ⟶ c) {s s' : b ⟶ z} (η : s ⟶ s') {sp sp' : c ⟶ z}
    (D : s ≅ aa ≫ sp) (D' : s' ≅ aa ≫ sp') (κ : sp ⟶ sp') (core : η ≫ D'.hom = D.hom ≫ aa ◁ κ)
    {CW : a ⟶ c} (R : W ≫ aa ≅ CW) :
    W ◁ η ≫ W ◁ D'.hom ≫ (α_ W aa sp').inv ≫ R.hom ▷ sp' =
      W ◁ D.hom ≫ (α_ W aa sp).inv ≫ R.hom ▷ sp ≫ CW ◁ κ := by
  rw [← whiskerLeft_comp_assoc, core, whiskerLeft_comp_assoc]
  congr 1
  calc _ = (α_ W aa sp).inv ≫ ((W ≫ aa) ◁ κ ≫ R.hom ▷ sp') := by bicategory
    _ = (α_ W aa sp).inv ≫ (R.hom ▷ sp ≫ CW ◁ κ) := by rw [whisker_exchange]
    _ = _ := by simp only [Category.assoc]

variable {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B)

/-- The dictionary piece of `hsCDict0` on the sink block (generic): `blockUnitMerge⁻¹`, `lunitNat E`, the unit `a ≫ a•` inserted. -/
noncomputable def hsAfSinkD0 :
    (F ⊗ₘ E) ≫ lunit (unitObj B) ≅ assoc y₁ y₂ R ≫ ((assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ E) :=
  whiskerRightIso (blockUnitMerge F E).symm (lunit (unitObj B)) ≪⊗≫ whiskerLeftIso (F ⊗ₘ 𝟙 R) (lunitNat E) ≪⊗≫
    ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ R) ((F ⊗ₘ 𝟙 R) ≫ lunit R ≫ E)) ≪⊗≫ Iso.refl _

/-- The dictionary piece of `hsCDict2` on the sinks (generic): `runitNat F`, `tensorIdLeft⁻¹`, `rightTwoUnitor`, `assocNat`,
`tensorLeftComp`. -/
noncomputable def hsAfSinkD2 :
    ((𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ≫ (F ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) ≅
      assoc y₁ y₂ R ≫ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) ≫ F) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) (runitNat F) ≪⊗≫
    whiskerRightIso (whiskerRightIso (tensorIdLeft y₁ y₂ E).symm _ ≪≫ whiskerLeftIso _ (rightTwoUnitor y₁ y₂) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (assocNat (𝟙 y₁) (𝟙 y₂) E) _ ≪≫ α_ _ _ _) F ≪⊗≫
    whiskerLeftIso (assoc y₁ y₂ R) (whiskerRightIso (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)) F) ≪⊗≫ Iso.refl _

set_option quotPrecheck false

local notation "Blk" => ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ E)
local notation "Em" => (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)
local notation "En" => (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E))
local notation "aR" => assoc y₁ y₂ R
local notation "aRi" => assocInv y₁ y₂ R
local notation "aI" => assoc y₁ y₂ (unitObj B)
local notation "aIi" => assocInv y₁ y₂ (unitObj B)
local notation "Ru" => runit (y₁ ⊗ y₂)
local notation "Ru2" => (𝟙 y₁ ⊗ₘ runit y₂)
local notation "LI" => lunit (unitObj B)
local notation "RI" => runit (unitObj B)
local notation "LR" => lunit R
local notation "F1" => (F ⊗ₘ 𝟙 R)
local notation "FI" => (F ⊗ₘ 𝟙 (unitObj B))
local notation "FE" => (F ⊗ₘ E)
local notation "ηa" => (assocUnit y₁ y₂ R).hom
local notation "ηI" => (assocUnit y₁ y₂ (unitObj B)).hom
local notation "εI" => (assocCounit y₁ y₂ (unitObj B)).hom
local notation "υ" => (unitorsAgreeIso (B := B)).hom
local notation "uB" => (unitBlockMerge F E).inv
local notation "bB" => (blockUnitMerge F E).inv
local notation "bBh" => (blockUnitMerge F E).hom
local notation "lN" => (lunitNat E).hom
local notation "lNi" => (lunitNat E).inv
local notation "rN" => (runitNat F).hom
local notation "tI" => (tensorIdLeft y₁ y₂ E).inv
local notation "rT" => (rightTwoUnitor y₁ y₂).hom
local notation "aN" => (assocNat (𝟙 y₁) (𝟙 y₂) E).hom
local notation "aIN" => (assocInvNat (𝟙 y₁) (𝟙 y₂) E).inv
local notation "tL" => (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).hom

set_option maxHeartbeats 1600000 in
/-- **The core of row C2, generic**: the hand's `υ_I` and `unitBlockMerge⁻¹` on the sink block, read through the dictionaries, is the
engine's `sinkTopEmptyPast⁻¹` under `a`. -/
theorem hsAf_sinkSplit_core :
    ((F ⊗ₘ E) ◁ unitorsAgreeIso.hom ≫ (unitBlockMerge F E).inv ▷ runit (unitObj B)) ≫ (hsAfSinkD2 F E).hom =
      (hsAfSinkD0 F E).hom ≫ assoc y₁ y₂ R ◁ (sinkTopEmptyPast F E).inv := by
  have hT := hsAf_unit_assocNat (𝟙 y₁) (𝟙 y₂) E
  have tri := assoc_left_triangle y₁ y₂ (unitObj B)
  simp only [hsAfSinkD0, hsAfSinkD2, sinkTopEmptyPast, blockInterchange, rightTwoUnitorAssocInv, varTgtFirst, hsAf_lunitIsoRunitUnit_eq,
    bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight]
  -- the hand side: `υ` past `uB`
  calc _ = 𝟙 _ ⊗≫ (FE ◁ υ ≫ uB ▷ RI) ⊗≫ Em ◁ rN ⊗≫ (tI ▷ Ru) ▷ F ⊗≫ (Blk ◁ rT) ▷ F ⊗≫ (aN ▷ Ru2) ▷ F ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (uB ▷ LI ≫ (Em ≫ FI) ◁ υ) ⊗≫ Em ◁ rN ⊗≫ (tI ▷ Ru) ▷ F ⊗≫ (Blk ◁ rT) ▷ F ⊗≫ (aN ▷ Ru2) ▷ F ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- the triangle of `a` at `(y₁, y₂, I)` inserted, `εI` past `aN`
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫ Em ◁ (FI ◁ υ ≫ rN) ⊗≫ (tI ▷ Ru) ▷ F ⊗≫ Blk ◁ (rT ▷ F) ⊗≫
          Blk ◁ (((λ_ aI).hom ≫ (ρ_ aI).inv) ▷ (Ru2 ≫ F)) ⊗≫ aN ▷ (Ru2 ≫ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫ Em ◁ (FI ◁ υ ≫ rN) ⊗≫ (tI ▷ Ru) ▷ F ⊗≫ Blk ◁ (rT ▷ F) ⊗≫
          Blk ◁ ((ηI ▷ aI ≫ (α_ aI aIi aI).hom ≫ aI ◁ εI) ▷ (Ru2 ≫ F)) ⊗≫ aN ▷ (Ru2 ≫ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [← tri]
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫ Em ◁ (FI ◁ υ ≫ rN) ⊗≫ (tI ▷ Ru) ▷ F ⊗≫ Blk ◁ (rT ▷ F) ⊗≫ Blk ◁ ((ηI ▷ aI) ▷ (Ru2 ≫ F)) ⊗≫
          ((Blk ≫ aI) ◁ ((εI ▷ Ru2) ▷ F) ≫ aN ▷ ((𝟙 _ ≫ Ru2) ≫ F)) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫ Em ◁ (FI ◁ υ ≫ rN) ⊗≫ (tI ▷ Ru) ▷ F ⊗≫ Blk ◁ (rT ▷ F) ⊗≫ Blk ◁ ((ηI ▷ aI) ▷ (Ru2 ≫ F)) ⊗≫
          (aN ▷ (((aIi ≫ aI) ≫ Ru2) ≫ F) ≫ (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F)) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- `rT` past `ηI`, `aN`
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫ Em ◁ (FI ◁ υ ≫ rN) ⊗≫ (tI ▷ Ru) ▷ F ⊗≫
          ((Blk ≫ 𝟙 _) ◁ (rT ▷ F) ≫ (Blk ◁ ηI ≫ (α_ Blk aI aIi).inv ≫ aN ▷ aIi) ▷ ((aI ≫ Ru2) ≫ F)) ⊗≫
          (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫ Em ◁ (FI ◁ υ ≫ rN) ⊗≫ (tI ▷ Ru) ▷ F ⊗≫
          ((Blk ◁ ηI ≫ (α_ Blk aI aIi).inv ≫ aN ▷ aIi) ▷ (Ru ≫ F) ≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F)) ⊗≫
          (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- the unit law of `a` at `(U, U, E)`: the inserted `a ⊙ a•` and `a•`'s naturality inverse
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫ Em ◁ (FI ◁ υ ≫ rN) ⊗≫ (tI ▷ Ru) ▷ F ⊗≫
          (((ρ_ Blk).inv ≫ (Blk ◁ ηI ≫ (α_ Blk aI aIi).inv ≫ aN ▷ aIi ≫ (α_ aR En aIi).hom)) ▷ (Ru ≫ F)) ⊗≫
          ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫ (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫ Em ◁ (FI ◁ υ ≫ rN) ⊗≫ (tI ▷ Ru) ▷ F ⊗≫
          (((ρ_ Blk).inv ≫ ((ρ_ Blk).hom ≫ (λ_ Blk).inv ≫ ηa ▷ Blk ≫ (α_ aR aRi Blk).hom ≫ aR ◁ aIN)) ▷ (Ru ≫ F)) ⊗≫
          ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫ (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [hT]
    -- the inserted unit passes `tI`, `υ ; rN`, `uB` to the front
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫ Em ◁ (FI ◁ υ ≫ rN) ⊗≫
          (tI ▷ (Ru ≫ F) ≫ (λ_ (Blk ≫ (Ru ≫ F))).inv ≫ ηa ▷ (Blk ≫ (Ru ≫ F))) ⊗≫ aR ◁ (aIN ▷ (Ru ≫ F)) ⊗≫
          ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫ (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫ Em ◁ (FI ◁ υ ≫ rN) ⊗≫
          ((λ_ (Em ≫ (Ru ≫ F))).inv ≫ ηa ▷ (Em ≫ (Ru ≫ F)) ≫ (aR ≫ aRi) ◁ (tI ▷ (Ru ≫ F))) ⊗≫ aR ◁ (aIN ▷ (Ru ≫ F)) ⊗≫
          ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫ (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [hsAf_unit_exchange]
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫
          (Em ◁ (FI ◁ υ ≫ rN) ≫ (λ_ (Em ≫ (Ru ≫ F))).inv ≫ ηa ▷ (Em ≫ (Ru ≫ F))) ⊗≫ (aR ≫ aRi) ◁ (tI ▷ (Ru ≫ F)) ⊗≫
          aR ◁ (aIN ▷ (Ru ≫ F)) ⊗≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫ (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ uB ▷ LI ⊗≫
          ((λ_ (Em ≫ (FI ≫ LI))).inv ≫ ηa ▷ (Em ≫ (FI ≫ LI)) ≫ (aR ≫ aRi) ◁ (Em ◁ (FI ◁ υ ≫ rN))) ⊗≫ (aR ≫ aRi) ◁ (tI ▷ (Ru ≫ F)) ⊗≫
          aR ◁ (aIN ▷ (Ru ≫ F)) ⊗≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫ (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [hsAf_unit_exchange]
    _ = 𝟙 _ ⊗≫ (uB ▷ LI ≫ (λ_ ((Em ≫ FI) ≫ LI)).inv ≫ ηa ▷ ((Em ≫ FI) ≫ LI)) ⊗≫ (aR ≫ aRi) ◁ (Em ◁ (FI ◁ υ ≫ rN)) ⊗≫
          (aR ≫ aRi) ◁ (tI ▷ (Ru ≫ F)) ⊗≫ aR ◁ (aIN ▷ (Ru ≫ F)) ⊗≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫
          (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((λ_ (FE ≫ LI)).inv ≫ ηa ▷ (FE ≫ LI) ≫ (aR ≫ aRi) ◁ (uB ▷ LI)) ⊗≫ (aR ≫ aRi) ◁ (Em ◁ (FI ◁ υ ≫ rN)) ⊗≫
          (aR ≫ aRi) ◁ (tI ▷ (Ru ≫ F)) ⊗≫ aR ◁ (aIN ▷ (Ru ≫ F)) ⊗≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫
          (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [hsAf_unit_exchange]
    -- on the engine side `υ ; rN` come after `tI ; aIN` (one interchange)
    _ = 𝟙 _ ⊗≫ ((λ_ (FE ≫ LI)).inv ≫ ηa ▷ (FE ≫ LI) ≫ (aR ≫ aRi) ◁ (uB ▷ LI)) ⊗≫
          aR ◁ ((aRi ≫ Em) ◁ (FI ◁ υ ≫ rN) ≫ (aRi ◁ tI ≫ aIN) ▷ (Ru ≫ F)) ⊗≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫
          (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((λ_ (FE ≫ LI)).inv ≫ ηa ▷ (FE ≫ LI) ≫ (aR ≫ aRi) ◁ (uB ▷ LI)) ⊗≫
          aR ◁ ((aRi ◁ tI ≫ aIN) ▷ (FI ≫ LI) ≫ (En ≫ aIi) ◁ (FI ◁ υ ≫ rN)) ⊗≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫
          (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    -- the engine side with the cancelled `lN`, `bB` re-inserted
    _ = 𝟙 _ ⊗≫ (bB ▷ LI ≫ bBh ▷ LI) ⊗≫ ((λ_ (FE ≫ LI)).inv ≫ ηa ▷ (FE ≫ LI) ≫ (aR ≫ aRi) ◁ (uB ▷ LI)) ⊗≫
          aR ◁ ((aRi ◁ tI ≫ aIN) ▷ (FI ≫ LI) ≫ (En ≫ aIi) ◁ (FI ◁ υ ≫ rN)) ⊗≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫
          (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        simp only [inv_hom_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ bB ▷ LI ⊗≫ ((λ_ ((F1 ≫ (𝟙 (unitObj B) ⊗ₘ E)) ≫ LI)).inv ≫ ηa ▷ ((F1 ≫ (𝟙 (unitObj B) ⊗ₘ E)) ≫ LI) ≫
            (aR ≫ aRi) ◁ (bBh ▷ LI)) ⊗≫ (aR ≫ aRi) ◁ (uB ▷ LI) ⊗≫
          aR ◁ ((aRi ◁ tI ≫ aIN) ▷ (FI ≫ LI) ≫ (En ≫ aIi) ◁ (FI ◁ υ ≫ rN)) ⊗≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫
          (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [← hsAf_unit_exchange (bBh ▷ LI) ηa]
        bicategory
    _ = 𝟙 _ ⊗≫ bB ▷ LI ⊗≫ (F1 ◁ lN ≫ F1 ◁ lNi) ⊗≫ ((λ_ (F1 ≫ ((𝟙 (unitObj B) ⊗ₘ E) ≫ LI))).inv ≫
            ηa ▷ (F1 ≫ ((𝟙 (unitObj B) ⊗ₘ E) ≫ LI))) ⊗≫ (aR ≫ aRi) ◁ (bBh ▷ LI) ⊗≫ (aR ≫ aRi) ◁ (uB ▷ LI) ⊗≫
          aR ◁ ((aRi ◁ tI ≫ aIN) ▷ (FI ≫ LI) ≫ (En ≫ aIi) ◁ (FI ◁ υ ≫ rN)) ⊗≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫
          (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        simp only [whiskerLeft_hom_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ bB ▷ LI ⊗≫ F1 ◁ lN ⊗≫ ((λ_ (F1 ≫ (LR ≫ E))).inv ≫ ηa ▷ (F1 ≫ (LR ≫ E)) ≫ (aR ≫ aRi) ◁ (F1 ◁ lNi)) ⊗≫
          (aR ≫ aRi) ◁ (bBh ▷ LI) ⊗≫ (aR ≫ aRi) ◁ (uB ▷ LI) ⊗≫
          aR ◁ ((aRi ◁ tI ≫ aIN) ▷ (FI ≫ LI) ≫ (En ≫ aIi) ◁ (FI ◁ υ ≫ rN)) ⊗≫ ((aR ≫ En) ≫ aIi) ◁ (rT ▷ F) ⊗≫
          (aR ≫ En) ◁ ((εI ▷ Ru2) ▷ F) ⊗≫ aR ◁ (tL ▷ F) ⊗≫ 𝟙 _ := by
        rw [← hsAf_unit_exchange (F1 ◁ lNi) ηa]
        bicategory
    _ = _ := by
        bicategory

end HsAfSinkSplit

/-! ### Row C20's generic piece: the triangle close (the hand's `k1⁻¹` against the engine's three boxes). -/

section HsAfTriangleClose

variable {A : B} (e : ShadowDatum .lower A) (M N : A ⟶ A)

/-- The five `− ⊗ U` factors of `T_A` merged into the box `T_A ⊗ U` (tensorators), in the atoms of a lower shadow datum
(HandReadC's `hsCMergeT d` is this at `lowerDatum d`, by `rfl`). -/
noncomputable def hsAfMergeT :
    (lunitInv A ⊗ₘ 𝟙 e.dual) ≫ ((e.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 e.dual) ≫ (assoc A e.dual A ⊗ₘ 𝟙 e.dual) ≫ ((𝟙 A ⊗ₘ e.ev) ⊗ₘ 𝟙 e.dual) ≫
      (runit A ⊗ₘ 𝟙 e.dual) ≅ e.T ⊗ₘ 𝟙 e.dual :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tensorRightComp (𝟙 A ⊗ₘ e.ev) (runit A) e.dual))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (tensorRightComp (assoc A e.dual A) ((𝟙 A ⊗ₘ e.ev) ≫ runit A) e.dual)) ≪≫
    whiskerLeftIso _ (tensorRightComp (e.coev ⊗ₘ 𝟙 A) (assoc A e.dual A ≫ (𝟙 A ⊗ₘ e.ev) ≫ runit A) e.dual) ≪≫
    tensorRightComp (lunitInv A) ((e.coev ⊗ₘ 𝟙 A) ≫ assoc A e.dual A ≫ (𝟙 A ⊗ₘ e.ev) ≫ runit A) e.dual

/-- **Triangle close** (rung `hsL_C20`): the hand's `k1⁻¹` (the seven `− ⊗ U` factors `N, T_A (five), M` merged into the one
box `(N ⊙ T_A ⊙ M) ⊗ U`) followed by the engine's three-box split `tensorRightComp₃⁻¹` is the inner merge of the five factors
of `T_A` alone (the shape of the hand-stage worker's `hsGen_triangleClose`, stated for a lower shadow datum `e` so that at
`e := lowerDatum d` no unfolding of `lowerDatum` is needed: the statement at `d`'s atoms is definitionally this one). -/
theorem hsAf_triangleClose :
    (ShadowDatum.k1 e e N M).inv ≫ (tensorRightComp₃ N e.T M e.dual).inv =
      (N ⊗ₘ 𝟙 e.dual) ◁
        ((⊗𝟙 : (lunitInv A ⊗ₘ 𝟙 e.dual) ≫ ((e.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 e.dual) ≫ (assoc A e.dual A ⊗ₘ 𝟙 e.dual) ≫
              ((𝟙 A ⊗ₘ e.ev) ⊗ₘ 𝟙 e.dual) ≫ (runit A ⊗ₘ 𝟙 e.dual) ≫ (M ⊗ₘ 𝟙 e.dual) ≅
            ((lunitInv A ⊗ₘ 𝟙 e.dual) ≫ ((e.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 e.dual) ≫ (assoc A e.dual A ⊗ₘ 𝟙 e.dual) ≫
              ((𝟙 A ⊗ₘ e.ev) ⊗ₘ 𝟙 e.dual) ≫ (runit A ⊗ₘ 𝟙 e.dual)) ≫ (M ⊗ₘ 𝟙 e.dual)).hom ≫
          (hsAfMergeT e).hom ▷ (M ⊗ₘ 𝟙 e.dual)) := by
  simp only [ShadowDatum.k1, tensorRightComp₃, hsAfMergeT, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
    Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Category.assoc, Category.comp_id, Category.id_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_comp, comp_whiskerRight,
    id_whiskerRight, whiskerLeft_id]

end HsAfTriangleClose

/-! ### Row C6's generic pieces: the hand's sink cells (C3-C5) against `hsAfSinkD2`, and `pentagonInvPair` as a formal cell. -/

section HsAfSinkHand

variable {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B)

/-- The hand's sink cells of rows C3-C5 (`runitNat`, `rightTwoUnitor`, `k16⁻¹` = `tensorIdLeft⁻¹` then `assocNat`), generic: the
sinks `(U ⊗ E) ⊙ (F ⊗ U_I) ⊙ R_I` to `a ⊙ ((U ⊗ (U ⊗ E)) ⊙ (U ⊗ R)) ⊙ F` (the same pieces as `hsAfSinkD2` in the hand's order,
without the final `tensorLeftComp`). -/
noncomputable def hsAfSinkHand :
    ((𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ≫ (F ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) ≅
      assoc y₁ y₂ R ≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ (𝟙 y₁ ⊗ₘ runit y₂)) ≫ F) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) (runitNat F) ≪⊗≫
    whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) (whiskerRightIso (rightTwoUnitor y₁ y₂) F) ≪⊗≫
    whiskerRightIso (whiskerRightIso (tensorIdLeft y₁ y₂ E).symm (assoc y₁ y₂ (unitObj B)) ≪≫ assocNat (𝟙 y₁) (𝟙 y₂) E)
      ((𝟙 y₁ ⊗ₘ runit y₂) ≫ F) ≪⊗≫ Iso.refl _

/-- The hand's sink cells followed by the dictionary's `tensorLeftComp` are the dictionary piece `hsAfSinkD2`: one interchange
(`rightTwoUnitor` on `R_{y₁⊗y₂}` past `tensorIdLeft⁻¹` on `U ⊗ E`). -/
theorem hsAf_sinkHand_tlc :
    (hsAfSinkHand F E).hom ≫ assoc y₁ y₂ R ◁ ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).hom ▷ F) = (hsAfSinkD2 F E).hom := by
  simp only [hsAfSinkHand, hsAfSinkD2, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
    comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ◁ (runitNat F).hom ⊗≫
        ((𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ◁ (rightTwoUnitor y₁ y₂).hom ≫ (tensorIdLeft y₁ y₂ E).inv ▷ (assoc y₁ y₂ (unitObj B) ≫ (𝟙 y₁ ⊗ₘ runit y₂))) ▷ F ⊗≫
        (assocNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ ((𝟙 y₁ ⊗ₘ runit y₂) ≫ F) ⊗≫
        assoc y₁ y₂ R ◁ ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).hom ▷ F) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ◁ (runitNat F).hom ⊗≫
        ((tensorIdLeft y₁ y₂ E).inv ▷ runit (y₁ ⊗ y₂) ≫ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ E) ◁ (rightTwoUnitor y₁ y₂).hom) ▷ F ⊗≫
        (assocNat (𝟙 y₁) (𝟙 y₂) E).hom ▷ ((𝟙 y₁ ⊗ₘ runit y₂) ≫ F) ⊗≫
        assoc y₁ y₂ R ◁ ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂)).hom ▷ F) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end HsAfSinkHand

section HsAfPent

variable (X Y Z W : B)

open BraidedMonoidalBicategory in
/-- `pentagonInvPair X Y Z W` as a formal bookkeeping cell (`Cell`): the unit `λ⁻¹`, the counit of `a` at `(X, Y ⊗ Z, W)`, the
associator, and under `a•`: `λ⁻¹`, the unit constraint, the counit of `a` at `(X, Y, Z)` under `− ⊗ W`, the tensorator, the
associator and the pentagonator. -/
noncomputable def hsAfPentCell :
    Cell (Word.whiskerL (Obj.atom X) (Word.assoc (Obj.atom Y) (Obj.atom Z) (Obj.atom W)))
      (Word.comp (Word.assocInv (Obj.atom X) (Obj.tensor (Obj.atom Y) (Obj.atom Z)) (Obj.atom W))
        (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom X) (Obj.atom Y) (Obj.atom Z)) (Obj.atom W))
          (Word.comp (Word.assoc (Obj.tensor (Obj.atom X) (Obj.atom Y)) (Obj.atom Z) (Obj.atom W))
            (Word.assoc (Obj.atom X) (Obj.atom Y) (Obj.tensor (Obj.atom Z) (Obj.atom W)))))) :=
  Cell.trans (Cell.symm (Cell.idComp _))
    (Cell.trans (Cell.compR (Cell.symm (Cell.assocCounit (Obj.atom X) (Obj.tensor (Obj.atom Y) (Obj.atom Z)) (Obj.atom W))) _)
      (Cell.trans (Cell.compAssoc _ _ _)
        (Cell.compL (Word.assocInv (Obj.atom X) (Obj.tensor (Obj.atom Y) (Obj.atom Z)) (Obj.atom W))
          (Cell.trans (Cell.symm (Cell.idComp _))
            (Cell.trans (Cell.compR (Cell.symm (Cell.whiskerRId (Obj.tensor (Obj.atom X) (Obj.tensor (Obj.atom Y) (Obj.atom Z))) (Obj.atom W))) _)
              (Cell.trans (Cell.compR (Cell.whiskerR (Cell.symm (Cell.assocCounit (Obj.atom X) (Obj.atom Y) (Obj.atom Z))) (Obj.atom W)) _)
                (Cell.trans (Cell.compR (Cell.symm (Cell.whiskerRComp (Word.assocInv (Obj.atom X) (Obj.atom Y) (Obj.atom Z)) (Word.assoc (Obj.atom X) (Obj.atom Y) (Obj.atom Z)) (Obj.atom W))) _)
                  (Cell.trans (Cell.compAssoc _ _ _)
                    (Cell.compL (Word.whiskerR (Word.assocInv (Obj.atom X) (Obj.atom Y) (Obj.atom Z)) (Obj.atom W))
                      (Cell.pentagon (Obj.atom X) (Obj.atom Y) (Obj.atom Z) (Obj.atom W)))))))))))

open BraidedMonoidalBicategory in
theorem hsAf_pentagonInvPair_eq_cell : pentagonInvPair X Y Z W = (hsAfPentCell X Y Z W).eval := rfl

end HsAfPent

/-! ### `connPent` as a formal bookkeeping cell -/

section HsAfConnPent

open BraidedMonoidalBicategory

variable (X Y₁ Y₂ Z : B)

set_option quotPrecheck false
local notation "oX" => BraidedMonoidalBicategory.Obj.atom X
local notation "oY₁" => BraidedMonoidalBicategory.Obj.atom Y₁
local notation "oY₂" => BraidedMonoidalBicategory.Obj.atom Y₂
local notation "oZ" => BraidedMonoidalBicategory.Obj.atom Z
local notation "oY" => BraidedMonoidalBicategory.Obj.tensor (BraidedMonoidalBicategory.Obj.atom Y₁) (BraidedMonoidalBicategory.Obj.atom Y₂)
local notation "oYZ" => BraidedMonoidalBicategory.Obj.tensor (BraidedMonoidalBicategory.Obj.atom Y₂) (BraidedMonoidalBicategory.Obj.atom Z)
local notation "oXY" => BraidedMonoidalBicategory.Obj.tensor (BraidedMonoidalBicategory.Obj.atom X) (BraidedMonoidalBicategory.Obj.atom Y₁)
local notation "wA" => BraidedMonoidalBicategory.Word.assocInv oX oY₁ oYZ
local notation "wS1" => BraidedMonoidalBicategory.Word.assocInv oXY oY₂ oZ
local notation "wAw" => BraidedMonoidalBicategory.Word.whiskerR (BraidedMonoidalBicategory.Word.assoc oX oY₁ oY₂) oZ
local notation "wAs" => BraidedMonoidalBicategory.Word.assoc oX oY oZ
local notation "wAsI" => BraidedMonoidalBicategory.Word.assocInv oX oY oZ
local notation "wPa" => BraidedMonoidalBicategory.Word.whiskerL oX (BraidedMonoidalBicategory.Word.assoc oY₁ oY₂ oZ)
local notation "wP" => BraidedMonoidalBicategory.Word.whiskerL oX (BraidedMonoidalBicategory.Word.assocInv oY₁ oY₂ oZ)
local notation "wAs2" => BraidedMonoidalBicategory.Word.assoc oXY oY₂ oZ
local notation "wA'" => BraidedMonoidalBicategory.Word.assoc oX oY₁ oYZ

/-- The source word of `connPent`/`hsGenAcrossPent`: `a•_{X,Y₁,Y₂⊗Z} ⊙ a•_{X⊗Y₁,Y₂,Z} ⊙ (a_{X,Y₁,Y₂} ⊗ U_Z)`. -/
abbrev hsAfCPSrc : Word (Obj.tensor oX (Obj.tensor oY₁ oYZ)) (Obj.tensor (Obj.tensor oX oY) oZ) :=
  Word.comp wA (Word.comp wS1 wAw)

/-- The target word: `(U_X ⊗ a•_{Y₁,Y₂,Z}) ⊙ a•_{X,Y₁⊗Y₂,Z}`. -/
abbrev hsAfCPTgt : Word (Obj.tensor oX (Obj.tensor oY₁ oYZ)) (Obj.tensor (Obj.tensor oX oY) oZ) :=
  Word.comp wP wAsI

/-- `connPent` (OpeningCells) as a formal bookkeeping cell: the unit of `a` at `(X, Y₁⊗Y₂, Z)`, the unit of `U_X ⊗ a_{Y₁,Y₂,Z}`
(`whiskerLeftEquivUnit`, i.e. the unit constraint, `U_X ⊗ η` and the tensorator), the pentagonator, and the counits of `a` at
`(X⊗Y₁, Y₂, Z)` and `(X, Y₁, Y₂⊗Z)`, with the associativity and unit cells of `⊙` between them. -/
noncomputable def hsAfConnPentCell : Cell (hsAfCPSrc X Y₁ Y₂ Z) (hsAfCPTgt X Y₁ Y₂ Z) :=
  Cell.trans (Cell.symm (Cell.compId (hsAfCPSrc X Y₁ Y₂ Z)))
  (Cell.trans (Cell.compL (hsAfCPSrc X Y₁ Y₂ Z) (Cell.assocUnit oX oY oZ))
  (Cell.trans (Cell.symm (Cell.compAssoc (hsAfCPSrc X Y₁ Y₂ Z) wAs wAsI))
  (Cell.trans (Cell.compL (Word.comp (hsAfCPSrc X Y₁ Y₂ Z) wAs) (Cell.symm (Cell.idComp wAsI)))
  (Cell.trans (Cell.compL (Word.comp (hsAfCPSrc X Y₁ Y₂ Z) wAs) (Cell.compR
      (Cell.trans (Cell.symm (Cell.whiskerLId oX (Obj.tensor oY oZ)))
        (Cell.trans (Cell.whiskerL oX (Cell.assocUnit oY₁ oY₂ oZ))
          (Cell.symm (Cell.whiskerLComp oX (Word.assoc oY₁ oY₂ oZ) (Word.assocInv oY₁ oY₂ oZ))))) wAsI))
  (Cell.trans (Cell.compR (Cell.compAssoc wA (Word.comp wS1 wAw) wAs) (Word.comp (Word.comp wPa wP) wAsI))
  (Cell.trans (Cell.compR (Cell.compL wA (Cell.compAssoc wS1 wAw wAs)) (Word.comp (Word.comp wPa wP) wAsI))
  (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc wA wS1 (Word.comp wAw wAs))) (Word.comp (Word.comp wPa wP) wAsI))
  (Cell.trans (Cell.compAssoc (Word.comp wA wS1) (Word.comp wAw wAs) (Word.comp (Word.comp wPa wP) wAsI))
  (Cell.trans (Cell.compL (Word.comp wA wS1) (Cell.compAssoc wAw wAs (Word.comp (Word.comp wPa wP) wAsI)))
  (Cell.trans (Cell.compL (Word.comp wA wS1) (Cell.compL wAw (Cell.compL wAs (Cell.compAssoc wPa wP wAsI))))
  (Cell.trans (Cell.compL (Word.comp wA wS1) (Cell.compL wAw (Cell.symm (Cell.compAssoc wAs wPa (Word.comp wP wAsI)))))
  (Cell.trans (Cell.compL (Word.comp wA wS1) (Cell.symm (Cell.compAssoc wAw (Word.comp wAs wPa) (Word.comp wP wAsI))))
  (Cell.trans (Cell.compL (Word.comp wA wS1) (Cell.compR (Cell.pentagon oX oY₁ oY₂ oZ) (Word.comp wP wAsI)))
  (Cell.trans (Cell.compAssoc wA wS1 (Word.comp (Word.comp wAs2 wA') (Word.comp wP wAsI)))
  (Cell.trans (Cell.compL wA (Cell.symm (Cell.compAssoc wS1 (Word.comp wAs2 wA') (Word.comp wP wAsI))))
  (Cell.trans (Cell.compL wA (Cell.compR (Cell.symm (Cell.compAssoc wS1 wAs2 wA')) (Word.comp wP wAsI)))
  (Cell.trans (Cell.compL wA (Cell.compAssoc (Word.comp wS1 wAs2) wA' (Word.comp wP wAsI)))
  (Cell.trans (Cell.compL wA (Cell.compR (Cell.assocCounit oXY oY₂ oZ) (Word.comp wA' (Word.comp wP wAsI))))
  (Cell.trans (Cell.compL wA (Cell.idComp (Word.comp wA' (Word.comp wP wAsI))))
  (Cell.trans (Cell.symm (Cell.compAssoc wA wA' (Word.comp wP wAsI)))
  (Cell.trans (Cell.compR (Cell.assocCounit oX oY₁ oYZ) (Word.comp wP wAsI))
  (Cell.idComp (hsAfCPTgt X Y₁ Y₂ Z)))))))))))))))))))))))


/-- `hsAfConnPentCell` evaluated, typed in the 1-cells of `B`. -/
noncomputable def hsAfConnPentG :
    assocInv X Y₁ (Y₂ ⊗ Z) ≫ assocInv (X ⊗ Y₁) Y₂ Z ≫ (assoc X Y₁ Y₂ ⊗ₘ 𝟙 Z) ≅ (𝟙 X ⊗ₘ assocInv Y₁ Y₂ Z) ≫ assocInv X (Y₁ ⊗ Y₂) Z :=
  (hsAfConnPentCell X Y₁ Y₂ Z).eval

local notation "aA" => assocInv X Y₁ (Y₂ ⊗ Z)
local notation "s1" => assocInv (X ⊗ Y₁) Y₂ Z
local notation "aw" => (assoc X Y₁ Y₂ ⊗ₘ 𝟙 Z)
local notation "as" => assoc X (Y₁ ⊗ Y₂) Z
local notation "asI" => assocInv X (Y₁ ⊗ Y₂) Z
local notation "pa" => (𝟙 X ⊗ₘ assoc Y₁ Y₂ Z)
local notation "pp" => (𝟙 X ⊗ₘ assocInv Y₁ Y₂ Z)
local notation "as2" => assoc (X ⊗ Y₁) Y₂ Z
local notation "a'" => assoc X Y₁ (Y₂ ⊗ Z)
local notation "WW" => (aA ≫ (s1 ≫ aw))

/-- The 2-cell of `hsAfConnPentG`, written out (the evaluation of the formal cell, by definition). -/
theorem hsAfConnPentG_hom :
    (hsAfConnPentG X Y₁ Y₂ Z).hom =
      (ρ_ WW).inv ≫
      WW ◁ (assocUnit X (Y₁ ⊗ Y₂) Z).hom ≫
      (α_ WW as asI).inv ≫
      (WW ≫ as) ◁ (λ_ asI).inv ≫
      (WW ≫ as) ◁ ((((tensorFun B).mapId (X, (Y₁ ⊗ Y₂) ⊗ Z)).inv ≫
          (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (assocUnit Y₁ Y₂ Z))).hom ≫
            (tensorLeftComp X (assoc Y₁ Y₂ Z) (assocInv Y₁ Y₂ Z)).inv)) ▷ asI) ≫
      (α_ aA (s1 ≫ aw) as).hom ▷ ((pa ≫ pp) ≫ asI) ≫
      (aA ◁ (α_ s1 aw as).hom) ▷ ((pa ≫ pp) ≫ asI) ≫
      (α_ aA s1 (aw ≫ as)).inv ▷ ((pa ≫ pp) ≫ asI) ≫
      (α_ (aA ≫ s1) (aw ≫ as) ((pa ≫ pp) ≫ asI)).hom ≫
      (aA ≫ s1) ◁ (α_ aw as ((pa ≫ pp) ≫ asI)).hom ≫
      (aA ≫ s1) ◁ (aw ◁ (as ◁ (α_ pa pp asI).hom)) ≫
      (aA ≫ s1) ◁ (aw ◁ (α_ as pa (pp ≫ asI)).inv) ≫
      (aA ≫ s1) ◁ (α_ aw (as ≫ pa) (pp ≫ asI)).inv ≫
      (aA ≫ s1) ◁ ((pentagonator X Y₁ Y₂ Z).hom ▷ (pp ≫ asI)) ≫
      (α_ aA s1 ((as2 ≫ a') ≫ (pp ≫ asI))).hom ≫
      aA ◁ (α_ s1 (as2 ≫ a') (pp ≫ asI)).inv ≫
      aA ◁ ((α_ s1 as2 a').inv ▷ (pp ≫ asI)) ≫
      aA ◁ (α_ (s1 ≫ as2) a' (pp ≫ asI)).hom ≫
      aA ◁ ((assocCounit (X ⊗ Y₁) Y₂ Z).hom ▷ (a' ≫ (pp ≫ asI))) ≫
      aA ◁ (λ_ (a' ≫ (pp ≫ asI))).hom ≫
      (α_ aA a' (pp ≫ asI)).inv ≫
      (assocCounit X Y₁ (Y₂ ⊗ Z)).hom ▷ (pp ≫ asI) ≫
      (λ_ (pp ≫ asI)).hom := rfl

end HsAfConnPent

end

end TwoDualizableData

end Cattrace
