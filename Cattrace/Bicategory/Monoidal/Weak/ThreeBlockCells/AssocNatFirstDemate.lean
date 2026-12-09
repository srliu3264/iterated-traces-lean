import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# The first-slot demate of `a`'s pseudonaturality: the square at `a•_{X,Y,Z}` is the mate of the square at `a_{X,Y,Z}`

Toolkit module for `lem_three_block_openings_eval_link_post_assoc_k2b` ((K2b)'s C3, MS): the bottom carries `(assocNatFirst (assocInv X Y Z) W V).inv`
— `a`'s pseudonaturality AT the 1-cell `a•_{X,Y,Z}` in the first slot, with `tensorIdRight` folded in (`assocNatFirst`, PentagonInvPairNatural) —
while the associahedron's face `f4` is `(assocNatFirst (assoc X Y Z) W V).hom`. `assocNat_assocInv_first_demate` reads the former as the mate of the
latter: the counit of `(a ⊗ U_W) ⊗ U_V ⊣ (a• ⊗ U_W) ⊗ U_V` (the nested `whiskerRightEquivCounit`) inverted in front, `f4` under
`((a• ⊗ U_W) ⊗ U_V) ◁ (− ▷ (a• ⊗ U_{W⊗V}))`, and the unit of `a ⊗ U_{W⊗V} ⊣ a• ⊗ U_{W⊗V}` (`whiskerRightEquivUnit`) inverted behind; `⊗≫` glue.
Statement verbatim from MS's `lean/.sandbox/G3/k2b_MS/DEMATE.md` (8ef9b313). The first-slot twin of the landed `assocNat_lunitInv_demate`
(SlotUnitForms/UnitMates), with `(L_u, L•_u, lunitUnit u)` replaced by `(a_{X,Y,Z}, a•_{X,Y,Z}, assocUnit/assocCounit X Y Z)`.
BRICKS: `assocNat_assocInv_first_demate` — the a•-form of `a`'s naturality in the first slot as the mate of the a-form —
AssocNatFirstDemate (MF) — (K2b) C3 (MS).
Binder `MonoidalBicategoryWeak`; namespace `Cattrace.MonoidalBicategory`. No cast, no `sorry` (in the delivered version).
G3 hand MF under the text protocol for G2, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (bookkeeping 1) The nested whiskered counit `c₁ : ((a• ⊗ U_W) ⊗ U_V) ⊙ ((a ⊗ U_W) ⊗ U_V) ⟶ 𝟙` against the tensorator junk of
`assocNat_comp` at `(a• ⊙ a, U_W ⊙ U_W, U_V ⊙ U_V)`, the counit `ε_a` with the unitors of `U_W ⊙ U_W`, `U_V ⊙ U_V`, and the unit nest
`unitRightNest` (the `a` twin of UnitMates' `whiskerRightEquivUnit_twice_eq`). -/
private theorem nestedCounit_eq (X Y Z W V : B) :
    ((tensorFun B).mapComp ((assocInv X Y Z ⊗ₘ 𝟙 W) ×ₘ 𝟙 V) ((assoc X Y Z ⊗ₘ 𝟙 W) ×ₘ 𝟙 V)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (assocInv X Y Z ×ₘ 𝟙 W) (assoc X Y Z ×ₘ 𝟙 W))
          (Iso.refl (𝟙 V ≫ 𝟙 V)))).inv ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ (λ_ (𝟙 W)).hom) ×ₘ (λ_ (𝟙 V)).hom) ≫
        (unitRightNest (X ⊗ (Y ⊗ Z)) W V).hom =
      (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).hom := by
  simp only [whiskerRightEquivCounit, tensorRightComp, unitRightNest, tensorIdLeft, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  have e1 : (𝟙 (assocInv X Y Z ≫ assoc X Y Z) ×ₘ (λ_ (𝟙 W)).hom) ≫ ((assocCounit X Y Z).hom ×ₘ 𝟙 (𝟙 W)) =
      (assocCounit X Y Z).hom ×ₘ (λ_ (𝟙 W)).hom := Prod.ext (Category.id_comp _) (Category.comp_id _)
  rw [e1]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- (bookkeeping 2) The counit of `a ⊗ U_{W⊗V} ⊣ a• ⊗ U_{W⊗V}` behind the unit constraints `tensorIdRight` against the right
tensorator junk of `assocNat_comp` and the unit nest `unitLeftNest` (the `a` twin of UnitMates' `whiskerRightEquivUnit_tensorIdRight_eq`). -/
private theorem counitTensorIdRight_eq (X Y Z W V : B) :
    ((tensorFun B).mapComp (assocInv X Y Z ×ₘ (𝟙 W ⊗ₘ 𝟙 V)) (assoc X Y Z ×ₘ (𝟙 W ⊗ₘ 𝟙 V))).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv X Y Z ≫ assoc X Y Z))
          ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 V) (𝟙 W ×ₘ 𝟙 V)))).inv ≫
        (tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ (λ_ (𝟙 V)).hom)) ≫
        (unitLeftNest (X ⊗ (Y ⊗ Z)) W V).hom =
      (tensorIdRight (assocInv X Y Z) W V).hom ▷ (assoc X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V)) ≫
        (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (tensorIdRight (assoc X Y Z) W V).hom ≫
        (whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).hom := by
  simp only [whiskerRightEquivCounit, tensorRightComp, unitLeftNest, tensorIdRight, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  -- the two unit-constraint whiskers through the composition constraint of `⊗`
  have n1 : (tensorFun B).map₂ (𝟙 (assocInv X Y Z) ×ₘ ((tensorFun B).mapId (W, V)).hom) ▷ (assoc X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V)) =
      ((tensorFun B).mapComp (assocInv X Y Z ×ₘ (𝟙 W ⊗ₘ 𝟙 V)) (assoc X Y Z ×ₘ (𝟙 W ⊗ₘ 𝟙 V))).inv ≫
        (tensorFun B).map₂ ((𝟙 (assocInv X Y Z) ×ₘ ((tensorFun B).mapId (W, V)).hom) ▷ (assoc X Y Z ×ₘ (𝟙 W ⊗ₘ 𝟙 V))) ≫
        ((tensorFun B).mapComp (assocInv X Y Z ×ₘ 𝟙 (W ⊗ V)) (assoc X Y Z ×ₘ (𝟙 W ⊗ₘ 𝟙 V))).hom := by
    rw [(tensorFun B).map₂_whisker_right]; simp
  have n2 : (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (tensorFun B).map₂ (𝟙 (assoc X Y Z) ×ₘ ((tensorFun B).mapId (W, V)).hom) =
      ((tensorFun B).mapComp (assocInv X Y Z ×ₘ 𝟙 (W ⊗ V)) (assoc X Y Z ×ₘ (𝟙 W ⊗ₘ 𝟙 V))).inv ≫
        (tensorFun B).map₂ ((assocInv X Y Z ×ₘ 𝟙 (W ⊗ V)) ◁ (𝟙 (assoc X Y Z) ×ₘ ((tensorFun B).mapId (W, V)).hom)) ≫
        ((tensorFun B).mapComp (assocInv X Y Z ×ₘ 𝟙 (W ⊗ V)) (assoc X Y Z ×ₘ 𝟙 (W ⊗ V))).hom := by
    rw [(tensorFun B).map₂_whisker_left]; simp
  rw [n1, n2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · -- first component: `ε_a` with identities
    show 𝟙 (assocInv X Y Z ≫ assoc X Y Z) ≫ (assocCounit X Y Z).hom ≫ 𝟙 (𝟙 (X ⊗ (Y ⊗ Z))) =
      𝟙 (assocInv X Y Z) ▷ assoc X Y Z ≫ assocInv X Y Z ◁ 𝟙 (assoc X Y Z) ≫ 𝟙 (assocInv X Y Z ≫ assoc X Y Z) ≫
        (assocCounit X Y Z).hom
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]
    erw [Category.comp_id]
  · -- second component: the unit axiom of `⊗` at `(U_W, U_V)` and the naturality of `λ`
    show ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 V) (𝟙 W ×ₘ 𝟙 V)).inv ≫
        (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ (λ_ (𝟙 V)).hom) ≫ ((tensorFun B).mapId (W, V)).hom =
      ((tensorFun B).mapId (W, V)).hom ▷ (𝟙 W ⊗ₘ 𝟙 V) ≫ 𝟙 (W ⊗ V) ◁ ((tensorFun B).mapId (W, V)).hom ≫
        (λ_ (𝟙 (W ⊗ V))).hom ≫ 𝟙 (𝟙 (W ⊗ V))
    rw [show ((λ_ (𝟙 W)).hom ×ₘ (λ_ (𝟙 V)).hom) = (λ_ (𝟙 W ×ₘ 𝟙 V)).hom from rfl, (tensorFun B).map₂_left_unitor]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    rw [leftUnitor_naturality_assoc]
    simp

/-- **The first-slot demate of `a`'s pseudonaturality.** `(assocNatFirst (assocInv X Y Z) W V).inv` — the a•-form the bottom route carries — is
the mate of the a-form `(assocNatFirst (assoc X Y Z) W V).hom` (the associahedron's face `f4`): the counit of `(a ⊗ U_W) ⊗ U_V ⊣ (a• ⊗ U_W) ⊗ U_V`
(`whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V`) inverted in front, `f4` whiskered into
`((a• ⊗ U_W) ⊗ U_V) ◁ (− ▷ (a• ⊗ U_{W⊗V}))`, the unit of `a ⊗ U_{W⊗V} ⊣ a• ⊗ U_{W⊗V}` (`whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)`)
inverted behind. Statement verbatim from MS's DEMATE.md. -/
theorem assocNat_assocInv_first_demate (X Y Z W V : B) :
    (assocNatFirst (assocInv X Y Z) W V).inv =
      𝟙 (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫
        (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷
          (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫
        ((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ ((assocNatFirst (assoc X Y Z) W V).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫
        (((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ assoc ((X ⊗ Y) ⊗ Z) W V) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv ⊗≫
        𝟙 (((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ assoc ((X ⊗ Y) ⊗ Z) W V) := by
  -- (1) the pseudonaturality of `a` at the composite `(a• ⊙ a, U_W ⊙ U_W, U_V ⊙ U_V)` is natural in the counit `ε_a` and the unitors
  have hnat : (tensorFun B).map₂ ((tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ (λ_ (𝟙 W)).hom) ×ₘ (λ_ (𝟙 V)).hom) ▷
        assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocNat (𝟙 (X ⊗ (Y ⊗ Z))) (𝟙 W) (𝟙 V)).hom =
      (assocNat (assocInv X Y Z ≫ assoc X Y Z) (𝟙 W ≫ 𝟙 W) (𝟙 V ≫ 𝟙 V)).hom ≫
        assoc (X ⊗ (Y ⊗ Z)) W V ◁
          (tensorFun B).map₂ ((assocCounit X Y Z).hom ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ (λ_ (𝟙 V)).hom)) :=
    (assocEquiv B).hom.naturality_naturality (a := (X ⊗ (Y ⊗ Z), W, V)) (b := (X ⊗ (Y ⊗ Z), W, V))
      (f := (assocInv X Y Z ≫ assoc X Y Z) ×ₘ ((𝟙 W ≫ 𝟙 W) ×ₘ (𝟙 V ≫ 𝟙 V))) (g := 𝟙 (X ⊗ (Y ⊗ Z)) ×ₘ (𝟙 W ×ₘ 𝟙 V))
      ((assocCounit X Y Z).hom ×ₘ ((λ_ (𝟙 W)).hom ×ₘ (λ_ (𝟙 V)).hom))
  rw [BraidedMonoidalBicategory.assocNat_comp, assocNat_id_id_id_conj] at hnat
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hnat
  -- (2) the two (co)units read off: `c₁ ▷ A' ≫ λ ≫ ρ⁻¹ = squarePaste φ ψ ≫ A' ◁ (tIR• ▷ _ ≫ _ ◁ tIR ≫ c₂)`
  have key : (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).hom ▷ assoc (X ⊗ (Y ⊗ Z)) W V ≫
        (λ_ (assoc (X ⊗ (Y ⊗ Z)) W V)).hom ≫ (ρ_ (assoc (X ⊗ (Y ⊗ Z)) W V)).inv =
      (squarePaste (assocNat (assocInv X Y Z) (𝟙 W) (𝟙 V)) (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V))).hom ≫
        assoc (X ⊗ (Y ⊗ Z)) W V ◁
          ((tensorIdRight (assocInv X Y Z) W V).hom ▷ (assoc X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V)) ≫
            (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (tensorIdRight (assoc X Y Z) W V).hom ≫
            (whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).hom) := by
    rw [← nestedCounit_eq, ← counitTensorIdRight_eq]
    rw [← cancel_epi ((((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (assocInv X Y Z ×ₘ 𝟙 W) (assoc X Y Z ×ₘ 𝟙 W))
          (Iso.refl (𝟙 V ≫ 𝟙 V)))).hom ≫
        ((tensorFun B).mapComp ((assocInv X Y Z ⊗ₘ 𝟙 W) ×ₘ 𝟙 V) ((assoc X Y Z ⊗ₘ 𝟙 W) ×ₘ 𝟙 V)).hom) ▷ assoc (X ⊗ (Y ⊗ Z)) W V),
      ← cancel_mono (assoc (X ⊗ (Y ⊗ Z)) W V ◁ (unitLeftNest (X ⊗ (Y ⊗ Z)) W V).inv)]
    simp only [squarePaste_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv, Category.comp_id]
    exact hnat
  -- (3) `squarePaste φ ψ` solved for, with the inverse cells behind
  have key' : (squarePaste (assocNat (assocInv X Y Z) (𝟙 W) (𝟙 V)) (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V))).hom =
      (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).hom ▷ assoc (X ⊗ (Y ⊗ Z)) W V ≫
        (λ_ (assoc (X ⊗ (Y ⊗ Z)) W V)).hom ≫ (ρ_ (assoc (X ⊗ (Y ⊗ Z)) W V)).inv ≫
        assoc (X ⊗ (Y ⊗ Z)) W V ◁
          ((whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).inv ≫
            (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫
            (tensorIdRight (assocInv X Y Z) W V).inv ▷ (assoc X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V))) := by
    rw [← cancel_mono (assoc (X ⊗ (Y ⊗ Z)) W V ◁
      ((tensorIdRight (assocInv X Y Z) W V).hom ▷ (assoc X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V)) ≫
        (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (tensorIdRight (assoc X Y Z) W V).hom ≫
        (whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).hom)), ← key]
    simp only [Category.assoc, ← whiskerLeft_comp, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  -- (4) the right triangle of `a ⊗ U_{W⊗V} ⊣ a• ⊗ U_{W⊗V}` inverted: `c₂⁻¹ ▷ R₂ ≫ α ≫ R₂ ◁ u₂⁻¹ = λ ≫ ρ⁻¹`
  have tri : (whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫
        (α_ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) (assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))).hom ≫
        (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv =
      (λ_ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))).hom ≫ (ρ_ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))).inv := by
    rw [← cancel_epi ((assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).hom ≫
      (α_ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) (assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))).inv ≫
      (whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)))]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv]
    rw [whiskerRightEquiv_assocUnit_assocCounit_right_assoc]
    simp
  -- (5) the assembly: both sides against `g4.hom`
  rw [← cancel_mono (assocNatFirst (assocInv X Y Z) W V).hom, Iso.inv_hom_id]
  symm
  simp only [assocNatFirst, Iso.trans_hom, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷
          (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫
        (((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom) ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ⊗≫
        ((((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ assoc ((X ⊗ Y) ⊗ Z) W V) ◁
            ((tensorIdRight (assoc X Y Z) W V).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫
              (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv) ≫
          (assocNat (assocInv X Y Z) (𝟙 W) (𝟙 V)).hom ▷ 𝟙 _) ⊗≫
        assoc (X ⊗ (Y ⊗ Z)) W V ◁ (tensorIdRight (assocInv X Y Z) W V).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷
          (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫
        (((assocInv X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).hom) ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ⊗≫
        ((assocNat (assocInv X Y Z) (𝟙 W) (𝟙 V)).hom ▷ ((assoc X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V)) ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ≫
          (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V))) ◁
            ((tensorIdRight (assoc X Y Z) W V).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫
              (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv)) ⊗≫
        assoc (X ⊗ (Y ⊗ Z)) W V ◁ (tensorIdRight (assocInv X Y Z) W V).hom := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ▷
          (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫
        (squarePaste (assocNat (assocInv X Y Z) (𝟙 W) (𝟙 V)) (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V))).hom ▷
          (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ⊗≫
        (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V))) ◁
          ((tensorIdRight (assoc X Y Z) W V).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫
            (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv) ⊗≫
        assoc (X ⊗ (Y ⊗ Z)) W V ◁ (tensorIdRight (assocInv X Y Z) W V).hom := by
        rw [squarePaste_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).inv ≫
          (whiskerRightEquivCounit (whiskerRightEquivCounit (assocCounit X Y Z) W) V).hom) ▷
          (assoc (X ⊗ (Y ⊗ Z)) W V ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ⊗≫
        assoc (X ⊗ (Y ⊗ Z)) W V ◁
          (((whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).inv ≫
              (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫
              (tensorIdRight (assocInv X Y Z) W V).inv ▷ (assoc X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V))) ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫
            (α_ _ _ _).hom ≫
            (assocInv X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V)) ◁
              ((tensorIdRight (assoc X Y Z) W V).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫
                (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv) ≫
            (ρ_ (assocInv X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V))).hom ≫ (tensorIdRight (assocInv X Y Z) W V).hom) := by
        rw [key']
        bicategory
    _ = 𝟙 _ ⊗≫ assoc (X ⊗ (Y ⊗ Z)) W V ◁
          ((whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ⊗≫
            ((assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (tensorIdRight (assoc X Y Z) W V).inv) ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ⊗≫
            ((tensorIdRight (assocInv X Y Z) W V).inv ▷ ((assoc X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V)) ≫ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ≫
              (assocInv X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V)) ◁
                ((tensorIdRight (assoc X Y Z) W V).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫
                  (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv)) ⊗≫
            ((ρ_ (assocInv X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V))).hom ≫ (tensorIdRight (assocInv X Y Z) W V).hom)) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc (X ⊗ (Y ⊗ Z)) W V ◁
          ((whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ⊗≫
            ((assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (tensorIdRight (assoc X Y Z) W V).inv) ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ⊗≫
            ((assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁
                ((tensorIdRight (assoc X Y Z) W V).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫
                  (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv) ≫
              (tensorIdRight (assocInv X Y Z) W V).inv ▷ 𝟙 _) ⊗≫
            ((ρ_ (assocInv X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V))).hom ≫ (tensorIdRight (assocInv X Y Z) W V).hom)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ assoc (X ⊗ (Y ⊗ Z)) W V ◁
          ((whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ⊗≫
            (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁
              (((tensorIdRight (assoc X Y Z) W V).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫
                  (tensorIdRight (assoc X Y Z) W V).hom ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))) ≫
                (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv) ⊗≫
            ((tensorIdRight (assocInv X Y Z) W V).inv ▷ 𝟙 _ ≫ (ρ_ (assocInv X Y Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 V))).hom ≫
              (tensorIdRight (assocInv X Y Z) W V).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc (X ⊗ (Y ⊗ Z)) W V ◁
          ((whiskerRightEquivCounit (assocCounit X Y Z) (W ⊗ V)).inv ▷ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫
            (α_ (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) (assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V))).hom ≫
            (assocInv X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ◁ (whiskerRightEquivUnit (assocUnit X Y Z) (W ⊗ V)).inv) ⊗≫ 𝟙 _ := by
        rw [inv_hom_whiskerRight, Category.id_comp, rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
        bicategory
    _ = 𝟙 _ := by
        rw [tri]
        bicategory

end Cattrace.MonoidalBicategory
