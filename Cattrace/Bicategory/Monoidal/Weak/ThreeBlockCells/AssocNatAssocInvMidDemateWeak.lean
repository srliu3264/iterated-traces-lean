import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocNatMidDemateWeakBookkeeping
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.VerticalMate

/-!
# The a-naturality at `a•_{Y,Z,W}` in the middle slot is the mate of the a-naturality at `a_{Y,Z,W}` (weak class)

DAG node `lem_assocnat_mid_demate_weak`, a generic brick of the weak demate kit for G2's residue (O), region R4b (step (7) of G1 hand RB's
plan; the tail's letter `rebracketPostB`'s 5th cell is `assocNat (𝟙 (v ⊗ r)) (assocInv q p t) (𝟙 s)`). The two pseudonaturality 2-cells of the
associator `a` at the 1-cells `(U_X, a_{Y,Z,W}, U_V)` and `(U_X, a•_{Y,Z,W}, U_V)` of `B × B × B`,
`n := assocNat (𝟙 X) (assoc Y Z W) (𝟙 V) : E ⊙ a_{X,Y⊗(Z⊗W),V} ≅ a_{X,(Y⊗Z)⊗W,V} ⊙ F` and
`m := assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V) : E' ⊙ a_{X,(Y⊗Z)⊗W,V} ≅ a_{X,Y⊗(Z⊗W),V} ⊙ F'`, with the letters `E = (U_X ⊗ a) ⊗ U_V`,
`E' = (U_X ⊗ a•) ⊗ U_V`, `F = U_X ⊗ (a ⊗ U_V)`, `F' = U_X ⊗ (a• ⊗ U_V)`: `m` is the **vertical mate** of `n` along the whiskered adjoint
equivalences `E ⊣ E'` (counit `whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V`) and `F ⊣ F'` (unit
`whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)`) — Stay's "reversing an edge" applied to the two moving letters of the
square at once; the general principle is that the naturality of a pseudonatural transformation at the adjoint inverse of a 1-cell is the mate
of its naturality at the 1-cell (`BraidNatMate.braidNat_inv_eq_vmate` for the braiding, here for `a` in the middle slot).

Three forms: `assocNat_assocInv_mid_counit_paste` (the pasting of the two squares closed by the two counits — the `key'` of the landed
`assocNat_mid_demate_weak`, made public), `assocNat_assocInv_mid_eq_vmate` (the `vmate` form, the library's normal form of a mate) and
`assocNat_assocInv_mid_demate_weak` (RB's variation form `varSrcLast … (α_ ≪≫ varTgtFirst … n.symm)`, term for term the `vmate`; RB's
proposal had `(α_ _ _ _).symm` there, which does not typecheck — the associator runs forward, `(E' ⊙ a) ⊙ F ≅ E' ⊙ (a ⊙ F)`).

Why the landed lemmas do not serve: `assocNat_assocInv_mid_demate` (SlotUnitForms/SinkRegroupTensorNest) is over the strong class
`[MonoidalBicategory B]` and spelled with `tlWhisk`/`trWhisk` collapse atoms; `assocNat_mid_demate_weak` (AssocNatMidDemateWeak) relates the
a•-naturality `assocInvNat (𝟙 X) (assocInv Y Z W) (𝟙 V)` to `n`, not `m`. Proof: the pseudonaturality of `a` at the composite
`(U_X ⊙ U_X, a• ⊙ a, U_V ⊙ U_V)` is natural in `(λ, ε^a, λ)` (`naturality_naturality`, `assocNat_comp`, `assocNat_id_id_id_conj`); the
tensorator junk reads off as the two whiskered counits (`AssocNatMidDemateWeakBookkeeping`); the uniqueness of mates
(`eq_vmate_of_whiskerRight`, with the right triangle of `F ⊣ F'`) turns the counit paste into the `vmate` equation.

Binder `[MonoidalBicategoryWeak B]`, as the landed weak demate bricks (the statements themselves hold under `MonoidalBicategoryStruct`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The counit paste**: the pasting (`squarePaste`) of the a-naturality squares at `(U_X, a•_{Y,Z,W}, U_V)` and `(U_X, a_{Y,Z,W}, U_V)` is
the counit of `E ⊣ E'` on the left closed against the counit of `F ⊣ F'` on the right:
`squarePaste m n = (ε_E ▷ a) ; l° ; r°⁻¹ ; (a ◁ ε_F⁻¹)` as 2-cells `(E' ⊙ E) ⊙ a_{X,Y⊗(Z⊗W),V} ⇒ a_{X,Y⊗(Z⊗W),V} ⊙ (F' ⊙ F)`. The `key'` of the
landed `assocNat_mid_demate_weak` (MF, G3), stated publicly: the pseudonaturality of `a` at the composite `(U ⊙ U, a• ⊙ a, U ⊙ U)` natural in
`(λ, ε^a, λ)`, the tensorator junk read as the whiskered counits (`midDemate_nestedCounit_eq`, `midDemate_leftNestedCounit_eq`). -/
theorem assocNat_assocInv_mid_counit_paste (X Y Z W V : B) :
    (squarePaste (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)) (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V))).hom =
      (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V) ≫
        (λ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).hom ≫ (ρ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).inv ≫
        (assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv := by
  -- (1) the pseudonaturality of `a` at the composite `(U_X ⊙ U_X, a• ⊙ a, U_V ⊙ U_V)` is natural in `(λ, ε_a, λ)`
  have hnat : (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (assocCounit Y Z W).hom) ×ₘ (λ_ (𝟙 V)).hom) ▷
        (assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (assocNat (𝟙 X) (𝟙 (Y ⊗ (Z ⊗ W))) (𝟙 V)).hom =
      (assocNat (𝟙 X ≫ 𝟙 X) (assocInv Y Z W ≫ assoc Y Z W) (𝟙 V ≫ 𝟙 V)).hom ≫
        (assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (tensorFun B).map₂ ((assocCounit Y Z W).hom ×ₘ (λ_ (𝟙 V)).hom)) :=
    (assocEquiv B).hom.naturality_naturality (a := (X, Y ⊗ (Z ⊗ W), V)) (b := (X, Y ⊗ (Z ⊗ W), V))
      (f := (𝟙 X ≫ 𝟙 X) ×ₘ ((assocInv Y Z W ≫ assoc Y Z W) ×ₘ (𝟙 V ≫ 𝟙 V))) (g := 𝟙 X ×ₘ (𝟙 (Y ⊗ (Z ⊗ W)) ×ₘ 𝟙 V))
      ((λ_ (𝟙 X)).hom ×ₘ ((assocCounit Y Z W).hom ×ₘ (λ_ (𝟙 V)).hom))
  rw [BraidedMonoidalBicategory.assocNat_comp, assocNat_id_id_id_conj] at hnat
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hnat
  -- (2) the two whiskered counits read off (bookkeeping, AssocNatMidDemateWeakBookkeeping)
  have key : (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (λ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).hom ≫ (ρ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).inv =
      (squarePaste (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)) (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V))).hom ≫ (assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).hom := by
    rw [← midDemate_nestedCounit_eq, ← midDemate_leftNestedCounit_eq]
    rw [← cancel_epi ((((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X ×ₘ assocInv Y Z W) (𝟙 X ×ₘ assoc Y Z W)) (Iso.refl (𝟙 V ≫ 𝟙 V)))).hom ≫ ((tensorFun B).mapComp ((𝟙 X ⊗ₘ assocInv Y Z W) ×ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ×ₘ 𝟙 V)).hom) ▷ (assoc X (Y ⊗ (Z ⊗ W)) V)), ← cancel_mono ((assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (unitLeftNest X (Y ⊗ (Z ⊗ W)) V).inv)]
    simp only [squarePaste_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv, Category.comp_id]
    exact hnat
  have key' : (squarePaste (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)) (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V))).hom =
      (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (λ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).hom ≫ (ρ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).inv ≫ (assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv := by
    rw [← cancel_mono ((assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).hom), ← key]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  exact key'

/-- **The middle-slot a-naturality at `a•` is the vertical mate of the a-naturality at `a`** (node `lem_assocnat_mid_demate_weak`):
`assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V) = vmate ε_E η_F (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V))` along `E = (U_X ⊗ a) ⊗ U_V ⊣ E' = (U_X ⊗ a•) ⊗ U_V`
(counit `ε_E = whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V`) and `F = U_X ⊗ (a ⊗ U_V) ⊣ F' = U_X ⊗ (a• ⊗ U_V)`
(unit `η_F = whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)`). From the counit paste by the uniqueness of mates
(`eq_vmate_of_whiskerRight`), with the right triangle identity of `F ⊣ F'` (the whiskered triangles of `a_{Y,Z,W}`). -/
theorem assocNat_assocInv_mid_eq_vmate (X Y Z W V : B) :
    assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V) =
      vmate (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V)
        (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)) (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)) := by
  -- the right triangle of `F ⊣ F'`, from the left triangles of the letters
  have tri_a := assocUnit_assocCounit_left Y Z W
  have triF := left_triangle_comp_of_explicit (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V))
    (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V))
    (whiskerLeftEquiv_left_triangle X (whiskerRightEquivUnit (assocUnit Y Z W) V) (whiskerRightEquivCounit (assocCounit Y Z W) V)
      (whiskerRightEquiv_left_triangle (assocUnit Y Z W) (assocCounit Y Z W) tri_a V))
  have hT := right_triangle_of_left_triangle _ _ triF
  -- the paste, opened on the left, is the mate hypothesis
  have k := assocNat_assocInv_mid_counit_paste X Y Z W V
  rw [squarePaste_hom] at k
  have h : (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ≫ (α_ _ _ _).hom ≫
        (assoc X (Y ⊗ (Z ⊗ W)) V) ◁ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).hom =
      (α_ _ _ _).hom ≫ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ≫ (α_ _ _ _).inv ≫
        (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom ▷ (assoc X (Y ⊗ (Z ⊗ W)) V) ≫
        (λ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).hom ≫ (ρ_ (assoc X (Y ⊗ (Z ⊗ W)) V)).inv := by
    rw [← cancel_epi ((α_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ (Z ⊗ W)) V)).hom ≫
      ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ◁ (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).hom ≫
      (α_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) (assoc X ((Y ⊗ Z) ⊗ W) V) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V))).inv)]
    simp only [Category.assoc] at k ⊢
    rw [reassoc_of% k]
    simp only [whiskerLeft_inv_hom, Category.comp_id, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id_assoc]
  exact eq_vmate_of_whiskerRight _ _ _ hT _ _ h

/-- **RB's form** (G1 hand RB, G2's residue (O) region R4b, step (7)): the middle-slot a-naturality at `a•_{Y,Z,W}` is the a-naturality at
`a_{Y,Z,W}` with its two moving letters reversed by the variations (V2) along `E ⊣ E'` (counit `ε_E`) and (V3) along `F ⊣ F'` (unit `η_F`):
`assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V) = varSrcLast η_F (a° ≪≫ varTgtFirst ε_E n⁻¹)`. Term for term the `vmate` of
`assocNat_assocInv_mid_eq_vmate` (RB's proposal wrote `(α_ _ _ _).symm`; the associator runs forward). -/
theorem assocNat_assocInv_mid_demate_weak (X Y Z W V : B) :
    assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V) =
      varSrcLast (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V))
        (α_ _ _ _ ≪≫ varTgtFirst (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V)
          (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).symm) := by
  rw [assocNat_assocInv_mid_eq_vmate]
  ext
  simp [vmate, varSrcLast, varTgtFirst]

end Cattrace.MonoidalBicategory
