import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22LoopBHat
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.UnitResidualConstituents
import Cattrace.Bicategory.Monoidal.ModificationAxioms

/-!
# The braiding letter `b̂_{(U⊗U,L_I)}` at the canonical trivialisations — region B3c, evaluation of the stock loops, part 4

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`. `bHatU₂L b₂a bb` (`Shuffle22UnitLettersSrc`) is the class of
`braidNat (U⊗U, L_I) ▷ a• : (((U⊗U)⊗L_I) ⊙ b₂) ⊙ a• ≅ (b₂₂ ⊙ (L_I⊗(U⊗U))) ⊙ a•` between `ρcS b₂a` (collapse `b₂ ⊙ a•`, then BU's `τ' = τU2L`)
and `ρcT bb` (`bb`, then `assocInvNat (L_I,U,U)`), at the canonical `b₂a = b₂aTriv β` (NL, `Shuffle22HWAt`) and `bb = braidTensorUnitBothTriv β`.
**It is zero** (`bHatU₂L_at`): the a•-side twin of BL's `Shuffle22LoopBHat.bHatLU₂_at`, mirrored shape for shape (`σS'`, `ζ'`, `ρcS_eq`,
`ρcT_eq`, the pasting (K') `braidNat_UU_L_whiskerRight` with the inverse tensorators `tM₁ = tK₂⁻¹`, `tM₂ = tK₁⁻¹`, the six-step calc
`U2L_b₂aTriv_eq` by the injectivity of `▷ (U⊗L_I)`).

The part that is not a mirror is the unit residue `residue_mirror`: `((U⊗U)⊗L_I) ◁ (θ₂ ; μ_{I,I}) ; α⁻¹ = tM₁ ; tM₂ ; ζ' ▷ (U⊗L_I)`. It is closed
in two steps. (A) `θ₂ ; μ_{I,I} = λ_{I,I} ; a ◁ θ₁⁻¹`, and the modification axiom of `λ` at `(𝟙 I, L_I)` (`leftTwoUnitor_naturality`) with
`L_{U⊗L_I}⁻¹ ; (U⊗(U⊗L_I)) ◁ θ₁⁻¹ = κ₅⁻¹ ▷ (U⊗L_I)` turn the left side into `tM₁ ; tM₂ ; (τLUU ; assocNat (U,U,L_I)⁻¹) ▷ (U⊗L_I)`.
(B) **`ζ' = τLUU ≪≫ assocNat (U,U,L_I)⁻¹`** (`ζ'_eq`): the mate of `assocInvNat (L_I,U,U)` along BU's R-flavoured `τ'` is BL's L-side route.
By the modification axiom of the counit `ε^a` at `(L_I,U,U)` (`assocCounit_isModif`, ModificationAxioms) `assocInvNat (L_I,U,U) ▷ a` is the
`ε^a`-conjugate of `a•₁ ◁ assocNat (L_I,U,U)⁻¹`; BL's `σ₁L_eq_assocNat_refLUUa` (Shuffle22LoopAHatLUU) gives
`assocNat (L_I,U,U)⁻¹ = refLUUa ; σ₁L⁻¹`, and the tail `((refLU ⊗ U) ; μ_{I⊗I,I})⁻¹ ▷ a` of `σ₁L⁻¹` cancels the same cells inside `τ'⁻¹`
syntactically; `tensorIdLeft` cancels; one whisker exchange of `ε^a_{(I⊗I),I,I}` closes.

No T1(I)/T3(I) enters, and no identity about `ρ_{I,I}`, `υ` or `μ_{I⊗I,I}` is used: `refLU` and `μ_{I⊗I,I}` occur in the statement (inside `τU2L`)
and cancel against BL's `σ₁L`; the (U1)/(U3)/T2(I) content lives in BL's `σ₁L_eq_assocNat_refLUUa`.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`. Parent-clean (imports Shuffle22LoopBHat,
UnitResidualConstituents, ModificationAxioms; NL's closure walker).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory.LetterStock
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B
local notation "LU" => (lunit I ⊗ₘ 𝟙 I)
local notation "UL" => (𝟙 I ⊗ₘ lunit I)
local notation "LL" => (lunit I ⊗ₘ lunit I)
local notation "L2" => (lunit I ⊗ₘ (𝟙 I ⊗ₘ 𝟙 I))
local notation "U2L" => ((𝟙 I ⊗ₘ 𝟙 I) ⊗ₘ lunit I)
local notation "LUU" => ((lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "UUL" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I))

/-- `σ_S' : (((U⊗U)⊗L_I) ⊙ a) ⊙ a• ≅ a•₁ ⊙ ((L_I⊗U)⊗U)`: the collapse `a ⊙ a• ≅ 𝟙`, then `τ'` (`τU2L`). -/
def σS' : (U2L ≫ La B) ≫ Lā B ≅ Lā₁ B ≫ LUU :=
  α_ _ _ _ ≪≫ whiskerLeftIso U2L (assocUnit I I I).symm ≪≫ ρ_ U2L ≪≫ τU2L

/-- `ζ' : L_I⊗(U⊗U) ≅ ((U⊗U)⊗L_I) ⊙ a`: `assocInvNat (L_I,U,U)` mated along `a•` (`ε^a⁻¹`, then `assocInvNat ▷ a`), read back through `τ'⁻¹ ▷ a`. -/
def ζ' : L2 ≅ U2L ≫ La B :=
  (ρ_ L2).symm ≪≫ whiskerLeftIso L2 (assocCounit I I I).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocInvNat (lunit I) (𝟙 I) (𝟙 I)) (La B) ≪≫ whiskerRightIso τU2L.symm (La B)

/-- The left zigzag of `a• ⊣ a` at `(I,I,I)` in open form, `ε^a⁻¹ ▷ a• ; α ; a• ◁ η^a⁻¹ = λ_ ; ρ_⁻¹` (DS's `assocCounit_inv_assocUnit_inv_left_id`
with the unitors moved across). -/
theorem assocCounit_inv_assocUnit_inv_left :
    (assocCounit I I I).inv ▷ assocInv I I I ≫ (α_ (assocInv I I I) (assoc I I I) (assocInv I I I)).hom ≫
        assocInv I I I ◁ (assocUnit I I I).inv =
      (λ_ (assocInv I I I)).hom ≫ (ρ_ (assocInv I I I)).inv := by
  have h := assocCounit_inv_assocUnit_inv_left_id (B := B) I I I
  rw [← cancel_epi (λ_ (assocInv I I I)).inv, ← cancel_mono (ρ_ (assocInv I I I)).hom]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] using h

/-- `ζ' ▷ a• ; σ_S' = assocInvNat (L_I,U,U)` (the left zigzag of `a• ⊣ a`). -/
theorem ζ'_hom_whiskerRight : ζ'.hom ▷ Lā B ≫ σS'.hom = (assocInvNat (lunit I) (𝟙 I) (𝟙 I)).hom := by
  have hT := assocCounit_inv_assocUnit_inv_left (B := B)
  simp only [ζ', σS', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  calc _ = (ρ_ L2).inv ▷ Lā B ≫ (L2 ◁ (assocCounit I I I).inv) ▷ Lā B ≫ (α_ _ _ _).inv ▷ Lā B ≫
          ((assocInvNat (lunit I) (𝟙 I) (𝟙 I)).hom ▷ La B) ▷ Lā B ≫ (α_ _ _ _).hom ≫
          (τU2L.inv ▷ (La B ≫ Lā B) ≫ U2L ◁ (assocUnit I I I).inv) ≫ (ρ_ U2L).hom ≫ τU2L.hom := by
        bicategory
    _ = (ρ_ L2).inv ▷ Lā B ≫ (L2 ◁ (assocCounit I I I).inv) ▷ Lā B ≫ (α_ _ _ _).inv ▷ Lā B ≫
          ((assocInvNat (lunit I) (𝟙 I) (𝟙 I)).hom ▷ La B) ▷ Lā B ≫ (α_ _ _ _).hom ≫
          ((Lā₁ B ≫ LUU) ◁ (assocUnit I I I).inv ≫ τU2L.inv ▷ 𝟙 _) ≫ (ρ_ U2L).hom ≫ τU2L.hom := by
        rw [whisker_exchange]
    _ = (ρ_ L2).inv ▷ Lā B ≫ (L2 ◁ (assocCounit I I I).inv) ▷ Lā B ≫ (α_ _ _ _).inv ▷ Lā B ≫
          (α_ _ _ _).hom ≫ ((assocInvNat (lunit I) (𝟙 I) (𝟙 I)).hom ▷ (La B ≫ Lā B) ≫
            (Lā₁ B ≫ LUU) ◁ (assocUnit I I I).inv) ≫ (ρ_ _).hom := by
        simp only [Category.assoc, rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
        bicategory
    _ = (ρ_ L2).inv ▷ Lā B ≫ (L2 ◁ (assocCounit I I I).inv) ▷ Lā B ≫ (α_ _ _ _).inv ▷ Lā B ≫
          (α_ _ _ _).hom ≫ ((L2 ≫ Lā B) ◁ (assocUnit I I I).inv ≫
            (assocInvNat (lunit I) (𝟙 I) (𝟙 I)).hom ▷ 𝟙 _) ≫ (ρ_ _).hom := by
        rw [whisker_exchange]
    _ = L2 ◁ ((λ_ (Lā B)).inv ≫ (assocCounit I I I).inv ▷ Lā B ≫ (α_ _ _ _).hom ≫ Lā B ◁ (assocUnit I I I).inv ≫
          (ρ_ (Lā B)).hom) ≫ (assocInvNat (lunit I) (𝟙 I) (𝟙 I)).hom := by
        simp only [Category.assoc, rightUnitor_naturality]
        bicategory
    _ = _ := by
        rw [reassoc_of% hT]
        simp

/-- `ρcS b₂a = (((U⊗U)⊗L_I) ◁ b₂a) ▷ a• ; σ_S'`. -/
theorem ρcS_eq (b₂a : Lb₂ B ≅ La B) :
    ρcS b₂a = whiskerRightIso (whiskerLeftIso U2L b₂a) (Lā B) ≪≫ σS' := by
  refine Iso.ext ?_
  simp only [ρcS, σS', cSS, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]
  bicategory

/-- `ρcT bb = ((bb ▷ (L_I⊗(U⊗U))) ; λ_ ; ζ') ▷ a• ; σ_S'`. -/
theorem ρcT_eq (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) :
    ρcT bb = whiskerRightIso (whiskerRightIso bb L2 ≪≫ λ_ L2 ≪≫ ζ') (Lā B) ≪≫ σS' := by
  refine Iso.ext ?_
  simp only [ρcT, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  rw [ζ'_hom_whiskerRight]


/-! ### `ζ'` is BL's L-side route: `τ ; assocNat (U,U,L_I)⁻¹` -/

/-- **`ζ' = τ ≪≫ assocNat (U,U,L_I)⁻¹`** (`τ = τLUU`, BL's `tensorIdRight ; λ_{I,I⊗I} ; a₃ ◁ κ₅⁻¹`). By the modification axiom of `ε^a` at
`(L_I,U,U)` (`assocCounit_isModif`), `assocInvNat (L_I,U,U) ▷ a` is the `ε^a`-conjugate of `a•₁ ◁ assocNat (L_I,U,U)⁻¹`; BL's
`σ₁L_eq_assocNat_refLUUa` gives `assocNat (L_I,U,U)⁻¹ = refLUUa ; σ₁L⁻¹`, whose tail `((refLU ⊗ U) ; μ_{I⊗I,I})⁻¹ ▷ a` cancels the same cells
inside `τ'⁻¹` (`τU2L`), `tensorIdLeft` cancels, and `ε₁⁻¹ ▷ _ ; (a•₁ ⊙ a₁) ◁ (τ ; assocNat⁻¹) ; ε₁ ▷ _` is a whisker exchange. No identity about
`ρ_{I,I}`, `υ` or `μ_{I⊗I,I}` is used: they cancel syntactically against BL's `σ₁L`. -/
theorem ζ'_eq : ζ' = τLUU ≪≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).symm := by
  refine Iso.ext ?_
  have hε := (assocCounit_isModif (B := B) (lunit I) (𝟙 I) (𝟙 I)).eq
  rw [idNat_hom, compNat_hom] at hε
  simp only [Category.assoc] at hε
  have hA : (assocInvNat (lunit I) (𝟙 I) (𝟙 I)).hom ▷ La B =
      (α_ _ _ _).hom ≫ L2 ◁ (assocCounit I I I).hom ≫ (ρ_ L2).hom ≫ (λ_ L2).inv ≫ (assocCounit (I ⊗ I) I I).inv ▷ L2 ≫
        (α_ _ _ _).hom ≫ Lā₁ B ◁ (assocNat (lunit I) (𝟙 I) (𝟙 I)).inv ≫ (α_ _ _ _).inv := by
    rw [← cancel_mono ((α_ _ _ _).hom ≫ Lā₁ B ◁ (assocNat (lunit I) (𝟙 I) (𝟙 I)).hom ≫ (α_ _ _ _).inv ≫
      (assocCounit (I ⊗ I) I I).hom ▷ L2), ← cancel_epi (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [← hε]
    simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight, Category.comp_id]
  have hN : (assocNat (lunit I) (𝟙 I) (𝟙 I)).inv = refLUUa.hom ≫ (σ₁L : LUU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL).inv := by
    rw [σ₁L_eq_assocNat_refLUUa]
    simp
  have hr : refLUUa.hom = La₁ B ◁ τLUU.hom ≫ (α_ _ _ _).inv := by
    simp only [refLUUa, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  have hσ : (σ₁L : LUU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL).inv =
      (α_ _ _ _).hom ≫ La₁ B ◁ ((assocNat (𝟙 I) (𝟙 I) (lunit I)).inv ≫ (tensorIdLeft I I (lunit I)).hom ▷ La B) ≫ (α_ _ _ _).inv ≫
        (tensorRightIso₁₁ refLU I ≪≫ middleTwoUnitor (I ⊗ I) I).inv ▷ La B := by
    simp only [σ₁L, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeft_comp, Category.assoc]
  have hτ : τU2L.inv = Lā₁ B ◁ (tensorRightIso₁₁ refLU I ≪≫ middleTwoUnitor (I ⊗ I) I).hom ≫ (α_ _ _ _).inv ≫
      (assocCounit (I ⊗ I) I I).hom ▷ (𝟙 (I ⊗ I) ⊗ₘ lunit I) ≫ (λ_ _).hom ≫ (tensorIdLeft I I (lunit I)).inv := by
    simp only [τU2L, unitTensorLunitMate, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_hom,
      whiskerLeft_comp, Category.assoc]
  have hc : Lā₁ B ◁ ((tensorRightIso₁₁ refLU I ≪≫ middleTwoUnitor (I ⊗ I) I).inv ▷ La B) ≫ (α_ _ _ _).inv ≫
      (Lā₁ B ◁ (tensorRightIso₁₁ refLU I ≪≫ middleTwoUnitor (I ⊗ I) I).hom) ▷ La B = (α_ _ _ _).inv := by
    rw [whisker_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      whiskerLeft_id, Category.id_comp]
  simp only [ζ', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hA]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  rw [hN, hr, hσ, hτ]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hc]
  calc _ = (λ_ L2).inv ≫ (assocCounit (I ⊗ I) I I).inv ▷ L2 ≫
          ((Lā₁ B ≫ La₁ B) ◁ (τLUU.hom ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).inv ≫ (tensorIdLeft I I (lunit I)).hom ▷ La B) ≫
            (assocCounit (I ⊗ I) I I).hom ▷ ((𝟙 (I ⊗ I) ⊗ₘ lunit I) ≫ La B)) ≫
          (λ_ _).hom ≫ (tensorIdLeft I I (lunit I)).inv ▷ La B := by
        bicategory
    _ = (λ_ L2).inv ≫ (assocCounit (I ⊗ I) I I).inv ▷ L2 ≫
          ((assocCounit (I ⊗ I) I I).hom ▷ L2 ≫
            𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ (τLUU.hom ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).inv ≫ (tensorIdLeft I I (lunit I)).hom ▷ La B)) ≫
          (λ_ _).hom ≫ (tensorIdLeft I I (lunit I)).inv ▷ La B := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [Category.assoc, id_whiskerLeft, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight,
          Category.comp_id]

/-! ### (K') `braidNat (U⊗U, L_I) ▷ (U⊗L_I)` as a pasting of `braidNat (L_I,L_I)` and `braidNat (L_I,U)` (the mirror of BL's (K)) -/

/-- The mirror tensorator on the source side: `((U⊗U)⊗L_I) ⊙ (L_I⊗U) ⟶ L_I⊗L_I` (the inverse of BL's `tK₂`). -/
def tM₁ : U2L ≫ LU ⟶ LL :=
  ((tensorFun B).mapComp ((𝟙 I ⊗ₘ 𝟙 I) ×ₘ lunit I) (lunit I ×ₘ 𝟙 I)).inv ≫
    (tensorFun B).map₂ ((((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) ×ₘ (ρ_ (lunit I)).hom :
      (((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) ×ₘ (lunit I ≫ 𝟙 I)) ⟶ (lunit I ×ₘ lunit I))

/-- The mirror tensorator on the target side: `L_I⊗L_I ⟶ (L_I⊗(U⊗U)) ⊙ (U⊗L_I)` (the inverse of BL's `tK₁`). -/
def tM₂ : LL ⟶ L2 ≫ UL :=
  (tensorFun B).map₂ (((ρ_ (lunit I)).inv ×ₘ ((λ_ (lunit I)).inv ≫ ((tensorFun B).mapId (I, I)).inv ▷ lunit I)) :
      (lunit I ×ₘ lunit I) ⟶ ((lunit I ≫ 𝟙 I) ×ₘ ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I))) ≫
    ((tensorFun B).mapComp (lunit I ×ₘ (𝟙 I ⊗ₘ 𝟙 I)) (𝟙 I ×ₘ lunit I)).hom

/-- **(K')** `b_{(U⊗U,L_I)} ▷ (U⊗L_I)` through the pasting `((U⊗U)⊗L_I) ◁ b_{(L_I,U)}⁻¹`, the tensorators, `((ι ▷ L_I ; λ_) ⊗ ρ_ L_I) ▷ b`,
`b_{(L_I,L_I)}`, and back (`braidNat_comp (U⊗U) (L_I) (L_I) (𝟙 I)`, `braidNat_natural`). -/
theorem braidNat_UU_L_whiskerRight :
    (braidNat (𝟙 I ⊗ₘ 𝟙 I) (lunit I)).hom ▷ UL =
      (α_ _ _ _).hom ≫ U2L ◁ (braidNat (lunit I) (𝟙 I)).inv ≫ (α_ _ _ _).inv ≫ tM₁ ▷ braid I I ≫
        (braidNat (lunit I) (lunit I)).hom ≫ braid (I ⊗ I) (I ⊗ I) ◁ tM₂ ≫ (α_ _ _ _).inv := by
  have hc := congrArg Iso.hom (braidNat_comp (B := B) (𝟙 I ⊗ₘ 𝟙 I) (lunit I) (lunit I) (𝟙 I))
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom] at hc
  have hn : (tensorFun B).map₂ ((((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) ×ₘ (ρ_ (lunit I)).hom :
          (((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) ×ₘ (lunit I ≫ 𝟙 I)) ⟶ (lunit I ×ₘ lunit I)) ▷ braid I I ≫
        (braidNat (lunit I) (lunit I)).hom =
      (braidNat ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) (lunit I ≫ 𝟙 I)).hom ≫
        braid (I ⊗ I) (I ⊗ I) ◁ (tensorFun B).map₂
          ((ρ_ (lunit I)).hom ×ₘ (((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) :
            ((lunit I ≫ 𝟙 I) ×ₘ ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I)) ⟶ (lunit I ×ₘ lunit I)) :=
    braidNat_natural (B := B) (f := (𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) (f₁ := lunit I) (g := lunit I ≫ 𝟙 I) (g₁ := lunit I)
      (((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) (ρ_ (lunit I)).hom
  have hpair : (tensorFun B).map₂
        ((ρ_ (lunit I)).hom ×ₘ (((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) :
          ((lunit I ≫ 𝟙 I) ×ₘ ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I)) ⟶ (lunit I ×ₘ lunit I)) ≫
      (tensorFun B).map₂ (((ρ_ (lunit I)).inv ×ₘ ((λ_ (lunit I)).inv ≫ ((tensorFun B).mapId (I, I)).inv ▷ lunit I)) :
          (lunit I ×ₘ lunit I) ⟶ ((lunit I ≫ 𝟙 I) ×ₘ ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I))) =
      𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  have hn' : (tensorFun B).map₂ ((((tensorFun B).mapId (I, I)).hom ▷ lunit I ≫ (λ_ (lunit I)).hom) ×ₘ (ρ_ (lunit I)).hom :
          (((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) ×ₘ (lunit I ≫ 𝟙 I)) ⟶ (lunit I ×ₘ lunit I)) ▷ braid I I ≫
      (braidNat (lunit I) (lunit I)).hom ≫
      braid (I ⊗ I) (I ⊗ I) ◁ (tensorFun B).map₂
        (((ρ_ (lunit I)).inv ×ₘ ((λ_ (lunit I)).inv ≫ ((tensorFun B).mapId (I, I)).inv ▷ lunit I)) :
          (lunit I ×ₘ lunit I) ⟶ ((lunit I ≫ 𝟙 I) ×ₘ ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I))) =
      (braidNat ((𝟙 I ⊗ₘ 𝟙 I) ≫ lunit I) (lunit I ≫ 𝟙 I)).hom := by
    rw [reassoc_of% hn, ← whiskerLeft_comp, hpair, whiskerLeft_id, Category.comp_id]
  simp only [tM₁, tM₂, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hn', hc]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Category.comp_id,
    Iso.hom_inv_id, Iso.hom_inv_id_assoc]


/-! ### The braiding content of `b̂_{(U⊗U,L_I)}` -/

/-- **The unit residue** (the a•-side counterpart of BL's `residue_R1`): `((U⊗U)⊗L_I) ◁ (θ₂ ; μ_{I,I}) ; α⁻¹ = tM₁ ; tM₂ ; ζ' ▷ (U⊗L_I)`.
`θ₂ ; μ_{I,I} = λ_{I,I} ; a ◁ θ₁⁻¹`; the modification axiom of `λ` at `(𝟙 I, L_I)` (`leftTwoUnitor_naturality`) turns `((U⊗U)⊗L_I) ◁ λ_{I,I}`
into BL's tensorators (`tensorIdRight_whiskerRight_UL'`, read backwards through the inverse pair `tM₁ = tK₂⁻¹`, `tM₂ = tK₁⁻¹`), `λ_{I,I⊗I} ▷ _`
and the inverse of `assocNat (U,U,L_I) ▷ _ ; a₃ ◁ L_{U⊗L_I}`; `L_{U⊗L_I}⁻¹ ; (U⊗(U⊗L_I)) ◁ θ₁⁻¹ = κ₅⁻¹ ▷ (U⊗L_I)` (`lunitNat_natural` at `θ₁`,
the specification of `lunitRightCancel (I⊗I)`); what is left is `τ ; assocNat (U,U,L_I)⁻¹ = ζ'` (`ζ'_eq`). -/
theorem residue_mirror :
    U2L ◁ (unitorsAgreeStep₂.hom ≫ (middleTwoUnitor I I).hom) ≫ (α_ _ _ _).inv = tM₁ ≫ tM₂ ≫ ζ'.hom ▷ UL := by
  have hθ : unitorsAgreeStep₂.hom ≫ (middleTwoUnitor I I).hom = (leftTwoUnitor I I).hom ≫ La B ◁ unitorsAgreeStep₁.inv := by
    simp [unitorsAgreeStep₂]
  have hM := leftTwoUnitor_naturality (B := B) (𝟙 I) (lunit I)
  simp only [leftTwoUnitorSrcNat, leftTwoUnitorTgtNat, compNat, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom] at hM
  have h21 : tM₂ (B := B) ≫ tK₁ = 𝟙 _ := by
    simp only [tM₂, tK₁, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  have h12 : tM₁ (B := B) ≫ tK₂ = 𝟙 _ := by
    simp only [tM₁, tK₂, Category.assoc]
    rw [← cancel_epi ((tensorFun B).mapComp ((𝟙 I ⊗ₘ 𝟙 I) ×ₘ lunit I) (lunit I ×ₘ 𝟙 I)).hom,
      ← cancel_mono ((tensorFun B).mapComp ((𝟙 I ⊗ₘ 𝟙 I) ×ₘ lunit I) (lunit I ×ₘ 𝟙 I)).inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  have hW : (whiskerNatRight (lunitNat (𝟙 I)) (lunit I)).hom = tM₁ ≫ tM₂ ≫ (tensorIdRight (lunit I) I I).hom ▷ UL := by
    rw [tensorIdRight_whiskerRight_UL', reassoc_of% h21, reassoc_of% h12]
  have hlRC : (lunitRightCancel (I ⊗ I)).hom ▷ lunit (I ⊗ I) = (lunitNat (lunit (I ⊗ I))).hom :=
    ((lunitEquiv B).app (I ⊗ I)).whiskerRight_rightCancel _
  have hκ : κ₅.hom ▷ lunit (I ⊗ I) = (lunitNat UL).hom ≫ lunit (I ⊗ (I ⊗ I)) ◁ unitorsAgreeStep₁.hom := by
    simp only [κ₅, tensorLeftIso₁₁, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, hlRC]
    exact Cattrace.MonoidalBicategory.DualPair.lunitNat_natural (B := B) unitorsAgreeStep₁.hom
  have hκ' : (lunitNat UL).inv ≫ UUL ◁ unitorsAgreeStep₁.inv = κ₅.inv ▷ UL := by
    rw [← cancel_epi (lunitNat UL).hom, Iso.hom_inv_id_assoc, ← cancel_mono (UUL ◁ unitorsAgreeStep₁.hom), Category.assoc,
      ← whisker_exchange, ← reassoc_of% hκ]
    simp
  rw [hθ, whiskerLeft_comp, Category.assoc, ζ'_eq]
  calc U2L ◁ (leftTwoUnitor I I).hom ≫ U2L ◁ (La B ◁ unitorsAgreeStep₁.inv) ≫ (α_ _ _ _).inv
      = (U2L ◁ (leftTwoUnitor I I).hom ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).hom ▷ lunit (I ⊗ I) ≫ (α_ _ _ _).hom ≫
          La₃ B ◁ (lunitNat UL).hom ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).hom ≫ La₃ B ◁ (lunitNat UL).inv ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).inv ▷ lunit (I ⊗ I) ≫
        (U2L ≫ La B) ◁ unitorsAgreeStep₁.inv := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
        bicategory
    _ = (whiskerNatRight (lunitNat (𝟙 I)) (lunit I)).hom ≫ (leftTwoUnitor I (I ⊗ I)).hom ▷ UL ≫
        (α_ _ _ _).hom ≫ La₃ B ◁ (lunitNat UL).inv ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).inv ▷ lunit (I ⊗ I) ≫
        (U2L ≫ La B) ◁ unitorsAgreeStep₁.inv := by
        rw [hM]
        simp only [Category.assoc]
    _ = tM₁ ≫ tM₂ ≫ (tensorIdRight (lunit I) I I).hom ▷ UL ≫ (leftTwoUnitor I (I ⊗ I)).hom ▷ UL ≫
        (α_ _ _ _).hom ≫ La₃ B ◁ (lunitNat UL).inv ≫ (α_ _ _ _).inv ≫
        ((La₃ B ≫ UUL) ◁ unitorsAgreeStep₁.inv ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).inv ▷ UL) := by
        rw [hW, whisker_exchange]
        simp only [Category.assoc]
    _ = tM₁ ≫ tM₂ ≫ (tensorIdRight (lunit I) I I).hom ▷ UL ≫ (leftTwoUnitor I (I ⊗ I)).hom ▷ UL ≫
        (α_ _ _ _).hom ≫ La₃ B ◁ ((lunitNat UL).inv ≫ UUL ◁ unitorsAgreeStep₁.inv) ≫ (α_ _ _ _).inv ≫
        (assocNat (𝟙 I) (𝟙 I) (lunit I)).inv ▷ UL := by
        simp only [whiskerLeft_comp, Category.assoc]
        bicategory
    _ = tM₁ ≫ tM₂ ≫ (tensorIdRight (lunit I) I I).hom ▷ UL ≫ (leftTwoUnitor I (I ⊗ I)).hom ▷ UL ≫
        (α_ _ _ _).hom ≫ La₃ B ◁ (κ₅.inv ▷ UL) ≫ (α_ _ _ _).inv ≫ (assocNat (𝟙 I) (𝟙 I) (lunit I)).inv ▷ UL := by
        rw [hκ']
    _ = _ := by
        simp only [τLUU, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
        bicategory

/-- **The braiding content of `b̂_{(U⊗U,L_I)}`**: `((U⊗U)⊗L_I) ◁ b₂aTriv β = b_{(U⊗U,L_I)} ; (bb ▷ (L_I⊗(U⊗U))) ; λ_ ; ζ'`. -/
theorem U2L_b₂aTriv_eq (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    whiskerLeftIso U2L (b₂aTriv β) =
      braidNat (𝟙 I ⊗ₘ 𝟙 I) (lunit I) ≪≫ whiskerRightIso (braidTensorUnitBothTriv β) L2 ≪≫ λ_ L2 ≪≫ ζ' := by
  refine Iso.ext ?_
  -- `− ▷ (U⊗L_I)` is injective on 2-cells
  have hinj : ∀ {P : B} {g h : P ⟶ I ⊗ (I ⊗ I)} (X Y : g ⟶ h), X ▷ UL = Y ▷ UL → X = Y := by
    intro P g h X Y hXY
    have := congrArg (Bicategory.rightCancel (whiskerLeftEquivUnit I lunitUnitI)) hXY
    exact (Bicategory.rightCancel_whiskerRight (whiskerLeftEquivUnit I lunitUnitI) X).symm.trans
      (this.trans (Bicategory.rightCancel_whiskerRight (whiskerLeftEquivUnit I lunitUnitI) Y))
  apply hinj
  have hR : (b₂aTriv β).hom ▷ UL = (braidNat (lunit I) (𝟙 I)).inv ≫ LU ◁ β.hom ≫ (ρ_ LU).hom ≫
      unitorsAgreeStep₂.hom ≫ (middleTwoUnitor I I).hom := by
    rw [← braidNat_b₂aTriv_whiskerRight, Iso.inv_hom_id_assoc]
  have hB := braidNat_bb_whiskerRight (B := B) β
  have hREST := residue_mirror (B := B)
  have hex1 : braid (I ⊗ I) (I ⊗ I) ◁ tM₂ ≫ (braidTensorUnitBothTriv β).hom ▷ (L2 ≫ UL) =
      (braidTensorUnitBothTriv β).hom ▷ LL ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ tM₂ := whisker_exchange _ _
  have hex2 : (U2L ≫ LU) ◁ β.hom ≫ tM₁ ▷ 𝟙 (I ⊗ I) = tM₁ ▷ braid I I ≫ LL ◁ β.hom := whisker_exchange _ _
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight]
  rw [whisker_assoc, hR, braidNat_UU_L_whiskerRight]
  calc _ = (α_ _ _ _).hom ≫ U2L ◁ (braidNat (lunit I) (𝟙 I)).inv ≫ (α_ _ _ _).inv ≫ (U2L ≫ LU) ◁ β.hom ≫ (ρ_ (U2L ≫ LU)).hom ≫
          (U2L ◁ (unitorsAgreeStep₂.hom ≫ (middleTwoUnitor I I).hom) ≫ (α_ _ _ _).inv) := by
        simp only [whiskerLeft_comp, Category.assoc]
        bicategory
    _ = (α_ _ _ _).hom ≫ U2L ◁ (braidNat (lunit I) (𝟙 I)).inv ≫ (α_ _ _ _).inv ≫ (U2L ≫ LU) ◁ β.hom ≫ (ρ_ (U2L ≫ LU)).hom ≫
          (tM₁ ≫ tM₂ ≫ ζ'.hom ▷ UL) := by
        rw [hREST]
    _ = (α_ _ _ _).hom ≫ U2L ◁ (braidNat (lunit I) (𝟙 I)).inv ≫ (α_ _ _ _).inv ≫ ((U2L ≫ LU) ◁ β.hom ≫ tM₁ ▷ 𝟙 (I ⊗ I)) ≫
          (ρ_ LL).hom ≫ (λ_ LL).inv ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ tM₂ ≫ (α_ _ _ _).inv ≫ (λ_ L2).hom ▷ UL ≫ ζ'.hom ▷ UL := by
        simp only [Category.assoc]
        bicategory
    _ = (α_ _ _ _).hom ≫ U2L ◁ (braidNat (lunit I) (𝟙 I)).inv ≫ (α_ _ _ _).inv ≫ tM₁ ▷ braid I I ≫
          ((braidNat (lunit I) (lunit I)).hom ≫ (braidTensorUnitBothTriv β).hom ▷ LL) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ tM₂ ≫
          (α_ _ _ _).inv ≫ (λ_ L2).hom ▷ UL ≫ ζ'.hom ▷ UL := by
        rw [hex2, hB]
        simp only [Category.assoc]
    _ = (α_ _ _ _).hom ≫ U2L ◁ (braidNat (lunit I) (𝟙 I)).inv ≫ (α_ _ _ _).inv ≫ tM₁ ▷ braid I I ≫
          (braidNat (lunit I) (lunit I)).hom ≫ (braid (I ⊗ I) (I ⊗ I) ◁ tM₂ ≫ (braidTensorUnitBothTriv β).hom ▷ (L2 ≫ UL)) ≫
          (α_ _ _ _).inv ≫ (λ_ L2).hom ▷ UL ≫ ζ'.hom ▷ UL := by
        rw [hex1]
        simp only [Category.assoc]
    _ = _ := by
        simp only [Category.assoc]
        bicategory

/-- **`b̂_{(U⊗U,L_I)}` at the canonical trivialisations is `0`.** -/
theorem bHatU₂L_at (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    bHatU₂L (b₂aTriv β) (braidTensorUnitBothTriv β) = 0 := by
  unfold bHatU₂L
  rw [ρcS_eq, ρcT_eq, U2L_b₂aTriv_eq]
  have e : whiskerRightIso (braidNat (𝟙 I ⊗ₘ 𝟙 I) (lunit I) ≪≫ whiskerRightIso (braidTensorUnitBothTriv β) L2 ≪≫ λ_ L2 ≪≫ ζ')
        (Lā B) ≪≫ σS' =
      whiskerRightIso (braidNat (𝟙 I ⊗ₘ 𝟙 I) (lunit I)) (Lā B) ≪≫
        (whiskerRightIso (whiskerRightIso (braidTensorUnitBothTriv β) L2 ≪≫ λ_ L2 ≪≫ ζ') (Lā B) ≪≫ σS') := by
    refine Iso.ext ?_
    simp
  rw [e, relClass_self_src]
  rfl

end Cattrace.BraidedMonoidalBicategory.Shuffle22
