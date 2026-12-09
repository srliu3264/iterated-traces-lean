import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilonBricks
import Cattrace.Bicategory.Monoidal.WhiskerNatLean

/-!
# The unit identity `λ/μ/υ` at a general strand `Z`: the direct (Kelly-lift) proof, region by region

DAG node `lem_unit_identity_lambda_mu_upsilon`: the proof of the landed statement `unit_identity_lambda_mu_upsilon`
(`Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilon`, which imports this module and assembles the theorem from the two heads below) by
hand, on the standard axioms, with no coherence theorem — G1 hand CR, 2026-11-17, region 1 of the direct route of `lem_syllepsis_unit_left_weak`
under the maintainer's 2-hand-day stop budget; derivation `lean/.sandbox/G1/direct_plans/CR_T2/PAPER_T2.md`; the `kelly_K` pattern is SU2's
(`KellyLiftT3Probe`, 2026-11-17). Notation: `θ₁^Y := L_{L_Y} / L_Y` (`Bicategory.rightCancelIso` along `L_Y`), `θ₂^Y := λ_{I,Y} ; (a_{I,I,Y} ◁ (θ₁^Y)⁻¹) ;
μ_{I,Y}⁻¹`, `θ₂ := θ₂^I = υ_I ⊗ U_I` (`unitorsAgreeStep₂_hom_eq`, the Bricks module).

## Step 1 — the identity at the strand `I ⊗ Z` (`unit_identity_lambda_mu_upsilon_tensorUnit`)

Stay's (U1) `unit_IYZW I I Z` and (U2) `unit_XIZW I I Z` share the pentagonator `π_{I,I,I,Z}`; it is eliminated between them through the interchange
with `N = L_{L_{I⊗Z}}` (`kelly_K_lambdaMu`, (K), stated for arbitrary right-hand sides). Region by region both sides of (K) are brought to a common
normal form: (A) the heads agree (`kelly_head_lambdaMu`: the composite law of `L` at `(a_{I,I,Z}, L_{I⊗Z})` and its 2-cell naturality at `λ_{I,Z}`);
(B) the modification axiom of `λ` at `(L_I, 𝟙 Z)` (`kelly_R1_lambdaMu`; `L_{L_I⊗Z}` and `a_{(U_I,L_I,U_Z)}` cancel); (C') the unit-of-unit region
(`kelly_unitUnit_lambdaMu`: `wNR L_{L_I} (𝟙 Z) = (θ₁ ⊗ U_Z) ▷ (L_I ⊗ U_Z)`, and `θ₂ ⊗ U_Z` through the two `tensorRightIso₁₂`); (D) the tails
(`kelly_tails_lambdaMu`: `θ₂ = υ_I ⊗ U_I`, the naturality of `a` at `(υ_I⁻¹, 1, 1)`, `map₂` interchange). The normal forms `kelly_left_lambdaMu`,
`kelly_right_lambdaMu` share the invertible prefix `kellyPre`; cancelling it and the tails leaves `θ₂^{I⊗Z} ▷ L_{I⊗Z} = (υ_I ⊗ U_{I⊗Z}) ▷ L_{I⊗Z}`, and
the right whiskering by the equivalence `L_{I⊗Z}` cancels (`rightCancel_whiskerRight`). Every cell at the strand `Z` cancels on the way (`λ_{I,Z}`
meets `λ_{I,Z}`; `μ_{I,Z}` occurs in neither unit equation): (U1)+(U2) at `(I,I,I,Z)` prove the identity at `I ⊗ Z`, not at `Z`.

## Step 2 — transport along `L_Z : I ⊗ Z → Z`

`θ₁` is natural in its strand (`theta1_natural`, `theta1_natural_inv`), hence `θ₂` is a modification in its strand (`theta2_natural`: the
modification axioms of `λ` and `μ` at `(𝟙 I, g)`, the `a`-cells cancelling by interchange), and so is `υ_I ⊗ −` (`unitorsAgree_tensor_natural`: `map₂`
functoriality and the unit cells `L_{U_I}`, `R_{U_I}` of `naturality_id`). At `g = L_Z` the two laws and step 1 give `E ◁ θ₂^Z = E ◁ (υ_I ⊗ U_Z)` for
`E = (U_I ⊗ U_I) ⊗ L_Z`, an equivalence 1-cell with the invertible `unitUnitLunitCounit : E' ⊙ E ≅ 𝟙`; `Bicategory.leftCancel_whiskerLeft` cancels it.
That assembly is the proof of `unit_identity_lambda_mu_upsilon` in the statement module (not restated here: rule 5).

Conventions as in `Cattrace.Bicategory.Monoidal.UnitorsAgree`; `⊗≫` is Mathlib's coherent composition, `bicategory` the coherence tactic. -/

universe w v u

open CategoryTheory Bicategory Cattrace.BraidedMonoidalBicategory
open scoped CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **(K) for T2: the pentagonator eliminated between (U1) and (U2) at `(I, I, I, Z)`**, stated for ANY right-hand sides `R₁`, `R₂`
of the two unit equations (the pure 2-cell manipulation: the interchange of `π_{I,I,I,Z}` with the pseudonaturality cell
`N = lunitNat (lunit (I ⊗ Z))`). With `h1 := unit_IYZW I I Z`, `h2 := unit_XIZW I I Z` it is (K) of `PAPER_T2.md` §2. -/
theorem kelly_K_lambdaMu (Z : B)
    {R₁ : pentSrc (unitObj B) (unitObj B) (unitObj B) Z ≫ lunit (unitObj B ⊗ (unitObj B ⊗ Z)) ⟶
      assoc (unitObj B ⊗ unitObj B) (unitObj B) Z ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B ⊗ Z))}
    (h1 : (pentagonator (unitObj B) (unitObj B) (unitObj B) Z).hom ▷ lunit (unitObj B ⊗ (unitObj B ⊗ Z)) ⊗≫
        assoc (unitObj B ⊗ unitObj B) (unitObj B) Z ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).inv = R₁)
    {R₂ : (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ≫ assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ≫
        (𝟙 (unitObj B) ⊗ₘ (lunit (unitObj B) ⊗ₘ 𝟙 Z)) ⟶
      assoc (unitObj B ⊗ unitObj B) (unitObj B) Z ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B ⊗ Z))}
    (h2 : (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ◁
          (tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).hom ⊗≫
        (pentagonator (unitObj B) (unitObj B) (unitObj B) Z).hom ▷ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z)) ⊗≫
        assoc (unitObj B ⊗ unitObj B) (unitObj B) Z ◁ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).inv = R₂) :
    (R₁ ≫ assoc (unitObj B ⊗ unitObj B) (unitObj B) Z ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷
        lunit (unitObj B ⊗ Z) ⊗≫
      pentTgt (unitObj B) (unitObj B) (unitObj B) Z ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv =
    𝟙 ((pentSrc (unitObj B) (unitObj B) (unitObj B) Z ≫ lunit (unitObj B ⊗ (unitObj B ⊗ Z))) ≫
        lunit (unitObj B ⊗ Z)) ⊗≫
      pentSrc (unitObj B) (unitObj B) (unitObj B) Z ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv ⊗≫
      ((assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ◁
          (tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ≫ R₂ ≫
        assoc (unitObj B ⊗ unitObj B) (unitObj B) Z ◁ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷
        lunit (unitObj B ⊗ Z) ⊗≫
      𝟙 (pentTgt (unitObj B) (unitObj B) (unitObj B) Z ≫
        ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z)) ≫ lunit (unitObj B ⊗ Z))) := by
  rw [← h1, ← h2]
  calc _ = 𝟙 _ ⊗≫ (pentagonator (unitObj B) (unitObj B) (unitObj B) Z).hom ▷
          (lunit (unitObj B ⊗ (unitObj B ⊗ Z)) ≫ lunit (unitObj B ⊗ Z)) ⊗≫
        (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z ◁
          ((leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).inv ≫ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom)) ▷
          lunit (unitObj B ⊗ Z) ⊗≫
        pentTgt (unitObj B) (unitObj B) (unitObj B) Z ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        simp only [bicategoricalComp]; bicategory
    _ = 𝟙 _ ⊗≫ ((pentagonator (unitObj B) (unitObj B) (unitObj B) Z).hom ▷
          (lunit (unitObj B ⊗ (unitObj B ⊗ Z)) ≫ lunit (unitObj B ⊗ Z)) ≫
        pentTgt (unitObj B) (unitObj B) (unitObj B) Z ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (pentSrc (unitObj B) (unitObj B) (unitObj B) Z ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv ≫
        (pentagonator (unitObj B) (unitObj B) (unitObj B) Z).hom ▷
          ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z)) ≫ lunit (unitObj B ⊗ Z))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ pentSrc (unitObj B) (unitObj B) (unitObj B) Z ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv ⊗≫
        ((assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ◁
          ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ≫
            (tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).hom)) ▷ lunit (unitObj B ⊗ Z) ⊗≫
        ((pentagonator (unitObj B) (unitObj B) (unitObj B) Z).hom ▷
          (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z))) ▷ lunit (unitObj B ⊗ Z) ⊗≫
        (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z ◁
          ((middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).inv ≫ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom)) ▷
          lunit (unitObj B ⊗ Z) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = _ := by
        simp only [bicategoricalComp]; bicategory

/-- **(A) the heads agree**: on the (U1) side the head `(I ⊗ a_{I,I,Z}) ◁ N ; L_{a_{I,I,Z}} ▷ K` (`N = L_K`, `K = L_{I⊗Z}`) is, by the
composite law of `L` at `(a_{I,I,Z}, K)` (`lunitNat_comp_hom`) and the 2-cell naturality of `L` at `λ_{I,Z}` (`lunitNat_natural₂`),
the (U2) side's head `(tensorLeftIso₁₂ I λ_{I,Z})⁻¹ ▷ K` followed by `L_{L_I ⊗ Z} ; L_{(I⊗I)⊗Z} ◁ λ_{I,Z}` (`PAPER_T2.md` §2 (A)). -/
theorem kelly_head_lambdaMu (Z : B) :
    (𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).hom ≫
        (α_ _ _ _).inv ≫ (lunitNat (assoc (unitObj B) (unitObj B) Z)).hom ▷ lunit (unitObj B ⊗ Z) =
      (α_ _ _ _).inv ≫
        (tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ lunit (unitObj B ⊗ Z) ≫
        (lunitNat (lunit (unitObj B) ⊗ₘ 𝟙 Z)).hom ≫
        lunit ((unitObj B ⊗ unitObj B) ⊗ Z) ◁ (leftTwoUnitor (unitObj B) Z).hom ≫ (α_ _ _ _).inv := by
  have h1 := lunitNat_comp_hom (assoc (unitObj B) (unitObj B) Z) (lunit (unitObj B ⊗ Z))
  have h2 := lunitNat_natural₂ (leftTwoUnitor (unitObj B) Z).hom
  have h3 : tensorLeftHom₁₁ (unitObj B) (leftTwoUnitor (unitObj B) Z).hom =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) (leftTwoUnitor (unitObj B) Z))).hom := by
    simp [tensorLeftHom₁₁]
  rw [h3] at h2
  symm
  calc _ = 𝟙 _ ⊗≫ (tensorLeftComp (unitObj B) (assoc (unitObj B) (unitObj B) Z) (lunit (unitObj B ⊗ Z))).hom ▷
          lunit (unitObj B ⊗ Z) ⊗≫
        (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) (leftTwoUnitor (unitObj B) Z))).inv ▷
            lunit (unitObj B ⊗ Z) ≫
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) (leftTwoUnitor (unitObj B) Z))).hom ▷
            lunit (unitObj B ⊗ Z)) ⊗≫
        (lunitNat (assoc (unitObj B) (unitObj B) Z ≫ lunit (unitObj B ⊗ Z))).hom ⊗≫ 𝟙 _ := by
        rw [← reassoc_of% h2]
        simp only [tensorLeftIso₁₂, Iso.trans_inv, Iso.symm_inv, bicategoricalComp]
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp (unitObj B) (assoc (unitObj B) (unitObj B) Z) (lunit (unitObj B ⊗ Z))).hom ▷
          lunit (unitObj B ⊗ Z) ⊗≫
        (lunitNat (assoc (unitObj B) (unitObj B) Z ≫ lunit (unitObj B ⊗ Z))).hom ⊗≫ 𝟙 _ := by
        rw [inv_hom_whiskerRight]; bicategory
    _ = 𝟙 _ ⊗≫ ((tensorLeftComp (unitObj B) (assoc (unitObj B) (unitObj B) Z) (lunit (unitObj B ⊗ Z))).hom ▷
            lunit (unitObj B ⊗ Z) ≫
          (tensorLeftComp (unitObj B) (assoc (unitObj B) (unitObj B) Z) (lunit (unitObj B ⊗ Z))).inv ▷
            lunit (unitObj B ⊗ Z)) ⊗≫
        (𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).hom ⊗≫
        (lunitNat (assoc (unitObj B) (unitObj B) Z)).hom ▷ lunit (unitObj B ⊗ Z) ⊗≫ 𝟙 _ := by
        rw [h1]; simp only [bicategoricalComp]; bicategory
    _ = _ := by
        rw [hom_inv_whiskerRight]; bicategory

/-- The modification axiom of `λ` read for the INVERSE component whiskered on the right: `λ_{X,Y}⁻¹ ▷ (f ⊗ g) =
(TgtNat f g)⁻¹ ; ((I ⊗ f) ⊗ g) ◁ λ_{X',Y'}⁻¹ ; SrcNat f g` (from `leftTwoUnitor_naturality f g`). -/
theorem leftTwoUnitor_inv_whiskerRight {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (leftTwoUnitor X Y).inv ▷ (f ⊗ₘ g) =
      (leftTwoUnitorTgtNat f g).inv ≫ ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ g) ◁ (leftTwoUnitor X' Y').inv ≫
        (leftTwoUnitorSrcNat f g).hom := by
  have hiso : whiskerRightIso (leftTwoUnitor X Y) (f ⊗ₘ g) =
      (leftTwoUnitorSrcNat f g).symm ≪≫ whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ g) (leftTwoUnitor X' Y') ≪≫
        leftTwoUnitorTgtNat f g := by
    ext
    simp only [whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    rw [leftTwoUnitor_naturality f g, Iso.inv_hom_id_assoc]
  have := congrArg Iso.inv hiso
  simpa only [whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc] using this

/-- The same for `μ`. -/
theorem middleTwoUnitor_inv_whiskerRight {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (middleTwoUnitor X Y).inv ▷ (f ⊗ₘ g) =
      (middleTwoUnitorTgtNat f g).inv ≫ ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ g) ◁ (middleTwoUnitor X' Y').inv ≫
        (middleTwoUnitorSrcNat f g).hom := by
  have hiso : whiskerRightIso (middleTwoUnitor X Y) (f ⊗ₘ g) =
      (middleTwoUnitorSrcNat f g).symm ≪≫ whiskerLeftIso ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ g) (middleTwoUnitor X' Y') ≪≫
        middleTwoUnitorTgtNat f g := by
    ext
    simp only [whiskerRightIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    rw [middleTwoUnitor_naturality f g, Iso.inv_hom_id_assoc]
  have := congrArg Iso.inv hiso
  simpa only [whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc] using this

/-- **(B) the region (R1)**: after the heads, the (U1) side continues with `L_{L_I⊗Z} ; L_{(I⊗I)⊗Z} ◁ λ_{I,Z}` (inside `a_{I,I⊗I,Z} ◁`)
and `λ_{I⊗I,Z}⁻¹ ▷ a_{I,I,Z} ▷ K`; the modification axiom of `λ` at `(L_I, 𝟙 Z)` turns this into the (U2) side's
`a_{(U_I,L_I,U_Z)}⁻¹ ▷ K` followed by `λ_{I,Z}⁻¹`, the source-naturality `L_{L_I} ⊗ Z` and `λ_{I,Z}` (`PAPER_T2.md` §2 (B)). -/
theorem kelly_R1_lambdaMu (Z : B) :
    assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ◁ (lunitNat (lunit (unitObj B) ⊗ₘ 𝟙 Z)).hom ≫
        assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ◁
          (lunit ((unitObj B ⊗ unitObj B) ⊗ Z) ◁ (leftTwoUnitor (unitObj B) Z).hom) ≫
        (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
        ((leftTwoUnitor (unitObj B ⊗ unitObj B) Z).inv ▷ assoc (unitObj B) (unitObj B) Z) ▷ lunit (unitObj B ⊗ Z) =
      (α_ _ _ _).inv ≫ (assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ lunit (unitObj B ⊗ Z) ≫
        (α_ _ _ _).hom ≫
        ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).inv ≫
        (whiskerNatRight (lunitNat (lunit (unitObj B))) (𝟙 Z)).hom ≫
        (lunit (unitObj B ⊗ unitObj B) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom ≫ (α_ _ _ _).inv := by
  calc _ = 𝟙 _ ⊗≫ assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ◁ (lunitNat (lunit (unitObj B) ⊗ₘ 𝟙 Z)).hom ⊗≫
        ((assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ≫ lunit ((unitObj B ⊗ unitObj B) ⊗ Z)) ◁
            (leftTwoUnitor (unitObj B) Z).hom ≫
          (leftTwoUnitor (unitObj B ⊗ unitObj B) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z ≫ lunit (unitObj B ⊗ Z))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ◁ (lunitNat (lunit (unitObj B) ⊗ₘ 𝟙 Z)).hom ⊗≫
        ((leftTwoUnitor (unitObj B ⊗ unitObj B) Z).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) ≫
          (lunit (unitObj B ⊗ unitObj B) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ◁ (lunitNat (lunit (unitObj B) ⊗ₘ 𝟙 Z)).hom ≫
          assoc (unitObj B) (unitObj B ⊗ unitObj B) Z ◁ (lunitNat (lunit (unitObj B) ⊗ₘ 𝟙 Z)).inv) ⊗≫
        (assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ lunit (unitObj B ⊗ Z) ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).inv ⊗≫
        (whiskerNatRight (lunitNat (lunit (unitObj B))) (𝟙 Z)).hom ⊗≫
        (lunit (unitObj B ⊗ unitObj B) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom ⊗≫ 𝟙 _ := by
        rw [leftTwoUnitor_inv_whiskerRight]
        simp only [leftTwoUnitorTgtNat, leftTwoUnitorSrcNat, compNat, Iso.trans_inv, Iso.symm_inv,
          whiskerRightIso_inv, whiskerLeftIso_inv, bicategoricalComp]
        bicategory
    _ = _ := by
        rw [whiskerLeft_hom_inv]; bicategory

/-- **(C1)** the source-naturality of `λ` at `(L_I, 𝟙 Z)` is `θ₁ ⊗ U_Z` whiskered by `L_I ⊗ U_Z`: `L_{L_I} = θ₁ ▷ L_I`
(`whiskerRight_rightCancel`), the library's `whiskerNatRight_id_hom` (`WhiskerNatLean`: `wNR n (𝟙 W)` between the tensorators) and the
naturality of `tensorRightComp` in its first 1-cell. -/
theorem whiskerNatRight_lunitNat_lunit_unit (Z : B) :
    (whiskerNatRight (lunitNat (lunit (unitObj B))) (𝟙 Z)).hom =
      (tensorFun B).map₂ (unitorsAgreeStep₁.hom ×ₘ 𝟙 (𝟙 Z)) ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) := by
  have hθ : (lunitNat (lunit (unitObj B))).hom = unitorsAgreeStep₁.hom ▷ lunit (unitObj B) :=
    (Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B))
      (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B))
      ((lunitEquiv B).app (unitObj B)).left_triangle_hom (lunitNat (lunit (unitObj B))).hom).symm
  rw [whiskerNatRight_id_hom, hθ, ← tensorRightComp_natural_left_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **(C2)** `θ₂ ⊗ U_Z` through the two `tensorRightIso₁₂`: `(a_{I,I,I} ⊗ Z) ◁ (θ₁ ⊗ U_Z) ; (tRI λ_{I,I} Z)⁻¹ = (tRI μ_{I,I} Z)⁻¹ ; (θ₂⁻¹ ⊗ U_Z)`
(the naturality of `tensorRightComp` in its second 1-cell and `unitorsAgreeStep₂_inv`). -/
theorem tensorRightIso₁₂_unitorsAgreeStep₂_inv (Z : B) :
    (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (tensorFun B).map₂ (unitorsAgreeStep₁.hom ×ₘ 𝟙 (𝟙 Z)) ≫
        (tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv =
      (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) (unitObj B)) Z).inv ≫
        (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 Z)) := by
  simp only [tensorRightIso₁₂, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc]
  rw [tensorRightComp_natural_right_assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp,
    unitorsAgreeStep₂_inv]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- **(C') the unit-of-unit region**: on the (U1) side `(a_{I,I,I} ⊗ Z) ◁ (L_{L_I} ⊗ Z) ; (λ_{I,I} ⊗ Z)⁻¹` is the (U2) side's
`(μ_{I,I} ⊗ Z)⁻¹` followed by `(θ₂ ⊗ U_Z)⁻¹` (`PAPER_T2.md` §2 (C)). -/
theorem kelly_unitUnit_lambdaMu (Z : B) :
    (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (whiskerNatRight (lunitNat (lunit (unitObj B))) (𝟙 Z)).hom ≫
        (α_ _ _ _).inv ≫
        (tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) =
      (α_ _ _ _).inv ≫
        (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) ≫
        (tensorFun B).map₂ (unitorsAgreeStep₂.inv ×ₘ 𝟙 (𝟙 Z)) ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) := by
  rw [whiskerNatRight_lunitNat_lunit_unit]
  calc _ = 𝟙 _ ⊗≫ ((assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁
          (tensorFun B).map₂ (unitorsAgreeStep₁.hom ×ₘ 𝟙 (𝟙 Z)) ≫
        (tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv) ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) := by
        bicategory
    _ = _ := by
        rw [tensorRightIso₁₂_unitorsAgreeStep₂_inv]; bicategory


/-- `θ₂⁻¹ = υ_I⁻¹ ⊗ U_I` (from SU2's `unitorsAgreeStep₂_hom_eq`, the case `Z = I` of the identity). -/
theorem unitorsAgreeStep₂_inv_eq :
    (unitorsAgreeStep₂ (B := B)).inv = (tensorFun B).map₂ (unitorsAgreeInv ×ₘ 𝟙 (𝟙 ((unitObj B)))) := by
  have h : unitorsAgreeStep₂ (B := B) =
      (tensorFun B).map₂Iso (Iso.prod unitorsAgreeIso (Iso.refl (𝟙 ((unitObj B))))) := by
    ext; rw [unitorsAgreeStep₂_hom_eq]; simp
  rw [h]; simp

/-- The naturality of `a` at the 2-cell `(υ_I⁻¹, 1, 1)` (`naturality_naturality` of the associator; `assocNat_natural_fst`'s pattern). -/
theorem assocNat_natural_unitorsAgreeInv (Z : B) :
    (tensorFun B).map₂ ((tensorFun B).map₂ (unitorsAgreeInv ×ₘ 𝟙 (𝟙 ((unitObj B)))) ×ₘ 𝟙 (𝟙 Z)) ▷ (assoc (unitObj B) (unitObj B) Z) ≫ (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom =
      (assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorFun B).map₂ (unitorsAgreeInv ×ₘ 𝟙 (𝟙 ((unitObj B)) ⊗ₘ 𝟙 Z)) := by
  have e : (tensorFun B).map₂ (𝟙 (𝟙 ((unitObj B))) ×ₘ 𝟙 (𝟙 Z)) = 𝟙 (𝟙 ((unitObj B)) ⊗ₘ 𝟙 Z) :=
    (tensorFun B).map₂_id (𝟙 ((unitObj B)) ×ₘ 𝟙 Z)
  have h : (tensorFun B).map₂ ((tensorFun B).map₂ (unitorsAgreeInv ×ₘ 𝟙 (𝟙 ((unitObj B)))) ×ₘ 𝟙 (𝟙 Z)) ▷ (assoc (unitObj B) (unitObj B) Z) ≫ (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom =
      (assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorFun B).map₂ (unitorsAgreeInv ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 ((unitObj B))) ×ₘ 𝟙 (𝟙 Z))) :=
    (assocEquiv B).hom.naturality_naturality (a := ((unitObj B) ⊗ (unitObj B), (unitObj B), Z)) (b := ((unitObj B), (unitObj B), Z))
      (f := runit ((unitObj B)) ×ₘ (𝟙 ((unitObj B)) ×ₘ 𝟙 Z)) (g := lunit ((unitObj B)) ×ₘ (𝟙 ((unitObj B)) ×ₘ 𝟙 Z))
      (unitorsAgreeInv ×ₘ (𝟙 (𝟙 ((unitObj B))) ×ₘ 𝟙 (𝟙 Z)))
  rw [e] at h
  exact h

/-- `υ_I⁻¹ ⊗ −` commutes with the unit constraint `tensorIdRight` (`map₂` functoriality). -/
theorem map₂_unitorsAgreeInv_tensorIdRight (Z : B) :
    (tensorFun B).map₂ (unitorsAgreeInv ×ₘ 𝟙 (𝟙 ((unitObj B)) ⊗ₘ 𝟙 Z)) ≫ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom = (tensorIdRight (runit (unitObj B)) (unitObj B) Z).hom ≫ ((tensorFun B).map₂ (unitorsAgreeInv (B := B) ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)))) := by
  simp only [tensorIdRight, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- **(D) the tails**: `(θ₂ ⊗ Z)⁻¹ ▷ a_{I,I,Z} ; a_{(L_I,U_I,U_Z)} ; a' ◁ ι = a_{(R_I,U_I,U_Z)} ; a' ◁ ι ; a' ◁ (υ_I⁻¹ ⊗ U_{I⊗Z})`
(`θ₂ = υ_I ⊗ U_I`, the naturality of `a` at `(υ_I⁻¹, 1, 1)`, `map₂` interchange; `PAPER_T2.md` §2 (D)). -/
theorem kelly_tails_lambdaMu (Z : B) :
    ((tensorFun B).map₂ ((unitorsAgreeStep₂ (B := B)).inv ×ₘ 𝟙 (𝟙 Z))) ▷ (assoc (unitObj B) (unitObj B) Z) ≫ (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom = (assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (runit (unitObj B)) (unitObj B) Z).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ ((tensorFun B).map₂ (unitorsAgreeInv (B := B) ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)))) := by
  rw [unitorsAgreeStep₂_inv_eq, reassoc_of% (assocNat_natural_unitorsAgreeInv Z), ← whiskerLeft_comp,
    map₂_unitorsAgreeInv_tensorIdRight, whiskerLeft_comp]

/-- The common prefix of the two sides of (K) after (A), (B), (C'): `(a₁⊗Z) ◁ a₂ ◁ ((I⊗a₃) ◁ N⁻¹)`, `(a₁⊗Z) ◁ a₂ ◁ (tLI⁻¹ ▷ K)`,
`(a₁⊗Z) ◁ (a_{(U_I,L_I,U_Z)}⁻¹ ▷ K)`, `(a₁⊗Z) ◁ (x ◁ λ_{I,Z}⁻¹)`, `tRI_μ⁻¹ ▷ (L_I⊗Z)`, `((R_I⊗I)⊗Z) ◁ λ_{I,Z}`, an isomorphism. -/
def kellyPre (Z : B) : (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ≅ (((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ≫ ((assoc (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ Z)))) :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) (whiskerLeftIso (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) (lunitNat (lunit (unitObj B ⊗ Z))).symm)) ≪⊗≫
  whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) (whiskerLeftIso (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) (whiskerRightIso (tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).symm (lunit (unitObj B ⊗ Z)))) ≪⊗≫
  whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) (whiskerRightIso (assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).symm (lunit (unitObj B ⊗ Z))) ≪⊗≫
  whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z) (leftTwoUnitor (unitObj B) Z).symm) ≪⊗≫
  whiskerRightIso (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) (unitObj B)) Z).symm (lunit (unitObj B) ⊗ₘ 𝟙 Z) ≪⊗≫ whiskerLeftIso ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) (leftTwoUnitor (unitObj B) Z)

/-- **The (U1) side of (K) in normal form**: the heads (A), the region (R1) (B) and the unit-of-unit region (C') bring it to
`kellyPre ; (θ₂ ⊗ Z)⁻¹ ▷ a₃ ▷ K ; tail₁ ▷ K ; (a' ◁ λ_{I,I⊗Z}) ▷ K ; T ◁ N⁻¹`. -/
theorem kelly_left_lambdaMu (Z : B) :
    ((𝟙 ((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ (lunitNat (assoc (unitObj B) (unitObj B) Z)).hom ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((leftTwoUnitor (unitObj B ⊗ unitObj B) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z)) ⊗≫ (tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z) ⊗≫
        ((assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom)) ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv =
      (kellyPre Z).hom ≫ (𝟙 _ ⊗≫ (((tensorFun B).map₂ ((unitorsAgreeStep₂ (B := B)).inv ×ₘ 𝟙 (𝟙 Z))) ▷ (assoc (unitObj B) (unitObj B) Z) ≫ (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫
        ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) := by
  calc _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv ≫ (𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).hom ≫ (α_ _ _ _).inv ≫ (lunitNat (assoc (unitObj B) (unitObj B) Z)).hom ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (((leftTwoUnitor (unitObj B ⊗ unitObj B) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z)) ▷ (lunit (unitObj B ⊗ Z))) ⊗≫ ((tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z)) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ⊗≫
        ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        rw [whiskerLeft_inv_hom_assoc]; simp only [bicategoricalComp]; bicategory
    _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv ≫ (α_ _ _ _).inv ≫ (tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z)) ≫ (lunitNat (lunit (unitObj B) ⊗ₘ 𝟙 Z)).hom ≫ (lunit ((unitObj B ⊗ unitObj B) ⊗ Z)) ◁ (leftTwoUnitor (unitObj B) Z).hom ≫ (α_ _ _ _).inv) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (((leftTwoUnitor (unitObj B ⊗ unitObj B) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z)) ▷ (lunit (unitObj B ⊗ Z))) ⊗≫ ((tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z)) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ⊗≫
        ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        rw [kelly_head_lambdaMu]
    _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ (lunitNat (lunit (unitObj B) ⊗ₘ 𝟙 Z)).hom ≫ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((lunit ((unitObj B ⊗ unitObj B) ⊗ Z)) ◁ (leftTwoUnitor (unitObj B) Z).hom) ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
          ((leftTwoUnitor (unitObj B ⊗ unitObj B) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z)) ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        ((tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z)) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫
        (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        simp only [bicategoricalComp]; bicategory
    _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((α_ _ _ _).inv ≫ (assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ (lunit (unitObj B ⊗ Z)) ≫ (α_ _ _ _).hom ≫ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).inv ≫ (whiskerNatRight (lunitNat (lunit (unitObj B))) (𝟙 Z)).hom ≫
          (lunit (unitObj B ⊗ unitObj B) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom ≫ (α_ _ _ _).inv) ⊗≫
        ((tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z)) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫
        (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        rw [kelly_R1_lambdaMu]
    _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (whiskerNatRight (lunitNat (lunit (unitObj B))) (𝟙 Z)).hom ⊗≫
        (((assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ≫ (lunit (unitObj B ⊗ unitObj B) ⊗ₘ 𝟙 Z)) ◁ (leftTwoUnitor (unitObj B) Z).hom ≫ (tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ ((assoc (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ Z)))) ⊗≫
        (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        simp only [bicategoricalComp]; bicategory
    _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (whiskerNatRight (lunitNat (lunit (unitObj B))) (𝟙 Z)).hom ⊗≫
        ((tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom) ⊗≫
        (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        rw [whisker_exchange (tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv (leftTwoUnitor (unitObj B) Z).hom]
    _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).inv) ⊗≫
        ((assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (whiskerNatRight (lunitNat (lunit (unitObj B))) (𝟙 Z)).hom ≫ (α_ _ _ _).inv ≫ (tensorRightIso₁₂ (leftTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z)) ⊗≫ ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom ⊗≫
        (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        simp only [bicategoricalComp]; bicategory
    _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).inv) ⊗≫
        ((α_ _ _ _).inv ≫ (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((tensorFun B).map₂ ((unitorsAgreeStep₂ (B := B)).inv ×ₘ 𝟙 (𝟙 Z))) ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z)) ⊗≫ ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom ⊗≫
        (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        rw [kelly_unitUnit_lambdaMu]
    _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).inv) ⊗≫ (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) ⊗≫
        (((tensorFun B).map₂ ((unitorsAgreeStep₂ (B := B)).inv ×ₘ 𝟙 (𝟙 Z))) ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom) ⊗≫
        (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        simp only [bicategoricalComp]; bicategory
    _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).inv) ⊗≫ (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) ⊗≫
        (((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom ≫ ((tensorFun B).map₂ ((unitorsAgreeStep₂ (B := B)).inv ×ₘ 𝟙 (𝟙 Z))) ▷ ((assoc (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ Z)))) ⊗≫
        (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
        rw [← whisker_exchange (((tensorFun B).map₂ ((unitorsAgreeStep₂ (B := B)).inv ×ₘ 𝟙 (𝟙 Z))) : ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ⟶ ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z)) (leftTwoUnitor (unitObj B) Z).hom]
    _ = _ := by
        simp only [kellyPre, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom]
        bicategory

/-- **The (U2) side of (K) in normal form**: `kellyPre ; tail₂ ▷ K ; (a' ◁ μ_{I,I⊗Z}) ▷ K`. -/
theorem kelly_right_lambdaMu (Z : B) :
    𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv ⊗≫
      ((assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ (tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ≫
        ((assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ⊗≫ (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (assoc (unitObj B) (unitObj B) Z) ⊗≫ ((assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (runit (unitObj B)) (unitObj B) Z).hom)) ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫
      𝟙 ((pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ≫ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z)) ≫ (lunit (unitObj B ⊗ Z)))) =
    (kellyPre Z).hom ≫ (𝟙 _ ⊗≫ ((assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (runit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ 𝟙 ((pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ≫ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z)) ≫ (lunit (unitObj B ⊗ Z))))) := by
  calc _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        ((tensorRightIso₁₂ (middleTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ ((assoc (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ Z))) ≫ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).inv ≫ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom) ⊗≫
        ((assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (runit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ 𝟙 ((pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ≫ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z)) ≫ (lunit (unitObj B ⊗ Z)))) := by
        rw [whiskerLeft_inv_hom]; simp only [bicategoricalComp]; bicategory
    _ = 𝟙 (((pentSrc (unitObj B) (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ (unitObj B ⊗ Z)))) ≫ (lunit (unitObj B ⊗ Z))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ (assoc (unitObj B) (unitObj B ⊗ unitObj B) Z) ◁ ((tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor (unitObj B) Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ◁ ((assocNat (𝟙 (unitObj B)) (lunit (unitObj B)) (𝟙 Z)).inv ▷ (lunit (unitObj B ⊗ Z))) ⊗≫
        (((assoc (unitObj B) (unitObj B) (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ⊗ₘ 𝟙 Z)) ◁ (leftTwoUnitor (unitObj B) Z).inv ≫ (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) (unitObj B)) Z).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 Z) ≫ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ◁ (leftTwoUnitor (unitObj B) Z).hom) ⊗≫
        ((assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (runit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ 𝟙 ((pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ≫ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z)) ≫ (lunit (unitObj B ⊗ Z)))) := by
        rw [← whisker_exchange_assoc (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) (unitObj B)) Z).inv (leftTwoUnitor (unitObj B) Z).inv]
    _ = _ := by
        simp only [kellyPre, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom]
        bicategory

/-- The structural prefix of the residual: `α⁻¹ ; tail₂ ▷ K ; α`, an isomorphism. -/
def kellyTailPre (Z : B) : (((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 Z) ≫ ((assoc (unitObj B) (unitObj B) Z) ≫ (lunit (unitObj B ⊗ Z)))) ≅ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ≫ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B ⊗ Z)) ≫ (lunit (unitObj B ⊗ Z)))) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ((assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)) ≪≫ whiskerLeftIso (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) (tensorIdRight (runit (unitObj B)) (unitObj B) Z)) (lunit (unitObj B ⊗ Z)) ≪≫ α_ _ _ _

/-- The structural suffix of the residual: `a' ◁ α ; α⁻¹`. -/
def kellyTailSuf (Z : B) : ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ≫ (((assoc (unitObj B) (unitObj B) (unitObj B ⊗ Z)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z))) ≫ (lunit (unitObj B ⊗ Z)))) ≅ ((pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ≫ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z)) ≫ (lunit (unitObj B ⊗ Z)))) :=
  whiskerLeftIso (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) (α_ _ _ _) ≪≫ (α_ _ _ _).symm

/-- `N⁻¹ = (θ₁^{I⊗Z})⁻¹ ▷ K`: the right cancellation along `K = L_{I⊗Z}` whiskered back is the cell (`whiskerRight_rightCancel`). -/
theorem lunitNat_lunit_inv_eq_rightCancelIso_inv_whiskerRight (Z : B) :
    (lunitNat (lunit (unitObj B ⊗ Z))).inv = (Bicategory.rightCancelIso (e := lunit (unitObj B ⊗ Z)) (e' := lunitInv (unitObj B ⊗ Z)) (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ Z)) (lunitNat (lunit (unitObj B ⊗ Z)))).inv ▷ (lunit (unitObj B ⊗ Z)) := by
  exact (Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ Z)) (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) ((unitObj B) ⊗ Z))
    ((lunitEquiv B).app ((unitObj B) ⊗ Z)).left_triangle_hom (lunitNat (lunit (unitObj B ⊗ Z))).inv).symm

/-- `(υ_I ⊗ U_{I⊗Z}) ; (υ_I⁻¹ ⊗ U_{I⊗Z}) = 𝟙`. -/
theorem map₂_unitorsAgree_comp_inv_tensorUnit (Z : B) : ((tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)) : (lunit (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ Z)) ⟶ (runit (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ Z))))) ≫ ((tensorFun B).map₂ (unitorsAgreeInv (B := B) ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)))) = 𝟙 _ := by
  rw [← PrelaxFunctor.map₂_comp, show ((unitorsAgree ×ₘ 𝟙 (𝟙 ((unitObj B) ⊗ Z)) : (lunit ((unitObj B)) ×ₘ 𝟙 ((unitObj B) ⊗ Z)) ⟶ (runit ((unitObj B)) ×ₘ 𝟙 ((unitObj B) ⊗ Z))) ≫
      (unitorsAgreeInv (B := B) ×ₘ 𝟙 (𝟙 ((unitObj B) ⊗ Z)))) = 𝟙 _ from Prod.ext (by simp) (by simp), PrelaxFunctor.map₂_id]

/-- **The unit identity `λ/μ/υ` at the strand `I ⊗ Z`** (`PAPER_T2.md` §2, step 1): (K) with the two unit equations, both sides in
normal form (`kelly_left_lambdaMu`, `kelly_right_lambdaMu`), the common prefix `kellyPre` and the tails (D) cancelled, the residual read
as `θ₂^{I⊗Z} ▷ K = (υ_I ⊗ U_{I⊗Z}) ▷ K` (with `N⁻¹ = (θ₁^{I⊗Z})⁻¹ ▷ K`), and the right whiskering by the equivalence `K = L_{I⊗Z}`
cancelled (`rightCancel_whiskerRight`). This is the landed statement `unit_identity_lambda_mu_upsilon` at `Z := I ⊗ Z`, term for term. -/
theorem unit_identity_lambda_mu_upsilon_tensorUnit (Z : B) :
    (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom ≫ (assoc (unitObj B) (unitObj B) (unitObj B ⊗ Z)) ◁ (Bicategory.rightCancelIso (e := lunit (unitObj B ⊗ Z)) (e' := lunitInv (unitObj B ⊗ Z)) (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ Z)) (lunitNat (lunit (unitObj B ⊗ Z)))).inv ≫ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).inv = ((tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)) : (lunit (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ Z)) ⟶ (runit (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ Z))))) := by
  have hK : (kellyPre Z).hom ≫ (𝟙 _ ⊗≫ (((tensorFun B).map₂ ((unitorsAgreeStep₂ (B := B)).inv ×ₘ 𝟙 (𝟙 Z))) ▷ (assoc (unitObj B) (unitObj B) Z) ≫ (assocNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (lunit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫
        ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv) =
      (kellyPre Z).hom ≫ (𝟙 _ ⊗≫ ((assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (runit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ 𝟙 ((pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ≫ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z)) ≫ (lunit (unitObj B ⊗ Z))))) :=
    (kelly_left_lambdaMu Z).symm.trans
      ((kelly_K_lambdaMu Z (unit_IYZW ((unitObj B)) ((unitObj B)) Z) (unit_XIZW ((unitObj B)) ((unitObj B)) Z)).trans (kelly_right_lambdaMu Z))
  have h1 := (cancel_epi (kellyPre Z).hom).mp hK
  rw [kelly_tails_lambdaMu] at h1
  have h2 : (kellyTailPre Z).hom ≫
        (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (((tensorFun B).map₂ (unitorsAgreeInv (B := B) ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)))) ▷ (lunit (unitObj B ⊗ Z)) ≫ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ≫ (α_ _ _ _).hom ≫ (assoc (unitObj B) (unitObj B) (unitObj B ⊗ Z)) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv ≫ (α_ _ _ _).inv) ≫
        (kellyTailSuf Z).hom =
      (kellyTailPre Z).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ ((middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom ▷ (lunit (unitObj B ⊗ Z))) ≫ (kellyTailSuf Z).hom := by
    calc _ = 𝟙 _ ⊗≫ ((assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (runit (unitObj B)) (unitObj B) Z).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ ((tensorFun B).map₂ (unitorsAgreeInv (B := B) ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z))))) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ (pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv := by
          simp only [kellyTailPre, kellyTailSuf, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
            bicategoricalComp]
          bicategory
      _ = 𝟙 _ ⊗≫ ((assocNat (runit (unitObj B)) (𝟙 (unitObj B)) (𝟙 Z)).hom ≫ (assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (tensorIdRight (runit (unitObj B)) (unitObj B) Z).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ ((assoc (unitObj B ⊗ unitObj B) (unitObj B) Z) ◁ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (lunit (unitObj B ⊗ Z)) ⊗≫ 𝟙 ((pentTgt (unitObj B) (unitObj B) (unitObj B) Z) ≫ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B ⊗ Z)) ≫ (lunit (unitObj B ⊗ Z)))) := h1
      _ = _ := by
          simp only [kellyTailPre, kellyTailSuf, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
            bicategoricalComp]
          bicategory
  have h3 := (cancel_mono (kellyTailSuf Z).hom).mp ((cancel_epi (kellyTailPre Z).hom).mp h2)
  have h6 : ((tensorFun B).map₂ (unitorsAgreeInv (B := B) ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)))) ▷ (lunit (unitObj B ⊗ Z)) ≫ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ≫ (α_ _ _ _).hom ≫ (assoc (unitObj B) (unitObj B) (unitObj B ⊗ Z)) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv ≫ (α_ _ _ _).inv = (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom ▷ (lunit (unitObj B ⊗ Z)) :=
    (Bicategory.leftCancel_whiskerLeft (assocCounit ((unitObj B) ⊗ (unitObj B)) ((unitObj B)) Z) _).symm.trans
      ((congrArg (Bicategory.leftCancel (assocCounit ((unitObj B) ⊗ (unitObj B)) ((unitObj B)) Z)) h3).trans
        (Bicategory.leftCancel_whiskerLeft _ _))
  have h7 : ((leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom ≫ (assoc (unitObj B) (unitObj B) (unitObj B ⊗ Z)) ◁ (Bicategory.rightCancelIso (e := lunit (unitObj B ⊗ Z)) (e' := lunitInv (unitObj B ⊗ Z)) (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ Z)) (lunitNat (lunit (unitObj B ⊗ Z)))).inv ≫ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).inv) ▷ (lunit (unitObj B ⊗ Z)) = ((tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)) : (lunit (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ Z)) ⟶ (runit (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ Z))))) ▷ (lunit (unitObj B ⊗ Z)) := by
    calc _ = (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ≫ (α_ _ _ _).hom ≫ (assoc (unitObj B) (unitObj B) (unitObj B ⊗ Z)) ◁ ((Bicategory.rightCancelIso (e := lunit (unitObj B ⊗ Z)) (e' := lunitInv (unitObj B ⊗ Z)) (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ Z)) (lunitNat (lunit (unitObj B ⊗ Z)))).inv ▷ (lunit (unitObj B ⊗ Z))) ≫ (α_ _ _ _).inv ≫ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).inv ▷ (lunit (unitObj B ⊗ Z)) := by
          bicategory
      _ = (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ≫ (α_ _ _ _).hom ≫ (assoc (unitObj B) (unitObj B) (unitObj B ⊗ Z)) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv ≫ (α_ _ _ _).inv ≫ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).inv ▷ (lunit (unitObj B ⊗ Z)) := by
          rw [lunitNat_lunit_inv_eq_rightCancelIso_inv_whiskerRight]
      _ = (((tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)) : (lunit (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ Z)) ⟶ (runit (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ Z))))) ▷ (lunit (unitObj B ⊗ Z)) ≫ ((tensorFun B).map₂ (unitorsAgreeInv (B := B) ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)))) ▷ (lunit (unitObj B ⊗ Z))) ≫ (leftTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ≫ (α_ _ _ _).hom ≫ (assoc (unitObj B) (unitObj B) (unitObj B ⊗ Z)) ◁ (lunitNat (lunit (unitObj B ⊗ Z))).inv ≫ (α_ _ _ _).inv ≫
            (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).inv ▷ (lunit (unitObj B ⊗ Z)) := by
          rw [← comp_whiskerRight, map₂_unitorsAgree_comp_inv_tensorUnit, id_whiskerRight, Category.id_comp]
      _ = ((tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 (unitObj B ⊗ Z)) : (lunit (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ Z)) ⟶ (runit (unitObj B) ×ₘ 𝟙 (unitObj B ⊗ Z))))) ▷ (lunit (unitObj B ⊗ Z)) ≫ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).hom ▷ (lunit (unitObj B ⊗ Z)) ≫ (middleTwoUnitor (unitObj B) (unitObj B ⊗ Z)).inv ▷ (lunit (unitObj B ⊗ Z)) := by
          simp only [Category.assoc]; rw [reassoc_of% h6]
      _ = _ := by rw [hom_inv_whiskerRight, Category.comp_id]
  exact (Bicategory.rightCancel_whiskerRight (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ Z)) _).symm.trans
    ((congrArg (Bicategory.rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ Z))) h7).trans (Bicategory.rightCancel_whiskerRight (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ Z)) _))


/-! ## Step 2: transport along `L_Z : I ⊗ Z → Z` (`PAPER_T2.md` §3) -/

/-- `L_{U_I} = ι_{I,I} ▷ L_I ; λ° ; ρ°⁻¹` (`StrongTrans.naturality_id` of `L`; the unit constraint of `I ⊗ −` is `ι` by `tensorLeft_mapId`). -/
theorem lunitNat_unit_hom :
    (lunitNat (𝟙 ((unitObj B)))).hom =
      ((tensorFun B).mapId ((unitObj B), (unitObj B))).hom ▷ lunit ((unitObj B)) ≫ (λ_ (lunit ((unitObj B)))).hom ≫ (ρ_ (lunit ((unitObj B)))).inv := by
  have h := (lunitEquiv B).hom.naturality_id ((unitObj B))
  have e : (leftUnitSource B (tensorFun B) ((unitObj B))).mapId ((unitObj B)) = (tensorFun B).mapId ((unitObj B), (unitObj B)) := tensorLeft_mapId ((unitObj B)) ((unitObj B))
  rw [e, Pseudofunctor.id_mapId, Iso.refl_hom] at h
  exact (show (lunitNat (𝟙 ((unitObj B)))).hom = (lunitNat (𝟙 ((unitObj B)))).hom ≫ lunit ((unitObj B)) ◁ 𝟙 (𝟙 ((unitObj B))) by
    rw [Bicategory.whiskerLeft_id, Category.comp_id]).trans h

/-- `R_{U_I} = ι_{I,I} ▷ R_I ; λ° ; ρ°⁻¹`. -/
theorem runitNat_unit_hom :
    (runitNat (𝟙 ((unitObj B)))).hom =
      ((tensorFun B).mapId ((unitObj B), (unitObj B))).hom ▷ runit ((unitObj B)) ≫ (λ_ (runit ((unitObj B)))).hom ≫ (ρ_ (runit ((unitObj B)))).inv := by
  have h := (runitEquiv B).hom.naturality_id ((unitObj B))
  have e : (rightUnitSource B (tensorFun B) ((unitObj B))).mapId ((unitObj B)) = (tensorFun B).mapId ((unitObj B), (unitObj B)) := tensorRight_mapId ((unitObj B)) ((unitObj B))
  rw [e, Pseudofunctor.id_mapId, Iso.refl_hom] at h
  exact (show (runitNat (𝟙 ((unitObj B)))).hom = (runitNat (𝟙 ((unitObj B)))).hom ≫ runit ((unitObj B)) ◁ 𝟙 (𝟙 ((unitObj B))) by
    rw [Bicategory.whiskerLeft_id, Category.comp_id]).trans h

/-- **(G2a)** `υ_I` commutes with the unit cells `L_{U_I}`, `R_{U_I}`: `(U_I ⊗ U_I) ◁ υ_I ; R_{U_I} = L_{U_I} ; υ_I ▷ U_I`. -/
theorem unitorsAgree_unitNat :
    (𝟙 ((unitObj B)) ⊗ₘ 𝟙 ((unitObj B))) ◁ unitorsAgree ≫ (runitNat (𝟙 ((unitObj B)))).hom =
      (lunitNat (𝟙 ((unitObj B)))).hom ≫ unitorsAgree ▷ 𝟙 ((unitObj B)) := by
  rw [lunitNat_unit_hom, runitNat_unit_hom, whisker_exchange_assoc]
  bicategory

/-- **(G2)** `υ_I ⊗ −` is a modification in the strand: for `g : Y → Y'`,
`((U_I ⊗ U_I) ⊗ g) ◁ (υ_I ⊗ U_{Y'}) ; wNR R_{U_I} g = wNR L_{U_I} g ; (υ_I ⊗ U_Y) ▷ (U_I ⊗ g)` (`map₂` functoriality and (G2a)). -/
theorem unitorsAgree_tensor_natural {Y Y' : B} (g : Y ⟶ Y') :
    ((𝟙 ((unitObj B)) ⊗ₘ 𝟙 ((unitObj B))) ⊗ₘ g) ◁ (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 Y')) ≫
        (whiskerNatRight (runitNat (𝟙 ((unitObj B)))) g).hom =
      (whiskerNatRight (lunitNat (𝟙 ((unitObj B)))) g).hom ≫
        (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 ((unitObj B)) ⊗ₘ g) := by
  have hw : ((tensorFun B).mapComp (lunit ((unitObj B)) ×ₘ 𝟙 Y) (𝟙 ((unitObj B)) ×ₘ g)).hom ≫
        (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 ((unitObj B)) ⊗ₘ g) =
      (tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 ((unitObj B)) ×ₘ g)) ≫
        ((tensorFun B).mapComp (runit ((unitObj B)) ×ₘ 𝟙 Y) (𝟙 ((unitObj B)) ×ₘ g)).hom := by
    rw [(tensorFun B).map₂_whisker_right]; simp
  simp only [whiskerNatRight, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, ← PrelaxFunctor.map₂_comp_assoc, hw,
    ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine congrArg _ (Prod.ext ?_ ?_)
  · simpa using unitorsAgree_unitNat (B := B)
  · simp

/-- **(F)** `θ₁` is natural in its strand: for `g : Y → Y'`, with `θ₁^Y = L_{L_Y} / L_Y`,
`(U_I ⊗ (U_I ⊗ g)) ◁ θ₁^{Y'} ; L_{U_I ⊗ g} = wNL (𝟙 I) L_g ; θ₁^Y ▷ (U_I ⊗ g)`. Proof: whisker by the equivalence `L_{Y'}` and cancel
(`rightCancel_whiskerRight`); both sides become `tLC ▷ L_{Y'} ; L_{(U_I ⊗ g) ⊙ L_{Y'}} ; α⁻¹` by `θ₁ ▷ L = L_L`, the composite law of
`L` at `(U_I ⊗ g, L_{Y'})` and at `(L_Y, g)`, the 2-cell naturality of `L` at `L_g`, and `whiskerNatLeft_id_hom`. -/
theorem theta1_natural {Y Y' : B} (g : Y ⟶ Y') :
    (𝟙 ((unitObj B)) ⊗ₘ (𝟙 ((unitObj B)) ⊗ₘ g)) ◁
          (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).hom ≫
        (lunitNat (𝟙 ((unitObj B)) ⊗ₘ g)).hom =
      (whiskerNatLeft (𝟙 ((unitObj B))) (lunitNat g)).hom ≫
        (Bicategory.rightCancelIso (e := lunit Y) (e' := lunitInv Y)
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y) (lunitNat (lunit Y))).hom ▷ (𝟙 ((unitObj B)) ⊗ₘ g) := by
  have hθ' : (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
      (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).hom ▷ lunit Y' =
      (lunitNat (lunit Y')).hom :=
    Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y')
      (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) Y') ((lunitEquiv B).app Y').left_triangle_hom _
  have hθ : (Bicategory.rightCancelIso (e := lunit Y) (e' := lunitInv Y)
      (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y) (lunitNat (lunit Y))).hom ▷ lunit Y =
      (lunitNat (lunit Y)).hom :=
    Bicategory.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y)
      (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) Y) ((lunitEquiv B).app Y).left_triangle_hom _
  have hnat : (tensorFun B).map₂ (𝟙 (𝟙 ((unitObj B))) ×ₘ (lunitNat g).hom) ▷ lunit Y' ≫ (lunitNat (lunit Y ≫ g)).hom =
      (lunitNat ((𝟙 ((unitObj B)) ⊗ₘ g) ≫ lunit Y')).hom ≫ lunit ((unitObj B) ⊗ Y) ◁ (lunitNat g).hom :=
    lunitNat_natural₂ (lunitNat g).hom
  have key : ((𝟙 ((unitObj B)) ⊗ₘ (𝟙 ((unitObj B)) ⊗ₘ g)) ◁
          (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).hom ≫
        (lunitNat (𝟙 ((unitObj B)) ⊗ₘ g)).hom) ▷ lunit Y' =
      ((whiskerNatLeft (𝟙 ((unitObj B))) (lunitNat g)).hom ≫
        (Bicategory.rightCancelIso (e := lunit Y) (e' := lunitInv Y)
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y) (lunitNat (lunit Y))).hom ▷ (𝟙 ((unitObj B)) ⊗ₘ g)) ▷ lunit Y' := by
    calc _ = 𝟙 _ ⊗≫ (𝟙 ((unitObj B)) ⊗ₘ (𝟙 ((unitObj B)) ⊗ₘ g)) ◁
            ((Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
              (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).hom ▷ lunit Y') ⊗≫
          (lunitNat (𝟙 ((unitObj B)) ⊗ₘ g)).hom ▷ lunit Y' ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((tensorLeftComp ((unitObj B)) (𝟙 ((unitObj B)) ⊗ₘ g) (lunit Y')).hom ▷ lunit Y' ≫
            (tensorLeftComp ((unitObj B)) (𝟙 ((unitObj B)) ⊗ₘ g) (lunit Y')).inv ▷ lunit Y') ⊗≫
          (𝟙 ((unitObj B)) ⊗ₘ (𝟙 ((unitObj B)) ⊗ₘ g)) ◁ (lunitNat (lunit Y')).hom ⊗≫
          (lunitNat (𝟙 ((unitObj B)) ⊗ₘ g)).hom ▷ lunit Y' ⊗≫ 𝟙 _ := by
          rw [hθ', hom_inv_whiskerRight]; bicategory
      _ = (tensorLeftComp ((unitObj B)) (𝟙 ((unitObj B)) ⊗ₘ g) (lunit Y')).hom ▷ lunit Y' ≫
          (lunitNat ((𝟙 ((unitObj B)) ⊗ₘ g) ≫ lunit Y')).hom ≫ (α_ _ _ _).inv := by
          rw [lunitNat_comp_hom]; simp only [bicategoricalComp]; bicategory
      _ = 𝟙 _ ⊗≫ (tensorLeftComp ((unitObj B)) (𝟙 ((unitObj B)) ⊗ₘ g) (lunit Y')).hom ▷ lunit Y' ⊗≫
          ((tensorFun B).map₂ (𝟙 (𝟙 ((unitObj B))) ×ₘ (lunitNat g).hom) ▷ lunit Y' ≫ (lunitNat (lunit Y ≫ g)).hom ≫
            lunit ((unitObj B) ⊗ Y) ◁ (lunitNat g).inv) ⊗≫ 𝟙 _ := by
          rw [reassoc_of% hnat, whiskerLeft_hom_inv, Category.comp_id]; bicategory
      _ = 𝟙 _ ⊗≫ (tensorLeftComp ((unitObj B)) (𝟙 ((unitObj B)) ⊗ₘ g) (lunit Y')).hom ▷ lunit Y' ⊗≫
          (tensorFun B).map₂ (𝟙 (𝟙 ((unitObj B))) ×ₘ (lunitNat g).hom) ▷ lunit Y' ⊗≫
          ((tensorLeftComp ((unitObj B)) (lunit Y) g).inv ▷ lunit Y' ≫ (α_ _ _ _).hom ≫
            (𝟙 ((unitObj B)) ⊗ₘ lunit Y) ◁ (lunitNat g).hom ≫ (α_ _ _ _).inv ≫ (lunitNat (lunit Y)).hom ▷ g ≫ (α_ _ _ _).hom) ⊗≫
          lunit ((unitObj B) ⊗ Y) ◁ (lunitNat g).inv ⊗≫ 𝟙 _ := by
          rw [lunitNat_comp_hom]; simp only [bicategoricalComp]; bicategory
      _ = 𝟙 _ ⊗≫ (tensorLeftComp ((unitObj B)) (𝟙 ((unitObj B)) ⊗ₘ g) (lunit Y')).hom ▷ lunit Y' ⊗≫
          (tensorFun B).map₂ (𝟙 (𝟙 ((unitObj B))) ×ₘ (lunitNat g).hom) ▷ lunit Y' ⊗≫
          (tensorLeftComp ((unitObj B)) (lunit Y) g).inv ▷ lunit Y' ⊗≫
          ((𝟙 ((unitObj B)) ⊗ₘ lunit Y) ◁ (lunitNat g).hom ≫
            (Bicategory.rightCancelIso (e := lunit Y) (e' := lunitInv Y)
              (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y) (lunitNat (lunit Y))).hom ▷ (lunit Y ≫ g) ≫
            lunit ((unitObj B) ⊗ Y) ◁ (lunitNat g).inv) ⊗≫ 𝟙 _ := by
          rw [← hθ]; simp only [bicategoricalComp]; bicategory
      _ = 𝟙 _ ⊗≫ (tensorLeftComp ((unitObj B)) (𝟙 ((unitObj B)) ⊗ₘ g) (lunit Y')).hom ▷ lunit Y' ⊗≫
          (tensorFun B).map₂ (𝟙 (𝟙 ((unitObj B))) ×ₘ (lunitNat g).hom) ▷ lunit Y' ⊗≫
          (tensorLeftComp ((unitObj B)) (lunit Y) g).inv ▷ lunit Y' ⊗≫
          (Bicategory.rightCancelIso (e := lunit Y) (e' := lunitInv Y)
              (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y) (lunitNat (lunit Y))).hom ▷ ((𝟙 ((unitObj B)) ⊗ₘ g) ≫ lunit Y') ⊗≫
          𝟙 _ := by
          rw [whisker_exchange_assoc, whiskerLeft_hom_inv, Category.comp_id]
      _ = _ := by
          rw [whiskerNatLeft_id_hom]; simp only [bicategoricalComp]; bicategory
  exact (Bicategory.rightCancel_whiskerRight (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') _).symm.trans
    ((congrArg (Bicategory.rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y')) key).trans
      (Bicategory.rightCancel_whiskerRight _ _))

/-- **(F')** the inverse form of `theta1_natural`: `L_{U_I ⊗ g}⁻¹ ; (U_I ⊗ (U_I ⊗ g)) ◁ (θ₁^{Y'})⁻¹ ; wNL (𝟙 I) L_g = (θ₁^Y)⁻¹ ▷ (U_I ⊗ g)`. -/
theorem theta1_natural_inv {Y Y' : B} (g : Y ⟶ Y') :
    (lunitNat (𝟙 ((unitObj B)) ⊗ₘ g)).inv ≫
        (𝟙 ((unitObj B)) ⊗ₘ (𝟙 ((unitObj B)) ⊗ₘ g)) ◁
          (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).inv ≫
        (whiskerNatLeft (𝟙 ((unitObj B))) (lunitNat g)).hom =
      (Bicategory.rightCancelIso (e := lunit Y) (e' := lunitInv Y)
          (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y) (lunitNat (lunit Y))).inv ▷ (𝟙 ((unitObj B)) ⊗ₘ g) := by
  have hiso : whiskerLeftIso (𝟙 ((unitObj B)) ⊗ₘ (𝟙 ((unitObj B)) ⊗ₘ g))
        (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
          (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))) ≪≫ lunitNat (𝟙 ((unitObj B)) ⊗ₘ g) =
      whiskerNatLeft (𝟙 ((unitObj B))) (lunitNat g) ≪≫
        whiskerRightIso (Bicategory.rightCancelIso (e := lunit Y) (e' := lunitInv Y)
          (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y) (lunitNat (lunit Y))) (𝟙 ((unitObj B)) ⊗ₘ g) := by
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    exact theta1_natural g
  have := congrArg Iso.inv hiso
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv] at this
  rw [← Category.assoc, this, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **(G1a)** the middle of the modification law of `θ₂`: between the target naturalities of `λ` and `μ` at `(𝟙 I, g)`, the cell
`((U_I ⊗ U_I) ⊗ g) ◁ (a ◁ (θ₁^{Y'})⁻¹)` becomes `(a ◁ (θ₁^Y)⁻¹) ▷ (U_I ⊗ g)` — the `a`-naturality cells cancel by interchange and (F') does the rest. -/
theorem theta2_natural_middle {Y Y' : B} (g : Y ⟶ Y') :
    (leftTwoUnitorTgtNat (𝟙 ((unitObj B))) g).inv ≫
        ((𝟙 ((unitObj B)) ⊗ₘ 𝟙 ((unitObj B))) ⊗ₘ g) ◁ (assoc ((unitObj B)) ((unitObj B)) Y' ◁
          (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).inv) ≫
        (middleTwoUnitorTgtNat (𝟙 ((unitObj B))) g).hom =
      (assoc ((unitObj B)) ((unitObj B)) Y ◁
          (Bicategory.rightCancelIso (e := lunit Y) (e' := lunitInv Y)
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y) (lunitNat (lunit Y))).inv) ▷ (𝟙 ((unitObj B)) ⊗ₘ g) := by
  calc _ = 𝟙 _ ⊗≫ assoc ((unitObj B)) ((unitObj B)) Y ◁ (lunitNat (𝟙 ((unitObj B)) ⊗ₘ g)).inv ⊗≫
        ((assocNat (𝟙 ((unitObj B))) (𝟙 ((unitObj B))) g).inv ▷ lunit ((unitObj B) ⊗ Y') ≫
          (((𝟙 ((unitObj B)) ⊗ₘ 𝟙 ((unitObj B))) ⊗ₘ g) ≫ assoc ((unitObj B)) ((unitObj B)) Y') ◁
            (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
              (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).inv ≫
          (assocNat (𝟙 ((unitObj B))) (𝟙 ((unitObj B))) g).hom ▷ (𝟙 ((unitObj B)) ⊗ₘ lunit Y')) ⊗≫
        assoc ((unitObj B)) ((unitObj B)) Y ◁ (whiskerNatLeft (𝟙 ((unitObj B))) (lunitNat g)).hom ⊗≫ 𝟙 _ := by
        simp only [leftTwoUnitorTgtNat, middleTwoUnitorTgtNat, compNat, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv,
          Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
          bicategoricalComp]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc ((unitObj B)) ((unitObj B)) Y ◁ (lunitNat (𝟙 ((unitObj B)) ⊗ₘ g)).inv ⊗≫
        (assoc ((unitObj B)) ((unitObj B)) Y ≫ (𝟙 ((unitObj B)) ⊗ₘ (𝟙 ((unitObj B)) ⊗ₘ g))) ◁
          (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).inv ⊗≫
        assoc ((unitObj B)) ((unitObj B)) Y ◁ (whiskerNatLeft (𝟙 ((unitObj B))) (lunitNat g)).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange_assoc (assocNat (𝟙 ((unitObj B))) (𝟙 ((unitObj B))) g).inv
          (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).inv,
          inv_hom_whiskerRight, Category.comp_id]
    _ = 𝟙 _ ⊗≫ assoc ((unitObj B)) ((unitObj B)) Y ◁ ((lunitNat (𝟙 ((unitObj B)) ⊗ₘ g)).inv ≫
          (𝟙 ((unitObj B)) ⊗ₘ (𝟙 ((unitObj B)) ⊗ₘ g)) ◁
            (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
              (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).inv ≫
          (whiskerNatLeft (𝟙 ((unitObj B))) (lunitNat g)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [theta1_natural_inv]; bicategory

/-- **(G1) `θ₂` is a modification in its strand**: for `g : Y → Y'`,
`((U_I ⊗ U_I) ⊗ g) ◁ θ₂^{Y'} ; wNR R_{U_I} g = wNR L_{U_I} g ; θ₂^Y ▷ (U_I ⊗ g)` — the modification axioms of `λ` and `μ` at `(𝟙 I, g)`
and (G1a). -/
theorem theta2_natural {Y Y' : B} (g : Y ⟶ Y') :
    ((𝟙 ((unitObj B)) ⊗ₘ 𝟙 ((unitObj B))) ⊗ₘ g) ◁
          ((leftTwoUnitor ((unitObj B)) Y').hom ≫ assoc ((unitObj B)) ((unitObj B)) Y' ◁
            (Bicategory.rightCancelIso (e := lunit Y') (e' := lunitInv Y')
              (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y') (lunitNat (lunit Y'))).inv ≫
            (middleTwoUnitor ((unitObj B)) Y').inv) ≫
        (whiskerNatRight (runitNat (𝟙 ((unitObj B)))) g).hom =
      (whiskerNatRight (lunitNat (𝟙 ((unitObj B)))) g).hom ≫
        ((leftTwoUnitor ((unitObj B)) Y).hom ≫ assoc ((unitObj B)) ((unitObj B)) Y ◁
            (Bicategory.rightCancelIso (e := lunit Y) (e' := lunitInv Y)
              (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y) (lunitNat (lunit Y))).inv ≫
            (middleTwoUnitor ((unitObj B)) Y).inv) ▷ (𝟙 ((unitObj B)) ⊗ₘ g) := by
  have hlam : ((𝟙 ((unitObj B)) ⊗ₘ 𝟙 ((unitObj B))) ⊗ₘ g) ◁ (leftTwoUnitor ((unitObj B)) Y').hom =
      (whiskerNatRight (lunitNat (𝟙 ((unitObj B)))) g).hom ≫ (leftTwoUnitor ((unitObj B)) Y).hom ▷ (𝟙 ((unitObj B)) ⊗ₘ g) ≫
        (leftTwoUnitorTgtNat (𝟙 ((unitObj B))) g).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]; exact leftTwoUnitor_naturality (𝟙 ((unitObj B))) g
  have hmu : ((𝟙 ((unitObj B)) ⊗ₘ 𝟙 ((unitObj B))) ⊗ₘ g) ◁ (middleTwoUnitor ((unitObj B)) Y').inv =
      (middleTwoUnitorTgtNat (𝟙 ((unitObj B))) g).hom ≫ (middleTwoUnitor ((unitObj B)) Y).inv ▷ (𝟙 ((unitObj B)) ⊗ₘ g) ≫
        (whiskerNatRight (runitNat (𝟙 ((unitObj B)))) g).inv := by
    rw [middleTwoUnitor_inv_whiskerRight]
    simp [middleTwoUnitorSrcNat]
  rw [whiskerLeft_comp, whiskerLeft_comp, comp_whiskerRight, comp_whiskerRight, hlam, hmu]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← theta2_natural_middle g]
  simp only [Category.assoc]

/-- An invertible 2-cell `E' ⊙ E ≅ 𝟙` for the equivalence 1-cell `E = (U_I ⊗ U_I) ⊗ L_Z` (needed by `leftCancel_whiskerLeft` only
as an isomorphism): the unit constraints `tensorIdLeft`, the tensorator `tensorLeftComp`, the counit of `L_Z` and `ι`. -/
def unitUnitLunitCounit (Z : B) :
    ((𝟙 ((unitObj B)) ⊗ₘ 𝟙 ((unitObj B))) ⊗ₘ lunitInv Z) ≫ ((𝟙 ((unitObj B)) ⊗ₘ 𝟙 ((unitObj B))) ⊗ₘ lunit Z) ≅ 𝟙 (((unitObj B) ⊗ (unitObj B)) ⊗ Z) :=
  whiskerRightIso (tensorIdLeft ((unitObj B)) ((unitObj B)) (lunitInv Z)) ((𝟙 ((unitObj B)) ⊗ₘ 𝟙 ((unitObj B))) ⊗ₘ lunit Z) ≪≫
  whiskerLeftIso (𝟙 ((unitObj B) ⊗ (unitObj B)) ⊗ₘ lunitInv Z) (tensorIdLeft ((unitObj B)) ((unitObj B)) (lunit Z)) ≪≫
  tensorLeftComp ((unitObj B) ⊗ (unitObj B)) (lunitInv Z) (lunit Z) ≪≫
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 ((unitObj B) ⊗ (unitObj B)))) (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) Z)) ≪≫
  (tensorFun B).mapId ((unitObj B) ⊗ (unitObj B), Z)

end Cattrace.MonoidalBicategory
