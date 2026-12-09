import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPextExtract
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp

/-!
# `coevExtract` is `pext` at the composite prefix (brick (A) of G1, assembled)

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv), step (A) of its proof. `kappaLower`'s coevaluation extraction
`coevExtract cR cS M` (k2–k8 at `M`: `L•` and `C'_S ⊗ U` passed through the factor `M ⊗ 1`, then absorbed at `C'_R`) equals the
prefix extraction `pext (cR ⊙ (M ⊗ 1)) cS` of `SortBotLevelsCoevPext` followed by bookkeeping: the tensorator splitting
`U_{S⊗S'} ⊗ (cR ⊙ (M ⊗ 1))` into `(U ⊗ cR) ⊙ (U ⊗ (M ⊗ 1))` and the merge `(cS ⊗ U_I) ⊙ (U_{S⊗S'} ⊗ cR) ≅ cS ⊗ cR`
(`blockUnitMerge`). Proof: the two `L•`-cells of `coevExtract` (k2Gen at `M`, `lunitInvTensor R R'`) are `lunitInvTensor S R'` followed by
the naturality of `L•` at `M ⊗ 1` and `a•_{I,−,R'}` passed over `M` (`lunitInvTensor_natural_left`, (A1)); that naturality and the one at
`cR` (k5) merge into the naturality at the composite (`lunitInvNat_comp_hom`) with the tensorator `tensorLeftComp I cR (M ⊗ 1)`; the three
`a•`-cells k3Gen, k6Gen (at `R`), k8Gen (at `S ⊗ S'`) are k6Gen at `S` and the interchange of `cS` with `M ⊗ 1` (`assocInvNat_pass_interchange`,
(A2)); the interchange of `cS` with the composite prefix splits along it (`blockInterchange_comp_right`) and its first half followed by
`blockUnitMerge cS cR` is `unitBlockMerge cS cR`. Everything else is `whisker_exchange` of cells acting on disjoint factors and the coherence
of `B` (`bicategory`).
Source: Campbell–Ponto, proof of Proposition 6.11 (Figure 6.14, the coevaluation moves).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Comp

variable {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- `lunitInvNat_comp_hom` solved for the two naturality cells: `L•`-nat at `g` under `f`, then `L•`-nat at `f` before `U ⊗ g`, equals
`L•`-nat at `f ⊙ g` followed by the inverse tensorator `tensorLeftComp I f g` (in `lunitInvNaturalityWeak`'s seam-free form). -/
theorem lunitInvNaturalityWeak_comp :
    f ◁ (lunitInvNaturalityWeak g).hom ≫ (α_ _ _ _).inv ≫ (lunitInvNaturalityWeak f).hom ▷ (𝟙 (unitObj B) ⊗ₘ g) =
      (α_ f g (lunitInv Z)).inv ≫ (lunitInvNaturalityWeak (f ≫ g)).hom ≫
        lunitInv X ◁ (tensorLeftComp (unitObj B) f g).inv ≫ (α_ _ _ _).inv := by
  rw [show (lunitInvNaturalityWeak (f ≫ g)).hom =
      (α_ f g (lunitInv Z)).hom ≫ f ◁ (lunitInvNaturalityWeak g).hom ≫ (α_ _ _ _).inv ≫
        (lunitInvNaturalityWeak f).hom ▷ (𝟙 (unitObj B) ⊗ₘ g) ≫ (α_ _ _ _).hom ≫
        lunitInv X ◁ (tensorLeftComp (unitObj B) f g).hom from lunitInvNat_comp_hom f g]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]

end Comp

section Extract

variable {R R' S S' : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (M : R ⟶ S)

/-- The hom form of `coevExtract`, with the seven cells and the associators of `⊙` written out. -/
theorem coevExtract_hom :
    (coevExtract cR cS M).hom =
      cR ◁ (α_ _ _ _).inv ≫ cR ◁ ((k2Gen R' M).hom ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ cR ◁ (α_ _ _ _).hom ≫
        cR ◁ ((lunitInv R ⊗ₘ 𝟙 R') ◁ (k3Gen cS M R').hom) ≫
        cR ◁ ((lunitInvTensor R R').hom ▷ (((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ≫
        cR ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        (lunitInvNaturalityWeak cR).hom ▷
          (assocInv (unitObj B) R R' ≫ ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫
        (α_ _ _ _).hom ≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ (α_ _ _ _).inv) ≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((k6Gen cS R R').hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ (α_ _ _ _).hom) ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).inv ≫
        lunitInv (unitObj B) ◁ ((unitBlockMerge cS cR).hom ▷ (assocInv (S ⊗ S') R R' ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ cR) ◁ (k8Gen (S ⊗ S') M R').hom) := by
  simp only [coevExtract, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id]
  bicategory

/-- The normal form shared by `coevExtract cR cS M` and `pext (cR ⊙ (M ⊗ 1)) cS ⊙ bookkeeping`: `lunitInvTensor S R'` under `M ⊗ 1`,
`L•`-nat at the composite prefix, the inverse tensorator `tensorLeftComp I cR (M ⊗ 1)`, `k6Gen cS S R'`, the interchange of `cS` with
`M ⊗ 1`, and `unitBlockMerge cS cR`. -/
theorem coevExtract_hom_normal :
    (coevExtract cR cS M).hom =
      cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((M ⊗ₘ 𝟙 R') ◁ (lunitInvTensor S R').hom) ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
        (lunitInvNaturalityWeak (cR ≫ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (unitObj B) S R' ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
        lunitInv (unitObj B) ◁ ((tensorLeftComp (unitObj B) cR (M ⊗ₘ 𝟙 R')).inv ▷
          (assocInv (unitObj B) S R' ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) ⊗≫
        lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ cR) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 R'))) ◁ (k6Gen cS S R').hom) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((blockInterchange cS (M ⊗ₘ 𝟙 R')).hom ▷ assocInv (S ⊗ S') S R')) ⊗≫
        lunitInv (unitObj B) ◁ ((unitBlockMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) := by
  -- (A1) in the seam-free form
  have hA1 : (k2Gen R' M).hom ≫ (lunitInvTensor R R').hom ▷ ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R') =
      (M ⊗ₘ 𝟙 R') ◁ (lunitInvTensor S R').hom ≫ (α_ _ _ _).inv ≫
        (lunitInvNaturalityWeak (M ⊗ₘ 𝟙 R')).hom ▷ assocInv (unitObj B) S R' ≫ (α_ _ _ _).hom ≫
        lunitInv (R ⊗ R') ◁ (k8Gen (unitObj B) M R').inv ≫ (α_ _ _ _).inv :=
    lunitInvTensor_natural_left M R'
  rw [coevExtract_hom]
  calc _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ ((k2Gen R' M).hom ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ cR ◁ (α_ _ _ _).hom ≫
          cR ◁ ((lunitInv R ⊗ₘ 𝟙 R') ◁ (k3Gen cS M R').hom ≫
            (lunitInvTensor R R').hom ▷ (((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ≫
          cR ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
          (lunitInvNaturalityWeak cR).hom ▷
            (assocInv (unitObj B) R R' ≫ ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫
          (α_ _ _ _).hom ≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ (α_ _ _ _).inv) ≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((k6Gen cS R R').hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ (α_ _ _ _).hom) ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).inv ≫
          lunitInv (unitObj B) ◁ ((unitBlockMerge cS cR).hom ▷ (assocInv (S ⊗ S') R R' ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫
            (cS ⊗ₘ cR) ◁ (k8Gen (S ⊗ S') M R').hom) := by
        simp only [whiskerLeft_comp, Category.assoc]
    -- the two exchanges of cells on disjoint factors: k3Gen past `lunitInvTensor R R'`, `unitBlockMerge` past k8Gen
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ ((k2Gen R' M).hom ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫ cR ◁ (α_ _ _ _).hom ≫
          cR ◁ ((lunitInvTensor R R').hom ▷ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫
            (lunitInv (R ⊗ R') ≫ assocInv (unitObj B) R R') ◁ (k3Gen cS M R').hom) ≫
          cR ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
          (lunitInvNaturalityWeak cR).hom ▷
            (assocInv (unitObj B) R R' ≫ ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫
          (α_ _ _ _).hom ≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ (α_ _ _ _).inv) ≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((k6Gen cS R R').hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ (α_ _ _ _).hom) ≫ lunitInv (unitObj B) ◁ (α_ _ _ _).inv ≫
          lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ cR) ≫ (cS ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (k8Gen (S ⊗ S') M R').hom ≫
            (unitBlockMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) := by
        rw [whisker_exchange (lunitInvTensor R R').hom (k3Gen cS M R').hom,
          ← whisker_exchange (unitBlockMerge cS cR).hom (k8Gen (S ⊗ S') M R').hom]
    -- regroup: (A1)'s pair, and `L•`-nat at `cR` behind k3Gen
    _ = cR ◁ (α_ _ _ _).inv ≫
          cR ◁ (((k2Gen R' M).hom ≫ (lunitInvTensor R R').hom ▷ ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          ((cR ≫ lunitInv (R ⊗ R')) ◁ (assocInv (unitObj B) R R' ◁ (k3Gen cS M R').hom) ≫
            (lunitInvNaturalityWeak cR).hom ▷
              (assocInv (unitObj B) R R' ≫ ((cS ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ⊗≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((k6Gen cS R R').hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ⊗≫
          lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ cR) ≫ (cS ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (k8Gen (S ⊗ S') M R').hom ≫
            (unitBlockMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) := by
        bicategory
    -- (A1), and `L•`-nat at `cR` past k3Gen
    _ = cR ◁ (α_ _ _ _).inv ≫
          cR ◁ (((M ⊗ₘ 𝟙 R') ◁ (lunitInvTensor S R').hom ≫ (α_ _ _ _).inv ≫
            (lunitInvNaturalityWeak (M ⊗ₘ 𝟙 R')).hom ▷ assocInv (unitObj B) S R' ≫ (α_ _ _ _).hom ≫
            lunitInv (R ⊗ R') ◁ (k8Gen (unitObj B) M R').inv ≫ (α_ _ _ _).inv) ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          ((lunitInvNaturalityWeak cR).hom ▷
              (assocInv (unitObj B) R R' ≫ ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫
            (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (assocInv (unitObj B) R R' ◁ (k3Gen cS M R').hom)) ⊗≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((k6Gen cS R R').hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ⊗≫
          lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ cR) ≫ (cS ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (k8Gen (S ⊗ S') M R').hom ≫
            (unitBlockMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) := by
        rw [hA1, whisker_exchange (lunitInvNaturalityWeak cR).hom (assocInv (unitObj B) R R' ◁ (k3Gen cS M R').hom)]
    -- regroup: `L•`-nat at `cR` behind `(k8Gen I M R')⁻¹`
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((M ⊗ₘ 𝟙 R') ◁ (lunitInvTensor S R').hom) ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          cR ◁ (((lunitInvNaturalityWeak (M ⊗ₘ 𝟙 R')).hom ▷ assocInv (unitObj B) S R') ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          ((cR ≫ lunitInv (R ⊗ R')) ◁ ((k8Gen (unitObj B) M R').inv ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫
            (lunitInvNaturalityWeak cR).hom ▷
              ((assocInv (unitObj B) R R' ≫ ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 R')) ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) ⊗≫
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (assocInv (unitObj B) R R' ◁ (k3Gen cS M R').hom) ⊗≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((k6Gen cS R R').hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ⊗≫
          lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ cR) ≫ (cS ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (k8Gen (S ⊗ S') M R').hom ≫
            (unitBlockMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) := by
        bicategory
    -- the exchange, then regroup the two `L•`-naturalities
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((M ⊗ₘ 𝟙 R') ◁ (lunitInvTensor S R').hom) ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          ((cR ◁ (lunitInvNaturalityWeak (M ⊗ₘ 𝟙 R')).hom ≫ (α_ _ _ _).inv ≫
            (lunitInvNaturalityWeak cR).hom ▷ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 R'))) ▷
              (assocInv (unitObj B) S R' ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) ⊗≫
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ ((k8Gen (unitObj B) M R').inv ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁ (assocInv (unitObj B) R R' ◁ (k3Gen cS M R').hom) ⊗≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((k6Gen cS R R').hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R'))) ⊗≫
          lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ cR) ≫ (cS ⊗ₘ 𝟙 (R ⊗ R'))) ◁ (k8Gen (S ⊗ S') M R').hom ≫
            (unitBlockMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) := by
        rw [whisker_exchange (lunitInvNaturalityWeak cR).hom ((k8Gen (unitObj B) M R').inv ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))]
        bicategory
    -- the two `L•`-naturalities merge; regroup the three `a•`-cells into (A2)'s left side
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((M ⊗ₘ 𝟙 R') ◁ (lunitInvTensor S R').hom) ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          (lunitInvNaturalityWeak (cR ≫ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (unitObj B) S R' ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          lunitInv (unitObj B) ◁ ((tensorLeftComp (unitObj B) cR (M ⊗ₘ 𝟙 R')).inv ▷
            (assocInv (unitObj B) S R' ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) ⊗≫
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ cR)) ◁
            ((k8Gen (unitObj B) M R').inv ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (α_ _ _ _).hom ≫
              (assocInv (unitObj B) R R' ◁ (k3Gen cS M R').hom ≫ (α_ _ _ _).inv ≫
                (k6Gen cS R R').hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ M) ⊗ₘ 𝟙 R') ≫ (α_ _ _ _).hom ≫
                (cS ⊗ₘ 𝟙 (R ⊗ R')) ◁ (k8Gen (S ⊗ S') M R').hom)) ⊗≫
          lunitInv (unitObj B) ◁ ((unitBlockMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) := by
        rw [lunitInvNaturalityWeak_comp cR (M ⊗ₘ 𝟙 R')]
        bicategory
    -- (A2); `k8Gen I M R'` cancels
    _ = _ := by
        rw [assocInvNat_pass_interchange cS M]
        simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
        bicategory

/-- `pext (cR ⊙ (M ⊗ 1)) cS` followed by the bookkeeping (the inverse tensorator splitting `U ⊗ (cR ⊙ (M ⊗ 1))`, then `blockUnitMerge cS cR`)
has the same normal form: the interchange of `cS` with the composite prefix splits along it (`blockInterchange_comp_right`), the two
tensorators `tensorLeftComp (S ⊗ S') cR (M ⊗ 1)` cancel, `blockInterchange cS cR ⊙ blockUnitMerge cS cR = unitBlockMerge cS cR`, and
`k6Gen cS S R'` passes the tensorator `tensorLeftComp I cR (M ⊗ 1)` (disjoint factors). -/
theorem pext_bookkeeping_hom_normal :
    (α_ cR (M ⊗ₘ 𝟙 R') ((lunitInv S ⊗ₘ 𝟙 R') ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))).inv ≫
        (pext (cR ≫ (M ⊗ₘ 𝟙 R')) cS).hom ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorLeftComp (S ⊗ S') cR (M ⊗ₘ 𝟙 R')).inv ▷ assocInv (S ⊗ S') S R')) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ _ _ _).hom) ≫
        lunitInv (unitObj B) ◁ (α_ _ _ _).inv ≫
        lunitInv (unitObj B) ◁ ((blockUnitMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) =
      cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((M ⊗ₘ 𝟙 R') ◁ (lunitInvTensor S R').hom) ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
        (lunitInvNaturalityWeak (cR ≫ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (unitObj B) S R' ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
        lunitInv (unitObj B) ◁ ((tensorLeftComp (unitObj B) cR (M ⊗ₘ 𝟙 R')).inv ▷
          (assocInv (unitObj B) S R' ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) ⊗≫
        lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ cR) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 R'))) ◁ (k6Gen cS S R').hom) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((blockInterchange cS (M ⊗ₘ 𝟙 R')).hom ▷ assocInv (S ⊗ S') S R')) ⊗≫
        lunitInv (unitObj B) ◁ ((unitBlockMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) := by
  have hu : (blockInterchange cS cR).hom ≫ (blockUnitMerge cS cR).hom = (unitBlockMerge cS cR).hom := by
    simp only [blockInterchange, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [pext_hom, blockInterchange_comp_right]
  calc _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((M ⊗ₘ 𝟙 R') ◁ (lunitInvTensor S R').hom) ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          (lunitInvNaturalityWeak (cR ≫ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (unitObj B) S R' ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ (cR ≫ (M ⊗ₘ 𝟙 R'))) ◁ (k6Gen cS S R').hom ≫
            (tensorLeftComp (unitObj B) cR (M ⊗ₘ 𝟙 R')).inv ▷ ((cS ⊗ₘ 𝟙 (S ⊗ R')) ≫ assocInv (S ⊗ S') S R')) ⊗≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((blockInterchange cS (M ⊗ₘ 𝟙 R')).hom ▷ assocInv (S ⊗ S') S R')) ⊗≫
          lunitInv (unitObj B) ◁ (((blockInterchange cS cR).hom ▷ (𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R'))) ▷ assocInv (S ⊗ S') S R') ⊗≫
          lunitInv (unitObj B) ◁ ((cS ⊗ₘ 𝟙 (unitObj B)) ◁
            (((tensorLeftComp (S ⊗ S') cR (M ⊗ₘ 𝟙 R')).hom ≫ (tensorLeftComp (S ⊗ S') cR (M ⊗ₘ 𝟙 R')).inv) ▷
              assocInv (S ⊗ S') S R')) ⊗≫
          lunitInv (unitObj B) ◁ ((blockUnitMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) := by
        bicategory
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((M ⊗ₘ 𝟙 R') ◁ (lunitInvTensor S R').hom) ▷ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          (lunitInvNaturalityWeak (cR ≫ (M ⊗ₘ 𝟙 R'))).hom ▷ (assocInv (unitObj B) S R' ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ⊗≫
          lunitInv (unitObj B) ◁ ((tensorLeftComp (unitObj B) cR (M ⊗ₘ 𝟙 R')).inv ▷
            (assocInv (unitObj B) S R' ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))) ⊗≫
          lunitInv (unitObj B) ◁ (((𝟙 (unitObj B) ⊗ₘ cR) ≫ (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 R'))) ◁ (k6Gen cS S R').hom) ⊗≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cR) ◁ ((blockInterchange cS (M ⊗ₘ 𝟙 R')).hom ▷ assocInv (S ⊗ S') S R')) ⊗≫
          lunitInv (unitObj B) ◁ (((blockInterchange cS cR).hom ≫ (blockUnitMerge cS cR).hom) ▷
            ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) := by
        rw [Iso.hom_inv_id (tensorLeftComp (S ⊗ S') cR (M ⊗ₘ 𝟙 R')),
          whisker_exchange (tensorLeftComp (unitObj B) cR (M ⊗ₘ 𝟙 R')).inv (k6Gen cS S R').hom]
        bicategory
    _ = _ := by rw [hu]

/-- **`coevExtract` is `pext` at the composite prefix**: `kappaLower`'s k2–k8 at `M` equal `pext (cR ⊙ (M ⊗ 1)) cS` followed by the splitting
of `U_{S⊗S'} ⊗ (cR ⊙ (M ⊗ 1))` (`tensorLeftComp⁻¹`) and the merge `(cS ⊗ U_I) ⊙ (U ⊗ cR) ≅ cS ⊗ cR` (`blockUnitMerge`). -/
theorem coevExtract_eq_pext :
    (coevExtract cR cS M).hom =
      (α_ cR (M ⊗ₘ 𝟙 R') ((lunitInv S ⊗ₘ 𝟙 R') ≫ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R'))).inv ≫
        (pext (cR ≫ (M ⊗ₘ 𝟙 R')) cS).hom ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorLeftComp (S ⊗ S') cR (M ⊗ₘ 𝟙 R')).inv ▷ assocInv (S ⊗ S') S R')) ≫
        lunitInv (unitObj B) ◁ ((cS ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ _ _ _).hom) ≫
        lunitInv (unitObj B) ◁ (α_ _ _ _).inv ≫
        lunitInv (unitObj B) ◁ ((blockUnitMerge cS cR).hom ▷ ((𝟙 (S ⊗ S') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ assocInv (S ⊗ S') S R')) :=
  (coevExtract_hom_normal cR cS M).trans (pext_bookkeeping_hom_normal cR cS M).symm

end Extract

end Cattrace.MonoidalBicategory
