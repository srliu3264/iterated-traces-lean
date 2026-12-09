import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B6a

/-!
# Region B6b: the loop at `Q ⊙ P ⊙ L_{Z⊗I} ⊙ R_Z`

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-18; `PAPER_W.md` §7.4). `braidUnitLoop₂`: at the base `Q ⊙ P ⊙ L_{Z⊗I} ⊙ R_Z`
(`P = (b' ⊗ I) ⊙ a_{I,Z,I}`) the loop reads `(η^{I⊗b'} ; R⁻¹) ▷ … ; β ; (u-side cells 11a–16) ▷ (L_{Z⊗I} ⊙ R_Z) = 𝟙`: it is the loop of B6a conjugated by its
front `(η^{I⊗b'} ; R⁻¹)`, an isomorphism — `X ; c = 𝟙` (B6a) gives `X = c⁻¹`, hence `c ; X = 𝟙`. Conventions as in `SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The loop at `Q ⊙ P ⊙ L_{Z⊗I} ⊙ R_Z` is the identity** (`PAPER_W.md` §7.4): the ζ-side's `η^{I⊗b'}` and `R⁻¹`, then the ζ-half `β`, then the
u-side cells `ε^a⁻¹, η^{b⊗I}, v⊗I, R^•⁻¹, A₁⁻¹, v̄⊗I` whiskered by `L_{Z⊗I} ⊙ R_Z`. -/
theorem braidUnitLoop₂ (Z : B) :
    𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom)) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        (𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫ 𝟙 ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫
        (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫
        𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) =
      𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
  set cIso : ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ≅ ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) :=
    Iso.refl _ ≪⊗≫
      whiskerRightIso (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) Z) (whiskerLeftIso ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))))) (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ≪⊗≫
      whiskerRightIso (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) Z) (whiskerRightIso (hexR Z (unitObj B) (unitObj B)).symm (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ≪⊗≫
      Iso.refl _ with hcdef
  have hc : cIso.hom = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom)) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) := by
    rw [hcdef]
    simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom]
    bicategory
  have hX : ((𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫ 𝟙 ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫ (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ≫ cIso.hom = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) := by
    rw [hc]
    calc _ = (𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫ 𝟙 ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫
          (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ (((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁ (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))).hom) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((hexR Z (unitObj B) (unitObj B)).inv ▷ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B))) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) := by
          bicategory
      _ = _ := braidUnitLoop₃ Z
  have hinv := IsIso.eq_inv_of_inv_hom_id hX
  calc _ = cIso.hom ≫ ((𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ≫ ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫ (hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B)) ◁ ((lunitNat (braidInv Z (unitObj B))).hom ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ braid Z ((unitObj B) ⊗ (unitObj B))) ◁ (((leftTwoUnitor (unitObj B) Z).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (assoc Z (unitObj B) (unitObj B) ◁ (((braidNat (𝟙 Z) (lunit (unitObj B))).inv ▷ braidInv Z (unitObj B)) ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((assoc Z (unitObj B) (unitObj B) ≫ (𝟙 Z ⊗ₘ lunit (unitObj B))) ◁ ((braidUnit Z (unitObj B)).inv ▷ runit Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ ((middleTwoUnitor Z (unitObj B)).inv ▷ runit Z) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (runit Z)).hom ⊗≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ⊗≫
        (lunit ((unitObj B) ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫ 𝟙 ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) ⊗≫ (𝟙 (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ⊗≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocCounit (unitObj B) Z (unitObj B)).inv ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B))) ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ ((tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ⊗≫
          ((hexRRev Z (unitObj B) (unitObj B)).inv ≫ (assocInv (unitObj B) (unitObj B) Z ◁ ((syllepsisMate ((unitObj B) ⊗ (unitObj B)) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)))) ▷ ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ⊗≫
          hexSSrc (unitObj B) (unitObj B) Z ◁ ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ assoc (unitObj B) Z (unitObj B)) ⊗≫ 𝟙 (hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)))) ▷ (lunit (Z ⊗ (unitObj B)) ≫ runit Z) ⊗≫ 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z))) := by
        rw [hc]; bicategory
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B))) ≫ (lunit (Z ⊗ (unitObj B)) ≫ runit Z)) := by
        rw [hinv, IsIso.hom_inv_id]

end BraidedMonoidalBicategory
end Cattrace
