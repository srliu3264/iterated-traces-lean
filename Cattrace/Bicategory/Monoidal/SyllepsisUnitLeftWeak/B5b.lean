import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B5a

/-!
# Region B5, the composite slide: the u-side segment with `I ⊗ v_{I,Z}` moved to the front

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-17/18; `PAPER_W.md` §4 rows 3–4, §6). Starting from
`braidUnitUPsi_eq_omega_tail` (U), `braidUnitUPhiHead_eq_split` (U2), `hexS_eq_syllepticForm` (Bricks, B2 — the sylleptic AXIOM, hence the binder
`SyllepticMonoidalBicategoryWeak`) and `braidUnitUHead₁_eq_insert` (B5a), the u-side segment of (W) reads
`(L_b⁻¹ ▷ R_Z) ; ((I⊗b) ◁ L_{R_Z}⁻¹) ; ((I⊗b) ◁ K) ▷ L_Z ; ((A₃⁻¹ ; A₂⁻¹ ; R^•⁻¹ ; A₁⁻¹) ▷ E_u) ▷ L_Z ; UDress ▷ L_Z ; (Ω⁻¹ ▷ b^•) ▷ L_Z ; (L ◁ η⁻¹) ▷ L_Z`.
The cell `A₂⁻¹ = (I ⊗ v) ▷ (a^• ⊙ (b'^• ⊗ I))` acts on the first factor only; `A₃⁻¹`, `K`, `L_{R_Z}⁻¹` act on later factors, so `A₂⁻¹` slides to the front by three
interchanges (`whisker_exchange`, `braidUnitUInsert_slide`, `whisker_exchange`) and meets `L_b⁻¹ ▷ R_Z`, where `lunitNat_braid_inv_tensorLeft_syllepsisMate`
(B5a) converts the pair into `(L ◁ v) ▷ R_Z ; L_{b'^•}⁻¹ ▷ R_Z`. RESULT (`braidUnitUPsi_eq_slide`): the segment with the first factor `I ⊗ b` replaced by
`I ⊗ b'^•` everywhere after the front, `L_b` replaced by `L_{b'^•}` (the ζ-side's Φ6'), and `L ◁ v_{I,Z}` standing at the front — the cell that the right side's
`b ◁ v̄⁻¹` (`syllepsis_whiskerRight_lunit_eq_mateInv`, U) will meet. Conventions as in `SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- **The u-side segment of (W) after the slide of `I ⊗ v_{I,Z}` to the front.** -/
theorem braidUnitUPsi_eq_slide (Z : B) :
    braidUnitUPsi Z =
      𝟙 (lunit (unitObj B ⊗ Z) ≫ (braid (unitObj B) Z ≫ runit Z)) ⊗≫
        (lunit (unitObj B ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom) ▷ runit Z ⊗≫
        (lunitNat (braidInv Z (unitObj B))).inv ▷ runit Z ⊗≫
        (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (braidUnitUInsert Z).hom) ▷ lunit Z ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ assocInv (unitObj B) Z (unitObj B) ◁
            (tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv) ▷
          (((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
            (𝟙 (unitObj B) ⊗ₘ runit Z)) ≫ lunit Z) ⊗≫
        (((hexRRev Z (unitObj B) (unitObj B)).inv ≫
            assocInv (unitObj B) (unitObj B) Z ◁
              ((syllepsisMate (unitObj B ⊗ unitObj B) Z).inv ▷ assocInv Z (unitObj B) (unitObj B))) ▷
          ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
            (𝟙 (unitObj B) ⊗ₘ runit Z))) ▷ lunit Z ⊗≫
        (braidUnitUDress Z).hom ▷ lunit Z ⊗≫
        ((braidUnitOmegaIso Z).inv ▷ braidInv (unitObj B) Z) ▷ lunit Z ⊗≫
        (lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫
        𝟙 (lunit (unitObj B ⊗ Z) ≫ lunit Z) := by
  rw [braidUnitUPsi_eq_omega_tail, braidUnitUPhiHead_eq_split, hexS_eq_syllepticForm, braidUnitUHead₁_eq_insert]
  simp only [hexSSyllepticForm, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  -- the atoms
  set E := (braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
    (𝟙 (unitObj B) ⊗ₘ runit Z) with hE
  set vI := (tensorLeftIso₁₁ (unitObj B) (syllepsisMate (unitObj B) Z).symm).inv with hvI
  set A3 := (tensorRightIso₁₁ (syllepsisMate (unitObj B) Z).symm (unitObj B)).inv with hA3
  set K := (braidUnitUInsert Z).hom with hK
  set R := (hexRRev Z (unitObj B) (unitObj B)).inv with hR
  set A1 := assocInv (unitObj B) (unitObj B) Z ◁
    ((syllepsisMate (unitObj B ⊗ unitObj B) Z).inv ▷ assocInv Z (unitObj B) (unitObj B)) with hA1
  set D := (braidUnitUDress Z).hom with hD
  set Om := (braidUnitOmegaIso Z).inv with hOm
  have hv : vI = tensorLeftHom₁₁ (unitObj B) (syllepsisMate (unitObj B) Z).hom := by rw [hvI]; rfl
  calc _ = 𝟙 _ ⊗≫ (lunitNat (braid (unitObj B) Z)).inv ▷ runit Z ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (lunitNat (runit Z)).inv ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ K) ▷ lunit Z ⊗≫
          (((𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ A3) ≫
            vI ▷ (assocInv (unitObj B) Z (unitObj B) ≫ (braidInv Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)))) ▷ E) ▷ lunit Z ⊗≫
          ((R ≫ A1) ▷ E) ▷ lunit Z ⊗≫ D ▷ lunit Z ⊗≫ (Om ▷ braidInv (unitObj B) Z) ▷ lunit Z ⊗≫
          (lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit (unitObj B ⊗ Z) ≫ lunit Z) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitNat (braid (unitObj B) Z)).inv ▷ runit Z ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (lunitNat (runit Z)).inv ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ K) ▷ lunit Z ⊗≫
          ((vI ▷ (assocInv (unitObj B) Z (unitObj B) ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 (unitObj B))) ≫
            (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ A3)) ▷ E) ▷ lunit Z ⊗≫
          ((R ≫ A1) ▷ E) ▷ lunit Z ⊗≫ D ▷ lunit Z ⊗≫ (Om ▷ braidInv (unitObj B) Z) ▷ lunit Z ⊗≫
          (lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit (unitObj B ⊗ Z) ≫ lunit Z) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (lunitNat (braid (unitObj B) Z)).inv ▷ runit Z ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (lunitNat (runit Z)).inv ⊗≫
          (((𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ K ≫
            vI ▷ (assocInv (unitObj B) Z (unitObj B) ≫ (braid (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ E)) ▷ lunit Z) ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ A3)) ▷ (E ≫ lunit Z) ⊗≫
          ((R ≫ A1) ▷ E) ▷ lunit Z ⊗≫ D ▷ lunit Z ⊗≫ (Om ▷ braidInv (unitObj B) Z) ▷ lunit Z ⊗≫
          (lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit (unitObj B ⊗ Z) ≫ lunit Z) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitNat (braid (unitObj B) Z)).inv ▷ runit Z ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (lunitNat (runit Z)).inv ⊗≫
          ((vI ▷ (𝟙 (unitObj B) ⊗ₘ runit Z) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ K) ▷ lunit Z) ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ A3)) ▷ (E ≫ lunit Z) ⊗≫
          ((R ≫ A1) ▷ E) ▷ lunit Z ⊗≫ D ▷ lunit Z ⊗≫ (Om ▷ braidInv (unitObj B) Z) ▷ lunit Z ⊗≫
          (lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit (unitObj B ⊗ Z) ≫ lunit Z) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (lunitNat (braid (unitObj B) Z)).inv ▷ runit Z ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁ (lunitNat (runit Z)).inv ≫
            vI ▷ ((𝟙 (unitObj B) ⊗ₘ runit Z) ≫ lunit Z)) ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ K) ▷ lunit Z ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ A3)) ▷ (E ≫ lunit Z) ⊗≫
          ((R ≫ A1) ▷ E) ▷ lunit Z ⊗≫ D ▷ lunit Z ⊗≫ (Om ▷ braidInv (unitObj B) Z) ▷ lunit Z ⊗≫
          (lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit (unitObj B ⊗ Z) ≫ lunit Z) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitNat (braid (unitObj B) Z)).inv ▷ runit Z ⊗≫
          (vI ▷ (lunit (Z ⊗ unitObj B) ≫ runit Z) ≫
            (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv) ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ K) ▷ lunit Z ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ A3)) ▷ (E ≫ lunit Z) ⊗≫
          ((R ≫ A1) ▷ E) ▷ lunit Z ⊗≫ D ▷ lunit Z ⊗≫ (Om ▷ braidInv (unitObj B) Z) ▷ lunit Z ⊗≫
          (lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit (unitObj B ⊗ Z) ≫ lunit Z) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((lunitNat (braid (unitObj B) Z)).inv ≫ vI ▷ lunit (Z ⊗ unitObj B)) ▷ runit Z ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ K) ▷ lunit Z ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ A3)) ▷ (E ≫ lunit Z) ⊗≫
          ((R ≫ A1) ▷ E) ▷ lunit Z ⊗≫ D ▷ lunit Z ⊗≫ (Om ▷ braidInv (unitObj B) Z) ▷ lunit Z ⊗≫
          (lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit (unitObj B ⊗ Z) ≫ lunit Z) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (lunit (unitObj B ⊗ Z) ◁ (syllepsisMate (unitObj B) Z).hom ≫ (lunitNat (braidInv Z (unitObj B))).inv) ▷ runit Z ⊗≫
          (𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (lunitNat (runit Z)).inv ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ K) ▷ lunit Z ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ◁ (assocInv (unitObj B) Z (unitObj B) ◁ A3)) ▷ (E ≫ lunit Z) ⊗≫
          ((R ≫ A1) ▷ E) ▷ lunit Z ⊗≫ D ▷ lunit Z ⊗≫ (Om ▷ braidInv (unitObj B) Z) ▷ lunit Z ⊗≫
          (lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ▷ lunit Z ⊗≫ 𝟙 (lunit (unitObj B ⊗ Z) ≫ lunit Z) := by
        rw [hv, lunitNat_braid_inv_tensorLeft_syllepsisMate]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory
end Cattrace
