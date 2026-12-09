import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Head

/-!
# (u6), the head junction, first half: the head part of `thetaMirrorViaLower` in its middle form

Part module of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6)), step 7 of its proof, head side (G1 hand UA,
2026-12-02, cut into two modules by hand CS; `lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 7, `FIT_NOTES.md` §5.4). Letters
as in `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`: `PRE = braid S' R ⊗ₘ braid R' S`, `SUF = braid S' S ⊗ₘ braid R' R`.

The head junction `thetaMirrorViaLower_head_junction` (module `HeadJunction`) says that the first three factors of
`thetaMirrorViaLower R R' S S'` are the mirror kit's opening `Oᵐ₀`, the head half and `ρ⁻¹`. Both sides are compared with one middle form:

* `headJunctionMid EL X T Red` — the middle form in a bare bicategory: the opening `EL`, the cell `X` on the right-hand 1-cell, `EL⁻¹`
  and the cell `T` on the left-hand 1-cells, then `Red`; the private pasting lemma (one whisker exchange and one cancellation on each
  side) brings the left-hand pasting to it;
* `thetaMirrorViaLowerHeadMid R R' S S'` — the middle form at the cells of (u6): `EL` the mirror kit's framed opening of
  `b_{S'⊗R,R'⊗S}`, `X` the opening of `P^{mir}_{R,S}` with the five steps of π, `T = N1⁻¹` with the lower kit's framed opening of
  `b_{R⊗S',S⊗R'}`, `Red` the lower kit's reduction. It is the abstract form APPLIED (not a chain written again on the concrete words):
  the coherence instances of `≪⊗≫` are then those of the pasting lemma;
* `thetaMirrorViaLower_head_eq_mid` — the head part is the middle form: the closing `OP⁻¹` of π passes `N1⁻¹` and cancels the opening
  `OP` of `O₀` (the pasting lemma), coherence.

No axiom of the braiding is used.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The middle form of the head junction, in a bare bicategory: the opening `EL` first, then the cell `X` on the right-hand 1-cell,
then `EL⁻¹` and the cell `T` on the left-hand 1-cells, then `Red`. -/
def headJunctionMid {C : Type u} [Bicategory.{w, v} C] {A A₁ A₂ A₃ Z₃ Z : C}
    {bm wm : A ⟶ A₁} {Pm : A₁ ⟶ Z} {PRE' : A₁ ⟶ A₃} {q : A₃ ⟶ Z₃} {SUF : Z₃ ⟶ Z} {PRE : A ⟶ A₂} {w₀ : A₂ ⟶ A₃} {mn : A₂ ⟶ Z₃}
    (EL : bm ≅ wm) (X : Pm ≅ PRE' ≫ q ≫ SUF) (T : bm ≫ PRE' ≅ PRE ≫ w₀) (Red : w₀ ≫ q ≅ mn) :
    bm ≫ Pm ≅ PRE ≫ mn ≫ SUF :=
  (whiskerRightIso EL Pm ≪≫ whiskerLeftIso wm X) ≪⊗≫ whiskerRightIso (whiskerRightIso EL.symm PRE' ≪≫ T) (q ≫ SUF) ≪⊗≫
    whiskerLeftIso PRE (whiskerRightIso Red SUF)

/-- The pasting behind the head junction, in a bare bicategory: a cell `X` on the right-hand 1-cell followed by the closing `OP⁻¹`,
a cell `T` on the left-hand 1-cells, and the opening `OP` again, is the same as `X` and `T` between the opening `EL` and its inverse.
One whisker exchange and one cancellation on each side, coherence. -/
private theorem head_pasting {C : Type u} [Bicategory.{w, v} C] {A A₁ A₂ A₃ Z₃ Z : C}
    {bm wm : A ⟶ A₁} {Pm : A₁ ⟶ Z} {PRE' : A₁ ⟶ A₃} {P' q : A₃ ⟶ Z₃} {SUF : Z₃ ⟶ Z} {PRE : A ⟶ A₂} {w₀ : A₂ ⟶ A₃}
    {mn : A₂ ⟶ Z₃}
    (EL : bm ≅ wm) (X : Pm ≅ PRE' ≫ q ≫ SUF) (OP : P' ≅ q) (T : bm ≫ PRE' ≅ PRE ≫ w₀) (Red : w₀ ≫ q ≅ mn) :
    whiskerLeftIso bm (X ≪≫ whiskerLeftIso PRE' (whiskerRightIso OP.symm SUF)) ≪⊗≫ whiskerRightIso T (P' ≫ SUF) ≪⊗≫
        whiskerLeftIso PRE (whiskerRightIso (whiskerLeftIso w₀ OP ≪≫ Red) SUF) =
      headJunctionMid EL X T Red := by
  have hL : (whiskerLeftIso bm (X ≪≫ whiskerLeftIso PRE' (whiskerRightIso OP.symm SUF)) ≪⊗≫ whiskerRightIso T (P' ≫ SUF) ≪⊗≫
        whiskerLeftIso PRE (whiskerRightIso (whiskerLeftIso w₀ OP ≪≫ Red) SUF)).hom =
      bm ◁ X.hom ⊗≫ T.hom ▷ (q ≫ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = bm ◁ X.hom ⊗≫ ((bm ≫ PRE') ◁ (OP.inv ▷ SUF) ≫ T.hom ▷ (P' ≫ SUF)) ⊗≫ (PRE ≫ w₀) ◁ (OP.hom ▷ SUF) ⊗≫
            PRE ◁ (Red.hom ▷ SUF) := by
          bicategory
      _ = bm ◁ X.hom ⊗≫ (T.hom ▷ (q ≫ SUF) ≫ (PRE ≫ w₀) ◁ (OP.inv ▷ SUF)) ⊗≫ (PRE ≫ w₀) ◁ (OP.hom ▷ SUF) ⊗≫
            PRE ◁ (Red.hom ▷ SUF) := by
          rw [whisker_exchange]
      _ = bm ◁ X.hom ⊗≫ T.hom ▷ (q ≫ SUF) ⊗≫ (PRE ≫ w₀) ◁ ((OP.inv ≫ OP.hom) ▷ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory
  have hR : (headJunctionMid EL X T Red).hom = bm ◁ X.hom ⊗≫ T.hom ▷ (q ≫ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
    simp only [headJunctionMid, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = (EL.hom ▷ Pm ≫ wm ◁ X.hom) ⊗≫ (EL.inv ▷ PRE') ▷ (q ≫ SUF) ⊗≫ T.hom ▷ (q ≫ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
          bicategory
      _ = (bm ◁ X.hom ≫ EL.hom ▷ (PRE' ≫ q ≫ SUF)) ⊗≫ (EL.inv ▷ PRE') ▷ (q ≫ SUF) ⊗≫ T.hom ▷ (q ≫ SUF) ⊗≫
            PRE ◁ (Red.hom ▷ SUF) := by
          rw [← whisker_exchange]
      _ = bm ◁ X.hom ⊗≫ ((EL.hom ≫ EL.inv) ▷ PRE') ▷ (q ≫ SUF) ⊗≫ T.hom ▷ (q ≫ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory
  exact Iso.ext (hL.trans hR.symm)

/-- The middle form of the head junction of (u6): `headJunctionMid` at the mirror kit's framed opening of `b_{S'⊗R,R'⊗S}`, the opening of
`P^{mir}_{R,S}` with the five steps of π, `N1⁻¹` with the lower kit's framed opening of `b_{R⊗S',S⊗R'}`, and the lower kit's reduction. -/
def thetaMirrorViaLowerHeadMid (R R' S S' : B) :
    braid (S' ⊗ R) (R' ⊗ S) ≫ cyclicShiftMirror R R' S S' ≅
      (braid S' R ⊗ₘ braid R' S) ≫ cyclicShiftMinWord R R' S S' ≫ (braid S' S ⊗ₘ braid R' R) :=
  headJunctionMid
    (blockBraidFramedIso S' R R' S ≪≫ whiskerLeftIso (blockBraidFront S' R R' S) (whiskerRightIso (blockBraidOpenL S' R R' S) (blockBraidBack S' R R' S)) :
        braid (S' ⊗ R) (R' ⊗ S) ≅ blockBraidFront S' R R' S ≫ blockBraidWordL S' R R' S ≫ blockBraidBack S' R R' S)
    ((cyclicShiftMirrorFramedLast R R' S S' ≪≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockOpenNested R' S S' R) (assocInv S S' (R ⊗ R')))) ≪≫ cyclicShiftMirrorPiSteps R R' S S' ≪≫ (Iso.refl _ ≪⊗≫ Iso.refl _ : cyclicShiftMirrorPiWord₅ R R' S S' ≅ (braid R' S ⊗ₘ braid S' R) ≫ (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫ (braid S' S ⊗ₘ braid R' R)) :
        cyclicShiftMirror R R' S S' ≅ (braid R' S ⊗ₘ braid S' R) ≫ (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫ (braid S' S ⊗ₘ braid R' R))
    ((braidNat (braid S' R) (braid R' S)).symm ≪≫ whiskerLeftIso (braid S' R ⊗ₘ braid R' S) (blockBraidFramedIso R S' S R' ≪≫ whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidOpenR R S' S R') (blockBraidBack R S' S R'))) :
        braid (S' ⊗ R) (R' ⊗ S) ≫ (braid R' S ⊗ₘ braid S' R) ≅ (braid S' R ⊗ₘ braid R' S) ≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R'))
    ((Iso.refl _ ≪⊗≫ Iso.refl _ : (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R) ≅ cyclicShiftOpenWord₀ R R' S S') ≪≫ cyclicShiftReduce₀ R R' S S' :
        (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R) ≅ cyclicShiftMinWord R R' S S')

/-- The left half of the head junction: the head part of `thetaMirrorViaLower` is the middle form. -/
theorem thetaMirrorViaLower_head_eq_mid (R R' S S' : B) :
    whiskerLeftIso (braid (S' ⊗ R) (R' ⊗ S)) (cyclicShiftMirrorAsBraided R R' S S') ≪⊗≫
        whiskerRightIso (braidNat (braid S' R) (braid R' S)).symm
          (cyclicShift S S' R R' ≫ (braid S' S ⊗ₘ braid R' R)) ≪⊗≫
        whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
          (whiskerRightIso (cyclicShiftOpen₀ R R' S S' ≪≫ cyclicShiftReduce₀ R R' S S') (braid S' S ⊗ₘ braid R' R)) =
      thetaMirrorViaLowerHeadMid R R' S S' := by
  refine Eq.trans ?_ (head_pasting
    (blockBraidFramedIso S' R R' S ≪≫ whiskerLeftIso (blockBraidFront S' R R' S) (whiskerRightIso (blockBraidOpenL S' R R' S) (blockBraidBack S' R R' S)) :
        braid (S' ⊗ R) (R' ⊗ S) ≅ blockBraidFront S' R R' S ≫ blockBraidWordL S' R R' S ≫ blockBraidBack S' R R' S)
    ((cyclicShiftMirrorFramedLast R R' S S' ≪≫ whiskerLeftIso (assocInv (R' ⊗ S) S' R) (whiskerRightIso (strandBlockOpenNested R' S S' R) (assocInv S S' (R ⊗ R')))) ≪≫ cyclicShiftMirrorPiSteps R R' S S' ≪≫ (Iso.refl _ ≪⊗≫ Iso.refl _ : cyclicShiftMirrorPiWord₅ R R' S S' ≅ (braid R' S ⊗ₘ braid S' R) ≫ (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫ (braid S' S ⊗ₘ braid R' R)) :
        cyclicShiftMirror R R' S S' ≅ (braid R' S ⊗ₘ braid S' R) ≫ (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R) ≫ (braid S' S ⊗ₘ braid R' R))
    (cyclicShiftFramedLast S S' R R' ≪≫ whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandOpenNested S R' R S') (assoc (S' ⊗ S) R' R)) :
        cyclicShift S S' R R' ≅ assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R)
    ((braidNat (braid S' R) (braid R' S)).symm ≪≫ whiskerLeftIso (braid S' R ⊗ₘ braid R' S) (blockBraidFramedIso R S' S R' ≪≫ whiskerLeftIso (blockBraidFront R S' S R') (whiskerRightIso (blockBraidOpenR R S' S R') (blockBraidBack R S' S R'))) :
        braid (S' ⊗ R) (R' ⊗ S) ≫ (braid R' S ⊗ₘ braid S' R) ≅ (braid S' R ⊗ₘ braid R' S) ≫ (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R'))
    ((Iso.refl _ ≪⊗≫ Iso.refl _ : (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R) ≅ cyclicShiftOpenWord₀ R R' S S') ≪≫ cyclicShiftReduce₀ R R' S S' :
        (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ (assoc S R' (R ⊗ S') ≫ blockStrandWord S R' R S' ≫ assoc (S' ⊗ S) R' R) ≅ cyclicShiftMinWord R R' S S'))
  ext
  simp only [cyclicShiftMirrorAsBraided, cyclicShiftMirrorPiClose, cyclicShiftMirrorPiSteps, cyclicShiftOpen₀,
    bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
