import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower.Tail

/-!
# (u6), the tail junction: the tail part of `thetaMirrorViaLower`, inverted, is the mirror opening, the tail half and `ρ⁻¹`

Part module of DAG node `lem_cyclic_shift_mirror_braid_eq_lower_braided_weak` ((u6)), step 7 of its proof, tail side (G1 hand UA,
2026-12-02; `lean/.sandbox/G1/direct_plans/U6/NODE_FRAGMENT.md` §1 step 7, `FIT_NOTES.md` §5.4). Letters as in
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorViaLower`: `PRE = braid S' R ⊗ₘ braid R' S`, `SUF = braid S' S ⊗ₘ braid R' R`.

The last three factors of `thetaMirrorViaLower R R' S S'`, read backwards — `π_{S,R} ▷ b_{R⊗R',S⊗S'}`, `(PRE ⊙ P_{R,S}) ◁ N2` and the tail
half `Θ_R` of `Θ_{S,R}` between `PRE` and `SUF`, here with `Θ_R` already replaced by the lower kit's opening and reduction
`cyclicShiftOpen₅ R R' S S' ≪≫ cyclicShiftReduce₅ R R' S S'` (the canonical form of step 2 without its last factor `Ω⁻¹`) — are the
mirror kit's opening `cyclicShiftMirrorOpen₅ S S' R R'`, the tail half `thetaMirrorViaLowerTail R R' S S'` and `ρ⁻¹`.

π is defined with the NESTED openings of the two cyclic shifts, the two `O₅` open by `…OpenAssoc`: the two differences are the landed
`strandBlock_openNested_eq_openAssoc S' R R' S` and `blockStrand_openNested_eq_openAssoc R S' S R'` (Stay's axioms (1,3), (3,1)). The rest
is two whisker exchanges, two cancellations of an isomorphism with its inverse, and coherence.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The pasting behind the tail junction, in a bare bicategory (the twin of the head's, with the block 1-cell on the right): the
closing `OP'⁻¹` passes `N` and cancels the opening `OP'`; the opening `EL'` passes `ps` and cancels `EL'⁻¹`. One whisker exchange and
one cancellation on each side, coherence. -/
private theorem tail_pasting {C : Type u} [Bicategory.{w, v} C] {A A₂ Z₂ Z₃ Z' Z : C}
    {Pm' pw : A ⟶ Z'} {bm' wm' : Z' ⟶ Z} {PRE : A ⟶ A₂} {P q' : A₂ ⟶ Z₂} {SUF' : Z₂ ⟶ Z'} {b₅ w₅ : Z₂ ⟶ Z₃} {SUF : Z₃ ⟶ Z}
    {mn : A₂ ⟶ Z₃}
    (EL' : bm' ≅ wm') (OPm : Pm' ≅ pw) (ps : pw ≅ PRE ≫ q' ≫ SUF') (OP' : P ≅ q') (N : SUF' ≫ bm' ≅ b₅ ≫ SUF) (ER : b₅ ≅ w₅)
    (Red : q' ≫ w₅ ≅ mn) :
    whiskerRightIso ((OPm ≪≫ ps) ≪≫ whiskerLeftIso PRE (whiskerRightIso OP'.symm SUF')) bm' ≪⊗≫ whiskerLeftIso (PRE ≫ P) N ≪⊗≫
        whiskerLeftIso PRE (whiskerRightIso ((whiskerRightIso OP' b₅ ≪≫ whiskerLeftIso q' ER) ≪≫ Red) SUF) =
      (whiskerRightIso OPm bm' ≪≫ whiskerLeftIso pw EL') ≪⊗≫ whiskerRightIso ps wm' ≪⊗≫
        whiskerLeftIso (PRE ≫ q') (whiskerLeftIso SUF' EL'.symm ≪≫ N ≪≫ whiskerRightIso ER SUF) ≪⊗≫
        whiskerLeftIso PRE (whiskerRightIso Red SUF) := by
  have hL : (whiskerRightIso ((OPm ≪≫ ps) ≪≫ whiskerLeftIso PRE (whiskerRightIso OP'.symm SUF')) bm' ≪⊗≫
        whiskerLeftIso (PRE ≫ P) N ≪⊗≫
        whiskerLeftIso PRE (whiskerRightIso ((whiskerRightIso OP' b₅ ≪≫ whiskerLeftIso q' ER) ≪≫ Red) SUF)).hom =
      OPm.hom ▷ bm' ⊗≫ ps.hom ▷ bm' ⊗≫ (PRE ≫ q') ◁ N.hom ⊗≫ (PRE ≫ q') ◁ (ER.hom ▷ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = OPm.hom ▷ bm' ⊗≫ ps.hom ▷ bm' ⊗≫ ((PRE ◁ OP'.inv) ▷ (SUF' ≫ bm') ≫ (PRE ≫ P) ◁ N.hom) ⊗≫
            (PRE ◁ OP'.hom) ▷ (b₅ ≫ SUF) ⊗≫ (PRE ≫ q') ◁ (ER.hom ▷ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
          bicategory
      _ = OPm.hom ▷ bm' ⊗≫ ps.hom ▷ bm' ⊗≫ ((PRE ≫ q') ◁ N.hom ≫ (PRE ◁ OP'.inv) ▷ (b₅ ≫ SUF)) ⊗≫
            (PRE ◁ OP'.hom) ▷ (b₅ ≫ SUF) ⊗≫ (PRE ≫ q') ◁ (ER.hom ▷ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
          rw [← whisker_exchange]
      _ = OPm.hom ▷ bm' ⊗≫ ps.hom ▷ bm' ⊗≫ (PRE ≫ q') ◁ N.hom ⊗≫ (PRE ◁ (OP'.inv ≫ OP'.hom)) ▷ (b₅ ≫ SUF) ⊗≫
            (PRE ≫ q') ◁ (ER.hom ▷ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory
  have hR : ((whiskerRightIso OPm bm' ≪≫ whiskerLeftIso pw EL') ≪⊗≫ whiskerRightIso ps wm' ≪⊗≫
        whiskerLeftIso (PRE ≫ q') (whiskerLeftIso SUF' EL'.symm ≪≫ N ≪≫ whiskerRightIso ER SUF) ≪⊗≫
        whiskerLeftIso PRE (whiskerRightIso Red SUF)).hom =
      OPm.hom ▷ bm' ⊗≫ ps.hom ▷ bm' ⊗≫ (PRE ≫ q') ◁ N.hom ⊗≫ (PRE ≫ q') ◁ (ER.hom ▷ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = OPm.hom ▷ bm' ⊗≫ (pw ◁ EL'.hom ≫ ps.hom ▷ wm') ⊗≫ (PRE ≫ q') ◁ (SUF' ◁ EL'.inv) ⊗≫ (PRE ≫ q') ◁ N.hom ⊗≫
            (PRE ≫ q') ◁ (ER.hom ▷ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
          bicategory
      _ = OPm.hom ▷ bm' ⊗≫ (ps.hom ▷ bm' ≫ (PRE ≫ q' ≫ SUF') ◁ EL'.hom) ⊗≫ (PRE ≫ q') ◁ (SUF' ◁ EL'.inv) ⊗≫
            (PRE ≫ q') ◁ N.hom ⊗≫ (PRE ≫ q') ◁ (ER.hom ▷ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
          rw [whisker_exchange]
      _ = OPm.hom ▷ bm' ⊗≫ ps.hom ▷ bm' ⊗≫ (PRE ≫ q') ◁ (SUF' ◁ (EL'.hom ≫ EL'.inv)) ⊗≫ (PRE ≫ q') ◁ N.hom ⊗≫
            (PRE ≫ q') ◁ (ER.hom ▷ SUF) ⊗≫ PRE ◁ (Red.hom ▷ SUF) := by
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory
  exact Iso.ext (hL.trans hR.symm)

/-- **The tail junction of (u6).** `(π_{S,R} ▷ b) ; ((PRE ⊙ P_{R,S}) ◁ N2) ; (PRE ◁ ((O₅ ; Reduce₅) ▷ SUF))` is
`Oᵐ₅ ; thetaMirrorViaLowerTail ; ρ⁻¹`, as 2-cells `P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'} ⟹ PRE ⊙ cyclicShiftMinWord R R' S S' ⊙ SUF`
(`O₅ = cyclicShiftOpen₅ R R' S S'`, `Oᵐ₅ = cyclicShiftMirrorOpen₅ S S' R R'`).

**Source.** The agents' statement (G1; `lean/.sandbox/G1/direct_plans/U6/FIT_NOTES.md` §5.4, `NODE_FRAGMENT.md` §1 step 7).

**Proof (complete, in words).** Unfold the definitions. `π_{S,R} = OPᵐ ≪≫ (five steps) ≪≫ PiClose` with
`OPᵐ = cyclicShiftMirrorFramedLast S S' R R' ≪≫ a• ◁ strandBlockOpenNested S' R R' S ▷ a•` and `PiClose = PRE ◁ (OP⁻¹ ▷ (b_{R',R} ⊗ b_{S',S}))`,
`OP = cyclicShiftFramedLast R R' S S' ≪≫ a ◁ blockStrandOpenNested R S' S R' ▷ a`. `Oᵐ₅` opens `P^{mir}_{S,R}` by
`strandBlockOpenAssoc S' R R' S`, which is `strandBlockOpenNested S' R R' S` (`strandBlock_openNested_eq_openAssoc`), and `O₅` opens
`P_{R,S}` by `blockStrandOpenAssoc R S' S R'`, which is `blockStrandOpenNested R S' S R'` (`blockStrand_openNested_eq_openAssoc`); so
`Oᵐ₅ = OPᵐ ▷ b ; (opened P^{mir}) ◁ E_L` and `O₅ = OP ▷ b ; (opened P) ◁ E_R` (`E_L`, `E_R` the framed openings of the two block
crossings), and `cyclicShiftMirrorN2Open = (b_{R',R} ⊗ b_{S',S}) ◁ E_L⁻¹ ; N2 ; E_R ▷ SUF`; `thetaMirrorViaLowerTail ≪≫ ρ⁻¹` is its first
four factors (`Iso.self_symm_id`). On the left side the closing `OP⁻¹` passes `N2` (whisker exchange) and cancels the opening `OP`
of `O₅`; on the right side `E_L` passes the five steps of π (whisker exchange) and cancels `E_L⁻¹`. Both sides are then
`(OPᵐ ; five steps) ▷ b`, `(PRE ⊙ opened P) ◁ (N2 ; E_R ▷ SUF)`, `PRE ◁ (Reduce₅ ▷ SUF)`, up to associators of `B` (`bicategory`). -/
theorem thetaMirrorViaLower_tail_junction (R R' S S' : B) :
    whiskerRightIso (cyclicShiftMirrorAsBraided S S' R R') (braid (R ⊗ R') (S ⊗ S')) ≪⊗≫
        whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ cyclicShift R R' S S') (braidNat (braid R' R) (braid S' S)) ≪⊗≫
        whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
          (whiskerRightIso (cyclicShiftOpen₅ R R' S S' ≪≫ cyclicShiftReduce₅ R R' S S') (braid S' S ⊗ₘ braid R' R)) =
      cyclicShiftMirrorOpen₅ S S' R R' ≪≫ thetaMirrorViaLowerTail R R' S S' ≪≫ (cyclicShiftMirrorRho R R' S S').symm := by
  have key := tail_pasting
    (blockBraidFramedIso R R' S S' ≪≫
      whiskerLeftIso (blockBraidFront R R' S S')
        (whiskerRightIso (blockBraidOpenL R R' S S') (blockBraidBack R R' S S')))
    (cyclicShiftMirrorFramedLast S S' R R' ≪≫
      whiskerLeftIso (assocInv (S' ⊗ R) R' S)
        (whiskerRightIso (strandBlockOpenNested S' R R' S) (assocInv R R' (S ⊗ S'))))
    (cyclicShiftMirrorPiSteps S S' R R' ≪≫
      (Iso.refl _ ≪⊗≫ Iso.refl _ : cyclicShiftMirrorPiWord₅ S S' R R' ≅
        (braid S' R ⊗ₘ braid R' S) ≫ (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ≫
          (braid R' R ⊗ₘ braid S' S)))
    (cyclicShiftFramedLast R R' S S' ≪≫
      whiskerLeftIso (assoc R S' (S ⊗ R'))
        (whiskerRightIso (blockStrandOpenNested R S' S R') (assoc (R' ⊗ R) S' S)))
    (braidNat (braid R' R) (braid S' S))
    (blockBraidFramedIso R' R S' S ≪≫
      whiskerLeftIso (blockBraidFront R' R S' S)
        (whiskerRightIso (blockBraidOpenR R' R S' S) (blockBraidBack R' R S' S)))
    ((Iso.refl _ ≪⊗≫ Iso.refl _ :
        (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) ≫
          (blockBraidFront R' R S' S ≫ blockBraidWordR R' R S' S ≫ blockBraidBack R' R S' S) ≅
        cyclicShiftOpenWord₅ R R' S S') ≪≫
      cyclicShiftReduce₅ R R' S S')
  have hL : whiskerRightIso (cyclicShiftMirrorAsBraided S S' R R') (braid (R ⊗ R') (S ⊗ S')) ≪⊗≫
        whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ cyclicShift R R' S S') (braidNat (braid R' R) (braid S' S)) ≪⊗≫
        whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
          (whiskerRightIso (cyclicShiftOpen₅ R R' S S' ≪≫ cyclicShiftReduce₅ R R' S S') (braid S' S ⊗ₘ braid R' R)) = _ :=
    Eq.trans (by
      ext
      simp only [cyclicShiftMirrorAsBraided, cyclicShiftMirrorPiClose, cyclicShiftMirrorPiSteps, cyclicShiftOpen₅,
        ← blockStrand_openNested_eq_openAssoc, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv,
        whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
      bicategory) key
  rw [hL]
  have hT : thetaMirrorViaLowerTail R R' S S' ≪≫ (cyclicShiftMirrorRho R R' S S').symm =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (cyclicShiftMirrorPiSteps S S' R R')
          (blockBraidFront R R' S S' ≫ blockBraidWordL R R' S S' ≫ blockBraidBack R R' S S') ≪⊗≫
        whiskerLeftIso ((braid S' R ⊗ₘ braid R' S) ≫ assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S)
          (cyclicShiftMirrorN2Open R R' S S') ≪⊗≫
        whiskerLeftIso (braid S' R ⊗ₘ braid R' S)
          (whiskerRightIso (cyclicShiftReduce₅ R R' S S') (braid S' S ⊗ₘ braid R' R)) := by
    unfold thetaMirrorViaLowerTail
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hT]
  ext
  simp only [cyclicShiftMirrorOpen₅, ← strandBlock_openNested_eq_openAssoc, cyclicShiftMirrorN2Open, cyclicShiftMirrorPiSteps,
    bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
