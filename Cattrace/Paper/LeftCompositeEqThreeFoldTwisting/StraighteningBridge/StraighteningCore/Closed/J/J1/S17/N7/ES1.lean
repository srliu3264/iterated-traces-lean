import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.J.J1.S17.P1
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Swaps
import Cattrace.Bicategory.Monoidal.NecklaceCasts

/-!
# lcj1s17: part N7 of the generated module chain (G4 emitter) — the Σ-core proved by hand (Σ-pilot 2)

The Σ-core of the brick `lcj1s17NB7` (chain `HRm[k3,jE8] ; smart_swap[E6,Eb]` against the run's `slide_overTop[E6] ; smart_swap[E6,Eb]`
and the transported chain), as a conjugacy: the hand's swap `lcj1s17NC4` (`sinkBottomPast⁻¹`: `Eb` past the sink `E6`) is conjugate by
casts to the engine's swap `lcj1w30Step3` (`srcTopPast`: the same swap after the sink slid over the strand `A*`), `lcj1s17NB7ES1`. The
five cast steps of the brick (`lcj1s17NC3`, `lcj1w30Step2`, `lcj1s17NC9`, `lcj1s17NC11`, `lcj1s17NC12`) are the kit rows `es1_*_isCast`
(`kit_closure`); `N7.lean` erases them (`IsCast.eq_eqToHom`) and closes the brick by `CastConj.square_of_castConj`.

The proof, from the Σ-library (`NecklaceSigma.BraidTransport` for the generic part):

* §1 the local core `castConj_local_core`: `(sinkBottomPast F (R•_R ⊙ (U_R ⊗ S)))⁻¹ ~ (a• ⊙ b_{X,R}) ◁ srcTopPast F S` — both
  sides normalised to the one Σ `Σ_{U_R ⊗ F, S}⁻¹` between the same prefix/suffix 1-cells: §4 of `NecklaceSigma.Swaps`
  (`sinkBottomPast_hom_eq_sigma`, `srcTopPastCore_hom_eq_sigma`), GM2b (`blockInterchange_comp_right_castConj`, `Σ_{F,R•}` a cast),
  the cubical law `castConj_blockInterchange_cubical_snd`, the **braid transport** `castConj_braid_transport_inv`, the cubical law
  `castConj_tlWhisk_blockInterchange_cubical`, `tlWhisk_whiskerLeftIso/RightIso` (`JumpStageIII`), the whisker re-associations
  (`merge_nest`, `whiskerLeft_whiskerRight`, `whiskerRight_whiskerRight`, `whiskerLeft_whiskerLeft`) and the prefix/suffix 1-cell
  equalities `sigmaCoreP_eq`, `sigmaCoreQ_eq` (casts and one braid).
* §2 the lift: `CastConj.tlComp₂₂_whiskerLeft_lift` three times (the strands `A, A*, A`), `CastConj.inner_lift` (the engine's
  `(α_).inv ≫ − ▷ rest ≫ (α_).hom` splice), the `whiskerLeft` layers merged (`merge_W`/`merge_θ`) and the prefix equality from the
  merge cell `k3 ⊙ jE8 = k3+jE8` (its `IsCastIso` by `kit_closure`).

No `sorry`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §1 The local Σ-core -/

section LHS
variable {y₁ y₂ R z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- **(L-a)** `(sinkBottomPast F E).hom` is conjugate to the bare `Σ_{F,E}` whiskered by `a•` and `L`. -/
theorem castConj_sinkBottomPast_hom {R' : B} (E : R ⟶ R') :
    CastConj (whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (blockInterchange F E) (lunit R'))).hom
      (sinkBottomPast F E).hom := by
  rw [sinkBottomPast_hom_eq_sigma]
  simp only [whiskerLeftIso_hom, whiskerRightIso_hom]
  cast_conj
  all_goals sb_cast

/-- The inverse: the hand's cell `(sinkBottomPast F E).symm` is conjugate to `a• ◁ (Σ_{F,E}⁻¹ ▷ L)`. -/
theorem castConj_sinkBottomPast_inv {R' : B} (E : R ⟶ R') :
    CastConj (assocInv y₁ y₂ R ◁ (blockInterchange F E).inv ▷ lunit R') (sinkBottomPast F E).inv := by
  have h := CastConj.inv (castConj_sinkBottomPast_hom F E)
  simpa only [whiskerLeftIso_inv, whiskerRightIso_inv] using h

/-- **(L-b)** `Σ_{F, R•_R ⊙ (U_R ⊗ S)}⁻¹` is conjugate to `(U_X ⊗ R•_R) ◁ Σ_{F, U_R ⊗ S}⁻¹` (GM2b; `Σ_{F, R•_R}` is a cast). -/
theorem castConj_sigma_E_inv :
    CastConj ((𝟙 (y₁ ⊗ y₂) ⊗ₘ runitInv R) ◁ (blockInterchange F (𝟙 R ⊗ₘ S)).inv)
      (blockInterchange F (runitInv R ≫ (𝟙 R ⊗ₘ S))).inv := by
  have h := CastConj.inv (W := whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ⊗ₘ runitInv R) (blockInterchange F (𝟙 R ⊗ₘ S)) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange F (runitInv R)) (𝟙 (unitObj B) ⊗ₘ (𝟙 R ⊗ₘ S)))
    (e := blockInterchange F (runitInv R ≫ (𝟙 R ⊗ₘ S)))
    (by simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using
      CastConj.blockInterchange_comp_right_castConj F (runitInv R) (𝟙 R ⊗ₘ S))
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at h
  refine h.trans ?_
  cast_conj
  all_goals sb_cast

/-- The LHS prefix 1-cell: `a• ⊙ (U_X ⊗ R•_R) ⊙ a-cast ⊙ (b_{X,R} ⊗ U_I)`. -/
abbrev sigmaCoreP_L (y₁ y₂ R : B) : y₁ ⊗ (y₂ ⊗ R) ⟶ (R ⊗ (y₁ ⊗ y₂)) ⊗ unitObj B :=
  assocInv y₁ y₂ R ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ runitInv R) ≫ eqToHom (tensorObj_assoc (y₁ ⊗ y₂) R (unitObj B)).symm ≫
    (braid (y₁ ⊗ y₂) R ⊗ₘ 𝟙 (unitObj B))

/-- The cast `(R ⊗ I) ⊗ Z = I ⊗ (R ⊗ Z)`. -/
abbrev sigmaCoreE₂' (R : B) (Z : B) : (R ⊗ unitObj B) ⊗ Z ⟶ unitObj B ⊗ (R ⊗ Z) :=
  eqToHom ((congrArg (· ⊗ Z) (tensorObj_unit R)).trans (unit_tensorObj (R ⊗ Z)).symm)

/-- The LHS suffix 1-cell: the cast `(R ⊗ I) ⊗ Z = I ⊗ (R ⊗ Z)` then `L_{R⊗Z}`. -/
abbrev sigmaCoreQ_L (R : B) (z₁ z₂ : B) : (R ⊗ unitObj B) ⊗ (z₁ ⊗ z₂) ⟶ R ⊗ (z₁ ⊗ z₂) :=
  sigmaCoreE₂' R (z₁ ⊗ z₂) ≫ lunit (R ⊗ (z₁ ⊗ z₂))

/-- **The LHS normal form.** `(sinkBottomPast F (R•_R ⊙ (U_R ⊗ S))).symm` is conjugate to the core
`Σ_{U_R ⊗ F, S}⁻¹` whiskered by `sigmaCoreP_L` and `sigmaCoreQ_L`. -/
theorem castConj_lhs_core :
    CastConj ((sigmaCoreP_L y₁ y₂ R ◁ (blockInterchange (𝟙 R ⊗ₘ F) S).inv) ▷ sigmaCoreQ_L R z₁ z₂)
      (sinkBottomPast F (runitInv R ≫ (𝟙 R ⊗ₘ S))).inv := by
  set u := 𝟙 (y₁ ⊗ y₂) ⊗ₘ runitInv R with hu
  set e₁ := eqToHom (tensorObj_assoc (y₁ ⊗ y₂) R (unitObj B)).symm with he₁
  set e₂ := eqToHom (tensorObj_assoc (unitObj B) R (z₁ ⊗ z₂)) with he₂
  set bX := braid (y₁ ⊗ y₂) R ⊗ₘ 𝟙 (unitObj B) with hbX
  set bI := braid (unitObj B) R ⊗ₘ 𝟙 (z₁ ⊗ z₂) with hbI
  set e₂' := sigmaCoreE₂' R (z₁ ⊗ z₂) with he₂'
  set L := lunit (R ⊗ (z₁ ⊗ z₂)) with hL
  set aI := assocInv y₁ y₂ R with haI
  set sg3 := blockInterchange (F ⊗ₘ 𝟙 R) S with hsg3
  set sg4 := blockInterchange (𝟙 R ⊗ₘ F) S with hsg4
  -- (L-a): the hand cell is `a• ◁ (Σ_{F,E}⁻¹ ▷ L)`
  have hA := castConj_sinkBottomPast_inv F (runitInv R ≫ (𝟙 R ⊗ₘ S))
  -- (L-b): GM2b inside
  have hB := ((castConj_sigma_E_inv F S).whiskerRight L).whiskerLeft aI
  have R₁ := hA.trans hB
  -- (L-c): the cubical law for the second block, inside `a• ◁ ((u ◁ −) ▷ L)`
  have hC := (((castConj_blockInterchange_cubical_snd (R := R) F S).whiskerLeft u).whiskerRight L).whiskerLeft aI
  have R₂ := R₁.trans hC
  -- (L-d): the braid transport inside `e₁ ◁ − ▷ e₂`, with `e₂ = bI ≫ e₂'`
  have k₁ : CastConj ((e₁ ◁ sg3.inv) ▷ (bI ≫ e₂')) ((e₁ ◁ sg3.inv) ▷ e₂) :=
    CastConj.whiskerRight_congr (CastConj.refl _) (braid_unit_cast_eq (R := R) (z₁ := z₁) (z₂ := z₂))
  have k₂ := CastConj.symm (CastConj.whiskerRight_whiskerRight (e₁ ◁ sg3.inv) bI e₂')
  have k₃ := (CastConj.whiskerLeft_whiskerRight e₁ sg3.inv bI).whiskerRight e₂'
  have k₄ := ((CastConj.symm (castConj_braid_transport_inv F S)).whiskerLeft e₁).whiskerRight e₂'
  have kE := k₁.trans (k₂.trans (k₃.trans k₄))
  have hE := ((kE.whiskerLeft u).whiskerRight L).whiskerLeft aI
  have R₃ := R₂.trans hE
  -- (L-e): merge the whiskers
  have m₁ := (CastConj.merge_nest u e₁ (bX ◁ sg4.inv) e₂' L).whiskerLeft aI
  have R₄ := R₃.trans m₁
  have m₂ := CastConj.symm (CastConj.whiskerLeft_whiskerRight aI ((u ≫ e₁) ◁ (bX ◁ sg4.inv)) (e₂' ≫ L))
  have R₅ := R₄.trans m₂
  have m₃ := ((CastConj.whiskerLeft_whiskerLeft (u ≫ e₁) bX sg4.inv).whiskerLeft aI).whiskerRight (e₂' ≫ L)
  have R₆ := R₅.trans m₃
  have m₄ := (CastConj.whiskerLeft_whiskerLeft aI ((u ≫ e₁) ≫ bX) sg4.inv).whiskerRight (e₂' ≫ L)
  have R₇ := R₆.trans m₄
  have m₅ : CastConj ((sigmaCoreP_L y₁ y₂ R ◁ sg4.inv) ▷ sigmaCoreQ_L R z₁ z₂)
      (((aI ≫ ((u ≫ e₁) ≫ bX)) ◁ sg4.inv) ▷ (e₂' ≫ L)) :=
    CastConj.whiskerRight_congr (CastConj.whiskerLeft_congr (by simp only [sigmaCoreP_L, hu, he₁, hbX, haI, Category.assoc])
      (CastConj.refl _)) rfl
  exact R₇.trans m₅

end LHS

section RHS
variable {y₁ y₂ R z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- **(R-b)** `(srcTopPastCore F S).hom` is conjugate to the bare `Σ_{F,S}` whiskered by `R•_X` and `L_Z`. -/
theorem castConj_srcTopPastCore_hom :
    CastConj (whiskerLeftIso (runitInv (y₁ ⊗ y₂)) (whiskerRightIso (blockInterchange F S) (lunit (z₁ ⊗ z₂)))).hom
      (srcTopPastCore F S).hom := by
  rw [srcTopPastCore_hom_eq_sigma]
  simp only [whiskerLeftIso_hom, whiskerRightIso_hom]
  cast_conj
  all_goals sb_cast

/-- **(R-a)** `(srcTopPast F S).hom` is conjugate to `U_R ⊗ (srcTopPastCore F S)⁻¹`. -/
theorem castConj_srcTopPast_hom :
    CastConj (tlWhisk R (srcTopPastCore F S).symm).hom (srcTopPast (x := R) F S).hom := by
  simp only [srcTopPast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, Category.id_comp, Category.comp_id, Category.assoc]
  cast_conj
  all_goals sb_cast

/-- **(R-c)** `U_R ⊗ (srcTopPastCore F S)⁻¹` is conjugate to `U_R ⊗ (R•_X ◁ (Σ_{F,S}⁻¹ ▷ L_Z))`. -/
theorem castConj_tlWhisk_core :
    CastConj (tlWhisk R (whiskerLeftIso (runitInv (y₁ ⊗ y₂))
        (whiskerRightIso (blockInterchange F S).symm (lunit (z₁ ⊗ z₂))))).hom
      (tlWhisk R (srcTopPastCore F S).symm).hom := by
  refine CastConj.tlWhisk_congr R ?_
  have h := CastConj.inv (castConj_srcTopPastCore_hom F S)
  simpa only [whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] using h

/-- **(R-d)** the strand `R` enters the whiskers: `U_R ⊗ (x ◁ (σ ▷ v))` is conjugate to `(U_R ⊗ x) ◁ ((U_R ⊗ σ) ▷ (U_R ⊗ v))`
(`tlWhisk_whiskerLeftIso`, `tlWhisk_whiskerRightIso`; the tensorators are casts). -/
theorem castConj_tlWhisk_unwrap :
    CastConj ((𝟙 R ⊗ₘ runitInv (y₁ ⊗ y₂)) ◁ ((tlWhisk R (blockInterchange F S).symm).hom ▷ (𝟙 R ⊗ₘ lunit (z₁ ⊗ z₂))))
      (tlWhisk R (whiskerLeftIso (runitInv (y₁ ⊗ y₂))
        (whiskerRightIso (blockInterchange F S).symm (lunit (z₁ ⊗ z₂))))).hom := by
  rw [tlWhisk_whiskerLeftIso, tlWhisk_whiskerRightIso]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  cast_conj
  all_goals sb_cast

/-- The RHS prefix 1-cell: `a• ⊙ b_{X,R} ⊙ (U_R ⊗ R•_X) ⊙ a-cast`. -/
abbrev sigmaCoreP_R (y₁ y₂ R : B) : y₁ ⊗ (y₂ ⊗ R) ⟶ (R ⊗ (y₁ ⊗ y₂)) ⊗ unitObj B :=
  (assocInv y₁ y₂ R ≫ braid (y₁ ⊗ y₂) R) ≫ (𝟙 R ⊗ₘ runitInv (y₁ ⊗ y₂)) ≫
    eqToHom (tensorObj_assoc R (y₁ ⊗ y₂) (unitObj B)).symm

/-- The RHS suffix 1-cell: the a-cast then `U_R ⊗ L_Z`. -/
abbrev sigmaCoreQ_R (R z₁ z₂ : B) : (R ⊗ unitObj B) ⊗ (z₁ ⊗ z₂) ⟶ R ⊗ (z₁ ⊗ z₂) :=
  eqToHom (tensorObj_assoc R (unitObj B) (z₁ ⊗ z₂)) ≫ (𝟙 R ⊗ₘ lunit (z₁ ⊗ z₂))

/-- **The RHS normal form.** `c ◁ (srcTopPast F S).hom` is conjugate to the core `Σ_{U_R ⊗ F, S}⁻¹` whiskered by
`sigmaCoreP_R` and `sigmaCoreQ_R`. -/
theorem castConj_rhs_core :
    CastConj ((sigmaCoreP_R y₁ y₂ R ◁ (blockInterchange (𝟙 R ⊗ₘ F) S).inv) ▷ sigmaCoreQ_R R z₁ z₂)
      ((assocInv y₁ y₂ R ≫ braid (y₁ ⊗ y₂) R) ◁ (srcTopPast (x := R) F S).hom) := by
  set c := assocInv y₁ y₂ R ≫ braid (y₁ ⊗ y₂) R with hc
  set u' := 𝟙 R ⊗ₘ runitInv (y₁ ⊗ y₂) with hu'
  set v' := 𝟙 R ⊗ₘ lunit (z₁ ⊗ z₂) with hv'
  set e₃ := eqToHom (tensorObj_assoc R (y₁ ⊗ y₂) (unitObj B)).symm with he₃
  set e₄ := eqToHom (tensorObj_assoc R (unitObj B) (z₁ ⊗ z₂)) with he₄
  set sg4 := blockInterchange (𝟙 R ⊗ₘ F) S with hsg4
  have r₁ := (castConj_srcTopPast_hom (R := R) F S).whiskerLeft c
  have r₂ := (castConj_tlWhisk_core (R := R) F S).whiskerLeft c
  have r₃ := (castConj_tlWhisk_unwrap (R := R) F S).whiskerLeft c
  have r₄ := (((castConj_tlWhisk_blockInterchange_cubical R F S).whiskerRight v').whiskerLeft u').whiskerLeft c
  have R₁ := ((r₁.trans r₂).trans r₃).trans r₄
  have m₁ := ((CastConj.whiskerRight_whiskerRight (e₃ ◁ sg4.inv) e₄ v').whiskerLeft u').whiskerLeft c
  have R₂ := R₁.trans m₁
  have m₂ := (CastConj.symm (CastConj.whiskerLeft_whiskerRight u' (e₃ ◁ sg4.inv) (e₄ ≫ v'))).whiskerLeft c
  have R₃ := R₂.trans m₂
  have m₃ := CastConj.symm (CastConj.whiskerLeft_whiskerRight c (u' ◁ (e₃ ◁ sg4.inv)) (e₄ ≫ v'))
  have R₄ := R₃.trans m₃
  have m₄ := ((CastConj.whiskerLeft_whiskerLeft u' e₃ sg4.inv).whiskerLeft c).whiskerRight (e₄ ≫ v')
  have R₅ := R₄.trans m₄
  have m₅ := (CastConj.whiskerLeft_whiskerLeft c (u' ≫ e₃) sg4.inv).whiskerRight (e₄ ≫ v')
  have R₆ := R₅.trans m₅
  have m₆ : CastConj ((sigmaCoreP_R y₁ y₂ R ◁ sg4.inv) ▷ sigmaCoreQ_R R z₁ z₂) (((c ≫ (u' ≫ e₃)) ◁ sg4.inv) ▷ (e₄ ≫ v')) :=
    CastConj.whiskerRight_congr (CastConj.whiskerLeft_congr (by simp only [sigmaCoreP_R, hc, hu', he₃, Category.assoc])
      (CastConj.refl _)) rfl
  exact R₆.trans m₆

/-- The two prefixes are the same 1-cell (casts and one braid). -/
theorem sigmaCoreP_eq : sigmaCoreP_L y₁ y₂ R = sigmaCoreP_R y₁ y₂ R := by
  simp only [sigmaCoreP_L, sigmaCoreP_R, assocInv_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom, tensorHom_id,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The two suffixes are the same 1-cell (casts). -/
theorem sigmaCoreQ_eq : sigmaCoreQ_L R z₁ z₂ = sigmaCoreQ_R R z₁ z₂ := by
  simp only [sigmaCoreQ_L, sigmaCoreQ_R, sigmaCoreE₂', lunit_eqToHom, id_tensorHom_eqToHom, eqToHom_trans]

/-- **The local Σ-core.** The hand's swap `(sinkBottomPast F (R•_R ⊙ (U_R ⊗ S)))⁻¹` is conjugate to the engine's swap
`srcTopPast F S` under the crossing `a• ⊙ b_{X,R}`. -/
theorem castConj_local_core :
    CastConj (sinkBottomPast F (runitInv R ≫ (𝟙 R ⊗ₘ S))).inv
      ((assocInv y₁ y₂ R ≫ braid (y₁ ⊗ y₂) R) ◁ (srcTopPast (x := R) F S).hom) :=
  CastConj.of_both (castConj_lhs_core F S)
    ((castConj_rhs_core F S).trans
      (CastConj.whiskerRight_congr (CastConj.whiskerLeft_congr (sigmaCoreP_eq (y₁ := y₁) (y₂ := y₂) (R := R))
        (CastConj.refl _)) (sigmaCoreQ_eq (R := R) (z₁ := z₁) (z₂ := z₂))))

end RHS

/-! ## §2 The lift to the brick -/

namespace TwoDualizableData

variable {A : B}

noncomputable section

/-- **The Σ-core of `lcj1s17NB7`**: the chain's swap `lcj1s17NC4` (`Eb` past `E6`, `sinkBottomPast⁻¹`) is conjugate by casts to the
run's swap `lcj1w30Step3` (`Eb` past `E6` after the slide, `srcTopPast`). The local core lifted through the three strands `A, A*, A`
(`tlComp₂₂_whiskerLeft_lift`), the engine's splice (`inner_lift`), the merged event `k3 ⊙ jE8 = k3+jE8` of `lcj1s17NC3` a cast. -/
theorem lcj1s17NB7ES1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lcj1s17NC4 d M N P).hom (lcj1w30Step3 d M N P).hom := by
  -- the local core, lifted through the three strands `A, A*, A`
  have hcore := CastConj.tlComp₂₂_whiskerLeft_lift A _
    (CastConj.tlComp₂₂_whiskerLeft_lift d.dual _
      (CastConj.tlComp₂₂_whiskerLeft_lift A (σ := (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm)
        (e := srcTopPast (x := d.dual) d.ev d.evDual) (assocInv d.dual A d.dual ≫ braid (d.dual ⊗ A) d.dual)
        (castConj_local_core (R := d.dual) d.ev d.evDual)))
  -- the merged event `k3 ⊙ jE8 = k3+jE8` of `lcj1s17NC3`
  obtain ⟨hm, -⟩ : IsCastIso (tlComp₂₁ A ((lcj1s17NX3Aux1 d M N P) ≪≫ whiskerLeftIso (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)))
      (whiskerRightIso ((hexRVar₁ (d.dual ⊗ A) d.dual (A ⊗ d.dual)).symm)
        ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) := by
    kit_closure
  simp only [lcj1s17NC4, lcj1w30Step3, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  iterate 7 apply CastConj.merge_W
  iterate 8 apply CastConj.merge_θ
  refine CastConj.whiskerLeft_congr ?_ ?_
  · simp only [Category.assoc, reassoc_of% hm]
  · exact CastConj.inner_lift _ _ hcore

/-- The cast step `lcj1s17NC3` of the brick (kit row, `kit_closure`). -/
theorem es1_lcj1s17NC3_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (lcj1s17NC3 d M N P) := by
  unfold lcj1s17NC3; kit_closure

/-- The cast step `lcj1w30Step2` of the brick (kit row, `kit_closure`). -/
theorem es1_lcj1w30Step2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (lcj1w30Step2 d M N P) := by
  unfold lcj1w30Step2; kit_closure

/-- The cast step `lcj1s17NC9` of the brick (kit row, `kit_closure`). -/
theorem es1_lcj1s17NC9_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (lcj1s17NC9 d M N P) := by
  unfold lcj1s17NC9; kit_closure

/-- The cast step `lcj1s17NC11` of the brick (kit row, `kit_closure`). -/
theorem es1_lcj1s17NC11_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (lcj1s17NC11 d M N P) := by
  unfold lcj1s17NC11; kit_closure

/-- The cast step `lcj1s17NC12` of the brick (kit row, `kit_closure`). -/
theorem es1_lcj1s17NC12_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (lcj1s17NC12 d M N P) := by
  unfold lcj1s17NC12; kit_closure

end

end TwoDualizableData

end Cattrace
