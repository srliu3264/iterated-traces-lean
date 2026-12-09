import Cattrace.Paper.ThreeBlockOpeningsS7M.Frames
import Cattrace.Paper.ThreeBlockOpeningsS7M.Letters
import Cattrace.Paper.ThreeBlockOpeningsS7.ExchangesR

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7M.RightA`: phase A′ of the RIGHT of the (O°) S7° sorting (G1 hand G)

PLAN_MIRROR.md §6.3 and §11 R3 (the descent route): the slot atoms R4, R5 (`𝟙 C'_R ×ₘ −`) are NOT unwrapped but brought to their slot forms
`R•_I ◁ (C'_R ⊗ C'_S) ◁ ((U_{R'⊗R} ⊗ θ) ▷ T_R)` by one `s7_slot_left` and one `s7_tl_whiskerLeft` descent through `C'_S` (R5 after the
re-spelling `R•_I ⊙ (C'_S ⊗ C'_P) = C'_S ⊙ R•_{S'⊗S} ⊙ (U_{S'⊗S} ⊗ C'_P)` inside the slot, `s7m_frame_R5slot`), so that the slot 2-cells
`θ₄ : k₀ ⟶ k₀'`, `θ₅ : k₅ ⟶ k₅'` act on the strand `S' ⊗ S ⟶ S' ⊗ R` — the second argument of R3 = `Σ_{𝟙R'⊗M, 𝟙S'⊗G}.hom`, re-spelled to `k₀`
(`s7m_frame_R3k₀`, `s7_interchanger_congr_snd_hom`). The GM1 pulls are G2's `…S7.Generic1.s7_nstep_second_hom_framed₂` (found by this hand); between them the gap
`k₀' = k₅` (`s7m_frame_gap`, the one new 1-cell equation of the route) re-spells the pulled R3. All 1-cell equations in the cast normal form
(PLAN.md §8.16). The right frames of R3–R7 are unshifted first (`s7m_core_shift` with `dY := dS`). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
section RightA
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The slot word of R5 re-spelled: `R•_I ⊙ (C'_S ⊗ C'_P) = C'_S ⊙ R•_{S'⊗S} ⊙ (U_{S'⊗S} ⊗ C'_P)` (cast normal form). -/
theorem s7m_frame_R5slot :
    runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dP.coev) = dS.coev ≫ runitInv (dS.dual ⊗ S) ≫ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) := by
  rw [tensorHom_eq_comp dS.coev dP.coev]
  simp only [ShadowSide.pair, 
    s7_id_tensorObj_tensorHom, tensorHom_id, 
    runitInv_eqToHom, 
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- R3's second argument `U_{S'} ⊗ (N ⊙ T_P ⊙ Q)` is the slot word `k₀` of R4 (cast normal form). -/
theorem s7m_frame_R3k₀ :
    𝟙 dS.dual ⊗ₘ N ≫ dP.T ≫ Q = (𝟙 dS.dual ⊗ₘ runitInv S) ≫ ((𝟙 dS.dual ⊗ₘ N ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 dS.dual ⊗ₘ 𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q) := by
  simp only [ShadowDatum.T, ShadowSide.triangleOneCell, MonoidalBicategory.triangleOneCellDual, ShadowSide.pair, 
    tensorHom_id, id_tensorHom_comp, 
    assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **The gap** `k₀' = k₅`: R4's target slot word is R5's source slot word (cast normal form). -/
theorem s7m_frame_gap :
    (𝟙 dS.dual ⊗ₘ runitInv S) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 S ⊗ₘ dP.coev) ≫ (𝟙 dS.dual ⊗ₘ N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q) = runitInv (dS.dual ⊗ S) ≫ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ 𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 dS.dual ⊗ₘ lunit R) := by
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **R4 in slot form.** -/
theorem s7m_slotform_R4 :
    CastWord₁
      (runitInv (unitObj B) ◁ (tensorFun B).map₂ (𝟙 dR.coev ×ₘ dS.coev ◁ (𝟙 dS.dual ⊗ₘ runitInv S) ◁ (dS.k3Mirror dP N).hom ▷ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q))) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ ((𝟙 dS.dual ⊗ₘ runitInv S) ◁ ((dS.k3Mirror dP N).hom ▷ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q))))) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) := by
  refine (((s7_slot_left dR.coev _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((CastWord₁.comp_whiskerLeft' _ _ _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_congr (tensorHom_eq_comp dR.coev dS.coev).symm _).whiskerRight _).whiskerLeft _).trans ?_
  exact (CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _

/-- **R5 in slot form** (the slot word re-spelled by `s7m_frame_R5slot` first). -/
theorem s7m_slotform_R5 :
    CastWord₁
      (runitInv (unitObj B) ◁ (tensorFun B).map₂ (𝟙 dR.coev ×ₘ runitInv (unitObj B) ◁ (dS.coev ⊗ₘ dP.coev) ◁ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ assoc dS.dual P (dP.dual ⊗ P) ◁ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ◁ (dS.w10Mirror dP Q).hom ▷ (𝟙 dS.dual ⊗ₘ lunit R)) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (runitInv (dS.dual ⊗ S) ◁ ((𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) ◁ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (assoc dS.dual P (dP.dual ⊗ P) ◁ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ◁ ((dS.w10Mirror dP Q).hom ▷ (𝟙 dS.dual ⊗ₘ lunit R)))))))) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) := by
  have h₅ : CastWord₁ (runitInv (unitObj B) ◁ ((dS.coev ⊗ₘ dP.coev) ◁ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (assoc dS.dual P (dP.dual ⊗ P) ◁ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ◁ ((dS.w10Mirror dP Q).hom ▷ (𝟙 dS.dual ⊗ₘ lunit R))))))) (dS.coev ◁ (runitInv (dS.dual ⊗ S) ◁ ((𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) ◁ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (assoc dS.dual P (dP.dual ⊗ P) ◁ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ◁ ((dS.w10Mirror dP Q).hom ▷ (𝟙 dS.dual ⊗ₘ lunit R)))))))) :=
    ((CastWord₁.comp_whiskerLeft' _ _ _).trans (CastWord₁.whiskerLeft_congr (s7m_frame_R5slot dS dP) _)).trans
      (CastWord₁.s7_unflat₃ _ _ _ _)
  refine (((CastWord₁.map₂_id_left dR.coev h₅).whiskerRight _).whiskerLeft _).trans ?_
  refine (((s7_slot_left dR.coev _).whiskerRight _).whiskerLeft _).trans ?_
  refine ((((s7_tl_whiskerLeft _ _ _).whiskerLeft _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((CastWord₁.comp_whiskerLeft' _ _ _).whiskerRight _).whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_congr (tensorHom_eq_comp dR.coev dS.coev).symm _).whiskerRight _).whiskerLeft _).trans ?_
  exact (CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _

/-- **R3 re-spelled**: its second argument as the slot word `k₀`. -/
theorem s7m_respell_R3 :
    CastWord₁
      (runitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ (interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N ≫ dP.T ≫ Q)).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ runitInv S) ≫ ((𝟙 dS.dual ⊗ₘ N ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 dS.dual ⊗ₘ 𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q))).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) :=
  (((s7_interchanger_congr_snd_hom _ (s7m_frame_R3k₀ dS dP N Q)).whiskerRight _).whiskerLeft _).whiskerLeft _

/-- **The pulled R3 re-spelled across the gap**: `Σ_{𝟙R'⊗M, k₀'}` is `Σ_{𝟙R'⊗M, k₅}`. -/
theorem s7m_respell_R3p :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ runitInv S) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 S ⊗ₘ dP.coev) ≫ (𝟙 dS.dual ⊗ₘ N ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q))).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (runitInv (dS.dual ⊗ S) ≫ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ 𝟙 (unitObj B) ⊗ₘ Q)) ≫ (𝟙 dS.dual ⊗ₘ lunit R))).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))) :=
  (((s7_interchanger_congr_snd_hom _ (s7m_frame_gap dS dP N Q)).whiskerRight _).whiskerLeft _).whiskerLeft _

/-- `R3` (re-spelled) with its right frame unshifted. -/
theorem s7m_unshift_R3 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ runitInv S) ≫ ((𝟙 dS.dual ⊗ₘ N ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 dS.dual ⊗ₘ 𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q))).hom ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ runitInv S) ≫ ((𝟙 dS.dual ⊗ₘ N ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 dS.dual ⊗ₘ 𝟙 P ⊗ₘ dP.coev)) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q))).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))) :=
  ((CastWord₁.whiskerRight_congr _ (by rw [s7m_core_shift])).whiskerLeft _).whiskerLeft _

/-- `R4` (slot form) with its right frame unshifted. -/
theorem s7m_unshift_R4 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ ((𝟙 dS.dual ⊗ₘ runitInv S) ◁ ((dS.k3Mirror dP N).hom ▷ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q))))) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ ((𝟙 dS.dual ⊗ₘ runitInv S) ◁ ((dS.k3Mirror dP N).hom ▷ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 dS.dual ⊗ₘ lunit P) ≫ (𝟙 dS.dual ⊗ₘ Q))))) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))) :=
  ((CastWord₁.whiskerRight_congr _ (by rw [s7m_core_shift])).whiskerLeft _).whiskerLeft _

/-- `R5` (slot form) with its right frame unshifted. -/
theorem s7m_unshift_R5 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (runitInv (dS.dual ⊗ S) ◁ ((𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) ◁ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (assoc dS.dual P (dP.dual ⊗ P) ◁ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ◁ ((dS.w10Mirror dP Q).hom ▷ (𝟙 dS.dual ⊗ₘ lunit R)))))))) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ R)) ×ₘ (runitInv (dS.dual ⊗ S) ◁ ((𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) ◁ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (assoc dS.dual P (dP.dual ⊗ P) ◁ ((𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ◁ ((dS.w10Mirror dP Q).hom ▷ (𝟙 dS.dual ⊗ₘ lunit R)))))))) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))) :=
  ((CastWord₁.whiskerRight_congr _ (by rw [s7m_core_shift])).whiskerLeft _).whiskerLeft _

/-- `R6` (phase-A letter `Σ_{{𝟙R'⊗M, 𝟙S'⊗bc°_P R}}.inv`) with its right frame unshifted. -/
theorem s7m_unshift_R6 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R)).inv ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R)).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))))) :=
  (((((CastWord₁.whiskerRight_congr _ (by rw [s7m_core_shift])).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- `R7` (phase-A letter `Σ_{{𝟙R'⊗M, (𝟙S'⊗N)⊗(𝟙P'⊗Q)}}.inv`) with its right frame unshifted. -/
theorem s7m_unshift_R7 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q)).inv ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q)).inv ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))) :=
  (((CastWord₁.whiskerRight_congr _ (by rw [s7m_core_shift])).whiskerLeft _).whiskerLeft _).whiskerLeft _

end RightA
end ShadowDatum
end Cattrace
