import Cattrace.Paper.ThreeBlockOpeningsS7.Hexagons
import Cattrace.Paper.ThreeBlockOpeningsS7.SplitTools
import Cattrace.Paper.ThreeBlockOpeningsS7.Slides
import Cattrace.Paper.ThreeBlockOpeningsS7.Exchanges

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.PhaseAPrime`: phase A′ of the S7 sorting (G2 lower hand, a229)

PLAN.md §6e. The §6.6 GM1 pull of the left slot block through `Σ(C'_P, −)` and the right side's return trips, as OQ6 equations
(casts between the letters quantified, consumed by `rw [reassoc_of% …]`), each an instance of the landed generic lemmas of
`Cattrace.Paper.ThreeBlockOpeningsS7.Hexagons`; and the evaluation-twin instance (the N-step of L14 composed with ac25's slot form).
Frames are the printed post-phase-A words (`a4ed/PHASE_A_LHS.md`, `PHASE_A_RHS.md`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section CastWordPair
variable {B : Type u} [Bicategory.{w, v} B]

/-- Two cast-word readings of one 2-cell are cast words of each other. -/
theorem CastWord₁.s7_of_pair {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} {a' b' : X ⟶ Y} {L' : a' ⟶ b'}
    (h : CastWord₁ θ L) (h' : CastWord₁ θ L') : CastWord₁ L L' := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', e⟩ := h'
  refine ⟨p.symm.trans p', q'.trans q.symm, ?_⟩
  have := congrArg (fun z => eqToHom p.symm ≫ z ≫ eqToHom q.symm) e
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using this

end CastWordPair

namespace MonoidalBicategory

section Generic
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **GM1, second argument, framed (OQ6 form).** `Σ_{f,k}⁻¹ · (f ⊗ U) ◁ (U ⊗ β)` under `u ◁ (− ▷ rest)` is `(U ⊗ β) ▷ (f ⊗ U) · Σ_{f,k'}⁻¹`:
the slot 2-cell `β` crosses `f` (the §6.6 pull, one slot letter). -/
theorem s7_nat_second_inv_framed {A T X X' Y Y' : B} (u : A ⟶ X ⊗ Y) (f : X ⟶ X') {k k' : Y ⟶ Y'} (β : k ⟶ k') (rest : X' ⊗ Y' ⟶ T)
    (h : u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest) = u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest))) :
    u ◁ ((interchanger f k).inv ▷ rest) ≫ eqToHom h ≫
        u ◁ ((f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ β) ▷ rest)) =
      eqToHom (show u ≫ (((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest) = u ≫ ((𝟙 X ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest)) by
        simp only [Category.assoc]) ≫
      u ◁ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ β) ▷ ((f ⊗ₘ 𝟙 Y') ≫ rest)) ≫
      eqToHom (show u ≫ ((𝟙 X ⊗ₘ k') ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest)) = u ≫ (((𝟙 X ⊗ₘ k') ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest) by
        simp only [Category.assoc]) ≫
      u ◁ ((interchanger f k').inv ▷ rest) ≫
      eqToHom (show u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k')) ≫ rest) = u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k') ≫ rest)) by
        simp only [Category.assoc]) := by
  have h0 := congrArg (fun η => u ◁ (η ▷ rest)) (s7_nat_second_inv f β)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
    whiskerRight_whiskerRight_eq, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h0
  rw [← cancel_mono (eqToHom (show u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k') ≫ rest)) =
    u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k')) ≫ rest) by simp only [Category.assoc]))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact h0

/-- **GM1, first argument, framed (OQ6 form).** `Σ_{f,k}⁻¹ · (α ⊗ U) ▷ (U ⊗ k)` under `u ◁ (− ▷ rest)` is `(U ⊗ k) ◁ (α ⊗ U) · Σ_{f',k}⁻¹`:
the slot 2-cell `α` on the first argument crosses `k` (the return trips, one slot letter). -/
theorem s7_nat_first_inv_framed {A T X X' Y Y' : B} (u : A ⟶ X ⊗ Y) {f f' : X ⟶ X'} (α : f ⟶ f') (k : Y ⟶ Y') (rest : X' ⊗ Y' ⟶ T)
    (h : u ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest) = u ≫ ((f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest))) :
    u ◁ ((interchanger f k).inv ▷ rest) ≫ eqToHom h ≫
        u ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ ((𝟙 X' ⊗ₘ k) ≫ rest)) =
      eqToHom (show u ≫ (((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ≫ rest) = u ≫ ((𝟙 X ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Y') ≫ rest)) by
        simp only [Category.assoc]) ≫
      u ◁ ((𝟙 X ⊗ₘ k) ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y')) ▷ rest)) ≫
      eqToHom (show u ≫ ((𝟙 X ⊗ₘ k) ≫ ((f' ⊗ₘ 𝟙 Y') ≫ rest)) = u ≫ (((𝟙 X ⊗ₘ k) ≫ (f' ⊗ₘ 𝟙 Y')) ≫ rest) by
        simp only [Category.assoc]) ≫
      u ◁ ((interchanger f' k).inv ▷ rest) ≫
      eqToHom (show u ≫ (((f' ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest) = u ≫ ((f' ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest)) by
        simp only [Category.assoc]) := by
  have h0 := congrArg (fun η => u ◁ (η ▷ rest)) (s7_nat_first_inv α k)
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
    whiskerRight_whiskerRight_eq, whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h0
  rw [← cancel_mono (eqToHom (show u ≫ ((f' ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ rest)) =
    u ≫ (((f' ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest) by simp only [Category.assoc]))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact h0

/-- (C, left) `.inv` with a cast middle factor, framed (OQ6 form): `Σ_{f₁,k}⁻¹ ▷ ((c ≫ f₃) ⊗ U) · (f₁ ⊗ U) ◁ ((c ⊗ U) ◁ Σ_{f₃,k}⁻¹)` under
`u ◁ (− ▷ rest)` is the single letter `Σ_{f₁ ≫ c ≫ f₃, k}⁻¹` (the cast factor's letter erased). -/
theorem s7_mergeL3_inv_framed {A T X X₁ X₂ X' Y Y' : B} (u : A ⟶ X ⊗ Y) (f₁ : X ⟶ X₁) {c : X₁ ⟶ X₂} (hc : IsCastHom c) (f₃ : X₂ ⟶ X')
    (k : Y ⟶ Y') (rest : X' ⊗ Y' ⟶ T)
    (h : u ≫ (((f₁ ⊗ₘ 𝟙 Y) ≫ (𝟙 X₁ ⊗ₘ k)) ≫ (((c ≫ f₃) ⊗ₘ 𝟙 Y') ≫ rest)) =
      u ≫ ((f₁ ⊗ₘ 𝟙 Y) ≫ ((c ⊗ₘ 𝟙 Y) ≫ (((𝟙 X₂ ⊗ₘ k) ≫ (f₃ ⊗ₘ 𝟙 Y')) ≫ rest)))) :
    u ◁ ((interchanger f₁ k).inv ▷ (((c ≫ f₃) ⊗ₘ 𝟙 Y') ≫ rest)) ≫ eqToHom h ≫
        u ◁ ((f₁ ⊗ₘ 𝟙 Y) ◁ ((c ⊗ₘ 𝟙 Y) ◁ ((interchanger f₃ k).inv ▷ rest))) =
      eqToHom (show u ≫ (((𝟙 X ⊗ₘ k) ≫ (f₁ ⊗ₘ 𝟙 Y')) ≫ (((c ≫ f₃) ⊗ₘ 𝟙 Y') ≫ rest)) =
          u ≫ (((𝟙 X ⊗ₘ k) ≫ ((f₁ ≫ c ≫ f₃) ⊗ₘ 𝟙 Y')) ≫ rest) by simp only [comp_tensorHom_id, Category.assoc]) ≫
      u ◁ ((interchanger (f₁ ≫ c ≫ f₃) k).inv ▷ rest) ≫
      eqToHom (show u ≫ ((((f₁ ≫ c ≫ f₃) ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest) =
          u ≫ ((f₁ ⊗ₘ 𝟙 Y) ≫ ((c ⊗ₘ 𝟙 Y) ≫ (((f₃ ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ rest))) by simp only [comp_tensorHom_id, Category.assoc]) := by
  have hc' : (interchanger c k).inv = eqToHom (s7_isCastIso_interchanger_castHom_fst hc k).inv.choose :=
    (s7_isCastIso_interchanger_castHom_fst hc k).inv.eq_eqToHom
  conv_rhs => rw [s7_interchanger_comp_left_inv_eqToHom f₁ (c ≫ f₃) k, s7_interchanger_comp_left_inv_eqToHom c f₃ k, hc']
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.eqToHom_whiskerRight',
    MonoidalBicategory.DualPair.whiskerLeft_eqToHom', whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerRight_whiskerRight_eq, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

end Generic

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Twin

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The goal frame of L13/L14 (six whiskerings), with the inner cell as parameter. -/
local notation "F₁₄[" θ "]" =>
  lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
    (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
      (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁ θ)))))

/-- **The evaluation twin, N-step on the printed `L#13`** (= ac25's `s7_unwrap_L14` text): the unwrapped left `o` is the cast word
`Σ_{E'_R,w₁₄} · (U_{R'⊗R} ⊗ β₁₄) ▷ (E'_R ⊗ U_I) · Σ_{E'_R,w₁₄'}⁻¹` (`s7_nstep_L14` through ac25's slot form `s7_unwrap_L14_slot`), with
`β₁₄` the raw slot 2-cell of L14 and `w₁₄`, `w₁₄'` its source and target. -/
theorem s7_twin_nstep :
    CastWord₃
      ((lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
        (cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ◁ (dR.ev ⊗ₘ 𝟙 (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S))) ◁
        (lunit (dP.dual ⊗ ((P ⊗ dS.dual) ⊗ S))) ◁ (assocInv dP.dual (P ⊗ dS.dual) S) ◁ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁
        (assoc (dP.dual ⊗ P) dS.dual S) ◁ (interchanger dP.ev dS.ev).inv ▷ (runit (unitObj B) ≫ lunitInv (unitObj B) ≫ lunit (unitObj B)))
      (F₁₄[(interchanger dR.ev (assocInv dP.dual (P ⊗ dS.dual) S ≫ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫
        ((𝟙 (dP.dual ⊗ P) ⊗ₘ dS.ev) ≫ (dP.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))).hom ▷ lunit (unitObj B)])
      (F₁₄[(tensorFun B).map₂ (𝟙 (𝟙 (ShadowSide.lower.pair dR.dual R)) ×ₘ
        ((assocInv dP.dual (P ⊗ dS.dual) S) ◁ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁ (assoc (dP.dual ⊗ P) dS.dual S) ◁
          (unitBlockMerge dP.ev dS.ev).hom ▷ (runit (unitObj B)))) ▷ ((dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B))])
      (F₁₄[(interchanger dR.ev (assocInv dP.dual (P ⊗ dS.dual) S ≫ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫
        (dP.ev ⊗ₘ dS.ev) ≫ runit (unitObj B))).inv ▷ lunit (unitObj B)]) :=
  ((s7_unwrap_L14 dR dS dP M N Q).s7_of_pair (s7_unwrap_L14_slot dR dS dP M N Q)).trans_castWord₃
    (s7_nstep_L14 dR dS dP M N Q _)

end Twin

section Pull
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **Pull of L7** (§6e): the slot letter `θ_7` (in ac25's `s7_slotform_L7` form, right frame `Tf`) crosses `C'_P` into the unit slot;
`s7_nat_second_inv_framed (lunitInv I) dP.coev θ_7 Tf`. -/
theorem s7_pull_L7
    (h : lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) :
    lunitInv (unitObj B) ◁ ((interchanger dP.coev (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ eqToHom h ≫
        lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ dP.dual)) ×ₘ (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (dR.k3 dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
      eqToHom (show lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) by simp only [Category.assoc]) ≫
      lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (dR.k3 dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≫
      eqToHom (show lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
          lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) by simp only [Category.assoc]) ≫
      lunitInv (unitObj B) ◁ ((interchanger dP.coev (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫
      eqToHom (show lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) by simp only [Category.assoc]) :=
  s7_nat_second_inv_framed (lunitInv (unitObj B)) dP.coev (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ (dR.k3 dS M).hom ▷ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) h

/-- **Pull of L8** (§6e): the slot letter `θ_8` (in ac25's `s7_slotform_L8` form, right frame `Tf`) crosses `C'_P` into the unit slot;
`s7_nat_second_inv_framed (lunitInv I) dP.coev θ_8 Tf`. -/
theorem s7_pull_L8
    (h : lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) :
    lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ eqToHom h ≫
        lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ dP.dual)) ×ₘ ((lunitInv (unitObj B)) ◁ (unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
      eqToHom (show lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) by simp only [Category.assoc]) ≫
      lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ((lunitInv (unitObj B)) ◁ (unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ▷ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≫
      eqToHom (show lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
          lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) by simp only [Category.assoc]) ≫
      lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫
      eqToHom (show lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) by simp only [Category.assoc]) :=
  s7_nat_second_inv_framed (lunitInv (unitObj B)) dP.coev ((lunitInv (unitObj B)) ◁ (unitBlockMerge dS.coev dR.coev).hom ▷ (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) h

/-- **Pull of L9** (§6e): the slot letter `θ_9` (in ac25's `s7_slotform_L9` form, right frame `Tf`) crosses `C'_P` into the unit slot;
`s7_nat_second_inv_framed (lunitInv I) dP.coev θ_9 Tf`. -/
theorem s7_pull_L9
    (h : lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) :
    lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ eqToHom h ≫
        lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ dP.dual)) ×ₘ ((lunitInv (unitObj B)) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (assocInv (S ⊗ dS.dual) S dR.dual) ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (dR.w10 dS N).hom ▷ (runit P ⊗ₘ 𝟙 dR.dual))) ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
      eqToHom (show lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) by simp only [Category.assoc]) ≫
      lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ((lunitInv (unitObj B)) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (assocInv (S ⊗ dS.dual) S dR.dual) ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (dR.w10 dS N).hom ▷ (runit P ⊗ₘ 𝟙 dR.dual))) ▷ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≫
      eqToHom (show lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
          lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) by simp only [Category.assoc]) ≫
      lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫
      eqToHom (show lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) by simp only [Category.assoc]) :=
  s7_nat_second_inv_framed (lunitInv (unitObj B)) dP.coev ((lunitInv (unitObj B)) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (assocInv (S ⊗ dS.dual) S dR.dual) ◁ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (dR.w10 dS N).hom ▷ (runit P ⊗ₘ 𝟙 dR.dual)) (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) h

/-- **Pull of L10** (§6e): the slot letter `θ_10` (in ac25's `s7_slotform_L10` form, right frame `Tf`) crosses `C'_P` into the unit slot;
`s7_nat_second_inv_framed (lunitInv I) dP.coev θ_10 Tf`. -/
theorem s7_pull_L10
    (h : lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) :
    lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ eqToHom h ≫
        lunitInv (unitObj B) ◁ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ dP.dual)) ×ₘ ((lunitInv (unitObj B)) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
      eqToHom (show lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) by simp only [Category.assoc]) ≫
      lunitInv (unitObj B) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ((lunitInv (unitObj B)) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ▷ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≫
      eqToHom (show lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ ((dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) =
          lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) by simp only [Category.assoc]) ≫
      lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫
      eqToHom (show lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) by simp only [Category.assoc]) :=
  s7_nat_second_inv_framed (lunitInv (unitObj B)) dP.coev ((lunitInv (unitObj B)) ◁ (dS.coev ⊗ₘ dR.coev) ◁ (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) h

/-- **Gap 7→8** (§6e): the Σ letter after the pull of L7 is the one before the pull of L8 (ac25's `s7_gap_L7_L8`). -/
theorem s7_pullgap_7 :
    lunitInv (unitObj B) ◁ ((interchanger dP.coev (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      eqToHom (show lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) by rw [s7_gap_L7_L8]) ≫
      lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫
      eqToHom (show lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) by rw [s7_gap_L7_L8]) := by
  obtain ⟨p, q, e⟩ := ((s7_interchanger_congr_snd_inv dP.coev (s7_gap_L7_L8 (dR := dR) (dS := dS) (M := M) (N := N))).whiskerRight
    (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)).whiskerLeft (lunitInv (unitObj B))
  exact e

/-- **Gap 8→9** (§6e): the Σ letter after the pull of L8 is the one before the pull of L9 (ac25's `s7_gap_L8_L9`). -/
theorem s7_pullgap_8 :
    lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      eqToHom (show lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) by rw [s7_gap_L8_L9]) ≫
      lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫
      eqToHom (show lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) by rw [s7_gap_L8_L9]) := by
  obtain ⟨p, q, e⟩ := ((s7_interchanger_congr_snd_inv dP.coev (s7_gap_L8_L9 (dR := dR) (dS := dS) (M := M) (N := N))).whiskerRight
    (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)).whiskerLeft (lunitInv (unitObj B))
  exact e

/-- **Gap 9→10** (§6e): the Σ letter after the pull of L9 is the one before the pull of L10 (ac25's `s7_gap_L9_L10`). -/
theorem s7_pullgap_9 :
    lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
      eqToHom (show lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) by rw [s7_gap_L9_L10]) ≫
      lunitInv (unitObj B) ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫
      eqToHom (show lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) =
          lunitInv (unitObj B) ≫ (((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual)))) ≫ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) by rw [s7_gap_L9_L10]) := by
  obtain ⟨p, q, e⟩ := ((s7_interchanger_congr_snd_inv dP.coev (s7_gap_L9_L10 (dR := dR) (dS := dS) (M := M) (N := N))).whiskerRight
    (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)).whiskerLeft (lunitInv (unitObj B))
  exact e

end Pull

section MergeL1L2

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- (E1) the R-necklace head in the slot spelling: `C'_R ≫ (L•_R ⊗ U) ≫ a = L•_I ≫ (U_I ⊗ C'_R)` (`lunitInvTensor`, `k5`). -/
theorem s7_mergeL1L2_E1 :
    dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ assoc (unitObj B) R dR.dual =
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) := by
  rw [(xqs_isCast_lunitInvTensor R dR.dual).choose, Category.assoc, assocInv_comp_assoc, Category.comp_id,
    (isCast_k5 dR).choose]

/-- (E2) the slot word's box part is `F ⊗ U` (`w1`, `k2`). -/
theorem s7_mergeL1L2_E2 : (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) = M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual := by
  rw [(isCast_w1 dR dS M N).choose]
  simp only [Category.assoc]
  rw [reassoc_of% (isCast_k2 dR M).choose]

/-- (E3) `f`'s source tail is L#1's tail (`k9`). -/
theorem s7_mergeL1L2_E3 : assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev = assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev := by
  simp only [Category.assoc]
  rw [reassoc_of% (isCast_k9 dR Q).choose]

/-- (E4) L#2's tail is `(U ⊗ K₂) ≫ Tf` (`a•` naturality, E2, E3). -/
theorem s7_mergeL1L2_E4 : (𝟙 (P ⊗ dP.dual) ⊗ₘ ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev = assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev := by
  rw [s7_mergeL1L2_E2, s7_mergeL1L2_E3, ← Category.assoc, tensorHom_assoc_comp_assocInv]
  simp only [Category.assoc]

/-- (p) the source of `L#1` is the source of the merged letter (E1, E2, E3). -/
theorem s7_mergeL1L2_p : dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ assoc (unitObj B) R dR.dual ≫ ((𝟙 (unitObj B) ⊗ₘ (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev = lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ (dP.coev ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev := by
  rw [id_tensorHom_comp, s7_mergeL1L2_E2 dR dS M N, s7_mergeL1L2_E3 dR dP Q]
  simp only [Category.assoc]
  rw [← reassoc_of% (s7_mergeL1L2_E1 dR)]

/-- (E5) `(U ⊗ K) ≫ Tf = (U ⊗ C'_R) ≫ V₂` (E4 with the head factor). -/
theorem s7_mergeL1L2_E5 : (𝟙 (P ⊗ dP.dual) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev = (𝟙 (P ⊗ dP.dual) ⊗ₘ dR.coev) ≫ assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev := by
  rw [id_tensorHom_comp, Category.assoc, s7_mergeL1L2_E4 dR dS dP M N Q]

/-- (q) the target of the merged letter is the target of `L#2` (E5). -/
theorem s7_mergeL1L2_q : lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev = lunitInv (unitObj B) ≫ ((dP.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ dR.coev)) ≫ assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev := by
  conv_lhs => rw [Category.assoc]
  conv_rhs => rw [Category.assoc]
  rw [s7_mergeL1L2_E5 dR dS dP M N Q]

/-- **`s7_merge_L1L2`** (§6e): the printed `L#1 · L#2` is the single letter `Σ(C'_P, K)⁻¹` (`K` = the slot word, src θ₇) in the slot spelling
`lunitInv I ◁ (− ▷ Tf)`, by (C, right) backwards and the frame equations E1–E4. -/
theorem s7_merge_L1L2 (h : dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ assoc (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev = lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dP.coev ⊗ₘ 𝟙 (R ⊗ dR.dual))) ≫ assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) :
    dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ assoc (unitObj B) R dR.dual ◁ (interchanger dP.coev (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ eqToHom h ≫ lunitInv (unitObj B) ◁ (interchanger dP.coev dR.coev).inv ▷ (assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) =
      eqToHom (s7_mergeL1L2_p dR dS dP M N Q) ≫ lunitInv (unitObj B) ◁ ((interchanger dP.coev (dR.coev ≫ (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≫ eqToHom (s7_mergeL1L2_q dR dS dP M N Q) := by
  obtain ⟨p₂, q₂, e₂⟩ := s7_interchanger_congr_snd_inv dP.coev (s7_mergeL1L2_E2 dR dS M N)
  conv_rhs => rw [s7_interchanger_comp_right_inv_eqToHom dP.coev dR.coev ((lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)), e₂]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.eqToHom_whiskerRight',
    MonoidalBicategory.DualPair.whiskerLeft_eqToHom', whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerRight_whiskerRight_eq, whiskerLeft_whiskerLeft_eq, eqToHom_trans, eqToHom_trans_assoc]
  rw [whiskerLeft_eq_of_eq (s7_mergeL1L2_E1 dR) ((interchanger dP.coev (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)).inv ▷ (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)),
    whiskerRight_eq_of_eq (interchanger dP.coev (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)).inv (s7_mergeL1L2_E3 dR dP Q).symm,
    whiskerRight_eq_of_eq (interchanger dP.coev dR.coev).inv (s7_mergeL1L2_E4 dR dS dP M N Q).symm]
  simp only [whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.whiskerLeft_eqToHom', eqToHom_trans,
    eqToHom_trans_assoc]

end MergeL1L2

section MergeEpsM2

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **`s7_merge_eps_m2`** (§6e RIGHT 5): the printed `R#9 · R#10` (`ε`, `m₂`) is the single letter
`Σ(((𝟙 P ⊗ E'_P) ⊗ U) ≫ (runit P ⊗ U) ≫ (Q ⊗ U), M ⊗ U)⁻¹` in `R#9`'s frame ((C, left) backwards, the `runit` factor's letter erased). -/
theorem s7_merge_eps_m2 (h : lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (𝟙 ((P ⊗ unitObj B) ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ ((((runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) = lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((runit P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((𝟙 (P ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) :
    lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (interchanger ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv ▷ ((((runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫ eqToHom h ≫ lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((runit P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (interchanger (Q ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) =
      eqToHom (show lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((𝟙 ((P ⊗ (dP.dual ⊗ P)) ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ ((((runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) = lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((𝟙 ((P ⊗ (dP.dual ⊗ P)) ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) by simp only [comp_tensorHom_id, Category.assoc]) ≫
      lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁ (interchanger (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual)).inv ▷ (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫
      eqToHom (show lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((((((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) = lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((lunitInv P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (((runit P ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ ((((Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) by simp only [comp_tensorHom_id, Category.assoc]) := by
  have hc' : (interchanger (runit P ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv =
      eqToHom (s7_isCastIso_interchanger_castHom_fst (IsCastHom.tensorHom (IsCastHom.runit P) (IsCastHom.id dS.dual)) (M ⊗ₘ 𝟙 dR.dual)).inv.choose :=
    (s7_isCastIso_interchanger_castHom_fst (IsCastHom.tensorHom (IsCastHom.runit P) (IsCastHom.id dS.dual)) (M ⊗ₘ 𝟙 dR.dual)).inv.eq_eqToHom
  conv_rhs => rw [s7_interchanger_comp_left_inv_eqToHom ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ((runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual), s7_interchanger_comp_left_inv_eqToHom (runit P ⊗ₘ 𝟙 dS.dual) (Q ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual), hc']
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, MonoidalBicategory.DualPair.eqToHom_whiskerRight',
    MonoidalBicategory.DualPair.whiskerLeft_eqToHom', whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerRight_whiskerRight_eq, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

end MergeEpsM2

end ShadowDatum

end Cattrace
