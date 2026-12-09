import Cattrace.Paper.ThreeBlockOpeningsLetters
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Paper.PairSwapWordEquationMirrorCasts

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.SplitTools`: the (C)-split toolkit of the (O) S7 sorting (G2 lead hand a698)

For the proof of `Cattrace.ShadowDatum.shadowThreeBlockOpeningsAgree_S7` (`threeblock_s7/PLAN.md` §3). Generic, for any monoidal
bicategory under the quasistrict ruling:

* **(C) as cast words.** `s7_splitR_hom/inv f k k'`: `Σ_{f, k ⊙ k'}` is the two-letter word `Σ_{f,k} ▷ (U_{X'} ⊗ k') ; (U_X ⊗ k) ◁ Σ_{f,k'}`
  (G1's `interchanger_comp_right_eqToHom`), the `.inv` twin in the other order; `s7_splitL_hom/inv f f' k` the same for the first
  argument (`interchanger_comp_left_eqToHom`). A composite argument is split factor by factor by iterating these inside the
  whiskers (`CastWord₂.congr_left_castWord₂`, `CastWord₃.congr₁_castWord₂`, …, below).
* **Cast factors erased.** A factor that is a cast 1-cell (`IsCastHom`: the constraint cells `lunitInv`, `runit`, `assoc`, `assocInv`,
  tensored with identities) gives a cast letter: `s7_isCastIso_interchanger_castHom_snd/fst`, from the kit rows
  `isCast_interchanger_eqToHom_snd/fst`; `IsCastHom.assoc/assocInv` are the landed `PairSwapWordEquationMirrorCasts`'.
* **Transport of the argument along a 1-cell equation.** `s7_interchanger_congr_snd_hom/inv`, `_fst_*`: `Σ_{f,k}` and `Σ_{f,k'}` are the
  same letter when `k = k'` (the composite `(M ⊙ T ⊙ N) ⊗ U` versus its factor word).
* **Cast-word algebra for three and four letters** (`CastWord₃`, `CastWord₄` of `PairSwapWordEquationCastsB`/`PairSwapCastWordAlgebra`):
  whiskering, refinement of one letter into one or two letters, erasure of a cast letter, composition (`CastWord₃.congr₁/₂/₃`
  are the landed `PairSwapWordEquationMirrorCasts`' — imported, not duplicated).

No cell-level row (`isCast_*` of library cells, `*_hom_eqToHom`) and no instance of the (O) goal is here (`…S7.Splits`, `…S7.SplitsR`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section CastWordAlgebra
variable {B : Type u} [Bicategory.{w, v} B]

/-- A three-letter word whiskered on the left. -/
theorem CastWord₃.whiskerLeft {X Y Z : B} (e : X ⟶ Y) {f g : Y ⟶ Z} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : Y ⟶ Z}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} (h : CastWord₃ θ L₁ L₂ L₃) :
    CastWord₃ (e ◁ θ) (e ◁ L₁) (e ◁ L₂) (e ◁ L₃) := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  exact ⟨by rw [p], by rw [q], by rw [r], by rw [s], by
    simp only [Bicategory.whiskerLeft_comp, MonoidalBicategory.DualPair.whiskerLeft_eqToHom']⟩

/-- A three-letter word whiskered on the right. -/
theorem CastWord₃.whiskerRight {X Y Z : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} (h : CastWord₃ θ L₁ L₂ L₃) (e : Y ⟶ Z) :
    CastWord₃ (θ ▷ e) (L₁ ▷ e) (L₂ ▷ e) (L₃ ▷ e) := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  exact ⟨by rw [p], by rw [q], by rw [r], by rw [s], by
    simp only [Bicategory.comp_whiskerRight, MonoidalBicategory.DualPair.eqToHom_whiskerRight']⟩

/-- A four-letter word whiskered on the left. -/
theorem CastWord₄.whiskerLeft {X Y Z : B} (e : X ⟶ Y) {f g : Y ⟶ Z} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Y ⟶ Z}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} (h : CastWord₄ θ L₁ L₂ L₃ L₄) :
    CastWord₄ (e ◁ θ) (e ◁ L₁) (e ◁ L₂) (e ◁ L₃) (e ◁ L₄) := by
  obtain ⟨p, q, r, s, u, rfl⟩ := h
  exact ⟨by rw [p], by rw [q], by rw [r], by rw [s], by rw [u], by
    simp only [Bicategory.whiskerLeft_comp, MonoidalBicategory.DualPair.whiskerLeft_eqToHom']⟩

/-- A four-letter word whiskered on the right. -/
theorem CastWord₄.whiskerRight {X Y Z : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} (h : CastWord₄ θ L₁ L₂ L₃ L₄) (e : Y ⟶ Z) :
    CastWord₄ (θ ▷ e) (L₁ ▷ e) (L₂ ▷ e) (L₃ ▷ e) (L₄ ▷ e) := by
  obtain ⟨p, q, r, s, u, rfl⟩ := h
  exact ⟨by rw [p], by rw [q], by rw [r], by rw [s], by rw [u], by
    simp only [Bicategory.comp_whiskerRight, MonoidalBicategory.DualPair.eqToHom_whiskerRight']⟩

/-- A two-letter word whose first letter is a two-letter word is a three-letter word. -/
theorem CastWord₂.congr_left_castWord₂ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {a₁' b₁' a₁'' b₁'' : X ⟶ Y} {L₁' : a₁' ⟶ b₁'} {L₁'' : a₁'' ⟶ b₁''} (h : CastWord₂ θ L₁ L₂) (h₁ : CastWord₂ L₁ L₁' L₁'') :
    CastWord₃ θ L₁' L₁'' L₂ := by
  obtain ⟨p, q, r, rfl⟩ := h
  obtain ⟨p', q', r', rfl⟩ := h₁
  exact ⟨p.trans p', q', r'.trans q, r, by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A two-letter word whose second letter is a two-letter word is a three-letter word. -/
theorem CastWord₂.congr_right_castWord₂ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {a₂' b₂' a₂'' b₂'' : X ⟶ Y} {L₂' : a₂' ⟶ b₂'} {L₂'' : a₂'' ⟶ b₂''} (h : CastWord₂ θ L₁ L₂) (h₂ : CastWord₂ L₂ L₂' L₂'') :
    CastWord₃ θ L₁ L₂' L₂'' := by
  obtain ⟨p, q, r, rfl⟩ := h
  obtain ⟨p', q', r', rfl⟩ := h₂
  exact ⟨p, q.trans p', q', r'.trans r, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- A two-letter word whose first letter is a three-letter word is a four-letter word. -/
theorem CastWord₂.congr_left_castWord₃ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {a₁' b₁' a₁'' b₁'' a₁''' b₁''' : X ⟶ Y} {L₁' : a₁' ⟶ b₁'} {L₁'' : a₁'' ⟶ b₁''} {L₁''' : a₁''' ⟶ b₁'''} (h : CastWord₂ θ L₁ L₂)
    (h₁ : CastWord₃ L₁ L₁' L₁'' L₁''') : CastWord₄ θ L₁' L₁'' L₁''' L₂ := by
  obtain ⟨p, q, r, rfl⟩ := h
  obtain ⟨p', q', r', s', rfl⟩ := h₁
  exact ⟨p.trans p', q', r', s'.trans q, r, by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A two-letter word whose second letter is a three-letter word is a four-letter word. -/
theorem CastWord₂.congr_right_castWord₃ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {a₂' b₂' a₂'' b₂'' a₂''' b₂''' : X ⟶ Y} {L₂' : a₂' ⟶ b₂'} {L₂'' : a₂'' ⟶ b₂''} {L₂''' : a₂''' ⟶ b₂'''} (h : CastWord₂ θ L₁ L₂)
    (h₂ : CastWord₃ L₂ L₂' L₂'' L₂''') : CastWord₄ θ L₁ L₂' L₂'' L₂''' := by
  obtain ⟨p, q, r, rfl⟩ := h
  obtain ⟨p', q', r', s', rfl⟩ := h₂
  exact ⟨p, q.trans p', q', r', s'.trans r, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- A three-letter word whose first letter is a two-letter word is a four-letter word. -/
theorem CastWord₃.congr₁_castWord₂ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {L₃ : a₃ ⟶ b₃} {a₁' b₁' a₁'' b₁'' : X ⟶ Y} {L₁' : a₁' ⟶ b₁'} {L₁'' : a₁'' ⟶ b₁''} (h : CastWord₃ θ L₁ L₂ L₃)
    (h₁ : CastWord₂ L₁ L₁' L₁'') : CastWord₄ θ L₁' L₁'' L₂ L₃ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  obtain ⟨p', q', r', rfl⟩ := h₁
  exact ⟨p.trans p', q', r'.trans q, r, s, by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A three-letter word whose second letter is a two-letter word is a four-letter word. -/
theorem CastWord₃.congr₂_castWord₂ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {L₃ : a₃ ⟶ b₃} {a₂' b₂' a₂'' b₂'' : X ⟶ Y} {L₂' : a₂' ⟶ b₂'} {L₂'' : a₂'' ⟶ b₂''} (h : CastWord₃ θ L₁ L₂ L₃)
    (h₂ : CastWord₂ L₂ L₂' L₂'') : CastWord₄ θ L₁ L₂' L₂'' L₃ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  obtain ⟨p', q', r', rfl⟩ := h₂
  exact ⟨p, q.trans p', q', r'.trans r, s, by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A three-letter word whose third letter is a two-letter word is a four-letter word. -/
theorem CastWord₃.congr₃_castWord₂ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {L₃ : a₃ ⟶ b₃} {a₃' b₃' a₃'' b₃'' : X ⟶ Y} {L₃' : a₃' ⟶ b₃'} {L₃'' : a₃'' ⟶ b₃''} (h : CastWord₃ θ L₁ L₂ L₃)
    (h₃ : CastWord₂ L₃ L₃' L₃'') : CastWord₄ θ L₁ L₂ L₃' L₃'' := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  obtain ⟨p', q', r', rfl⟩ := h₃
  exact ⟨p, q, r.trans p', q', r'.trans s, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- A three-letter word whose first letter is a cast is the two-letter word of the others. -/
theorem CastWord₃.castWord₂_of_isCast₁ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {L₃ : a₃ ⟶ b₃} (h : CastWord₃ θ L₁ L₂ L₃) (h₁ : IsCast L₁) : CastWord₂ θ L₂ L₃ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  obtain ⟨p₁, rfl⟩ := h₁
  exact ⟨p.trans (p₁.trans q), r, s, by simp only [eqToHom_trans_assoc]⟩

/-- A three-letter word whose second letter is a cast is the two-letter word of the others. -/
theorem CastWord₃.castWord₂_of_isCast₂ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {L₃ : a₃ ⟶ b₃} (h : CastWord₃ θ L₁ L₂ L₃) (h₂ : IsCast L₂) : CastWord₂ θ L₁ L₃ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  obtain ⟨p₂, rfl⟩ := h₂
  exact ⟨p, q.trans (p₂.trans r), s, by simp only [eqToHom_trans_assoc]⟩

/-- A three-letter word whose third letter is a cast is the two-letter word of the others. -/
theorem CastWord₃.castWord₂_of_isCast₃ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {L₃ : a₃ ⟶ b₃} (h : CastWord₃ θ L₁ L₂ L₃) (h₃ : IsCast L₃) : CastWord₂ θ L₁ L₂ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  obtain ⟨p₃, rfl⟩ := h₃
  exact ⟨p, q, r.trans (p₃.trans s), by simp only [eqToHom_trans]⟩

/-- A one-letter word whose letter is a three-letter word is a three-letter word. -/
theorem CastWord₁.trans_castWord₃ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} (h : CastWord₁ θ L) (h' : CastWord₃ L L₁ L₂ L₃) : CastWord₃ θ L₁ L₂ L₃ := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', r', s', rfl⟩ := h'
  exact ⟨p.trans p', q', r', s'.trans q, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- A one-letter word whose letter is a four-letter word is a four-letter word. -/
theorem CastWord₁.trans_castWord₄ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} (h : CastWord₁ θ L) (h' : CastWord₄ L L₁ L₂ L₃ L₄) :
    CastWord₄ θ L₁ L₂ L₃ L₄ := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', r', s', u', rfl⟩ := h'
  exact ⟨p.trans p', q', r', s', u'.trans q, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- A one-letter word and a three-letter word compose to a four-letter word. -/
theorem CastWord₄.of_comp₁₃ {X Y : B} {f g k : X ⟶ Y} {θ : f ⟶ g} {θ' : g ⟶ k} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} (h : CastWord₁ θ L₁) (h' : CastWord₃ θ' L₂ L₃ L₄) :
    CastWord₄ (θ ≫ θ') L₁ L₂ L₃ L₄ := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', r', s', rfl⟩ := h'
  exact ⟨p, q.trans p', q', r', s', by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A three-letter word and a one-letter word compose to a four-letter word. -/
theorem CastWord₄.of_comp₃₁ {X Y : B} {f g k : X ⟶ Y} {θ : f ⟶ g} {θ' : g ⟶ k} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} (h : CastWord₃ θ L₁ L₂ L₃) (h' : CastWord₁ θ' L₄) :
    CastWord₄ (θ ≫ θ') L₁ L₂ L₃ L₄ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h'
  exact ⟨p, q, r, s.trans p', q', by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A one-letter word and a two-letter word compose to a three-letter word. -/
theorem CastWord₃.of_comp₁₂ {X Y : B} {f g k : X ⟶ Y} {θ : f ⟶ g} {θ' : g ⟶ k} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} (h : CastWord₁ θ L₁) (h' : CastWord₂ θ' L₂ L₃) : CastWord₃ (θ ≫ θ') L₁ L₂ L₃ := by
  obtain ⟨p, q, rfl⟩ := h
  obtain ⟨p', q', r', rfl⟩ := h'
  exact ⟨p, q.trans p', q', r', by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A two-letter word and a one-letter word compose to a three-letter word. -/
theorem CastWord₃.of_comp₂₁ {X Y : B} {f g k : X ⟶ Y} {θ : f ⟶ g} {θ' : g ⟶ k} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y}
    {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃} (h : CastWord₂ θ L₁ L₂) (h' : CastWord₁ θ' L₃) : CastWord₃ (θ ≫ θ') L₁ L₂ L₃ := by
  obtain ⟨p, q, r, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h'
  exact ⟨p, q, r.trans p', q', by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-! ### The cast-word facts as rewrite equations (for the assembly: `rw [h.eq_reassoc]`) -/

/-- A one-letter word as an equation with a continuation (`reassoc` form). -/
theorem CastWord₁.eq_reassoc {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} (h : CastWord₁ θ L) {e : X ⟶ Y}
    (ρ : g ⟶ e) : θ ≫ ρ = eqToHom h.choose ≫ L ≫ eqToHom h.choose_spec.choose ≫ ρ := by
  exact (congrArg (fun z => z ≫ ρ) h.choose_spec.choose_spec).trans (by simp only [Category.assoc])

theorem CastWord₂.eq_reassoc {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    (h : CastWord₂ θ L₁ L₂) {e : X ⟶ Y} (ρ : g ⟶ e) :
    θ ≫ ρ = eqToHom h.choose ≫ L₁ ≫ eqToHom h.choose_spec.choose ≫ L₂ ≫ eqToHom h.choose_spec.choose_spec.choose ≫ ρ := by
  exact (congrArg (fun z => z ≫ ρ) h.choose_spec.choose_spec.choose_spec).trans (by simp only [Category.assoc])

theorem CastWord₃.eq_reassoc {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃}
    (h : CastWord₃ θ L₁ L₂ L₃) {e : X ⟶ Y} (ρ : g ⟶ e) :
    θ ≫ ρ = eqToHom h.choose ≫ L₁ ≫ eqToHom h.choose_spec.choose ≫ L₂ ≫ eqToHom h.choose_spec.choose_spec.choose ≫ L₃ ≫
      eqToHom h.choose_spec.choose_spec.choose_spec.choose ≫ ρ := by
  exact (congrArg (fun z => z ≫ ρ) h.choose_spec.choose_spec.choose_spec.choose_spec).trans (by simp only [Category.assoc])

theorem CastWord₄.eq_reassoc {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    {L₃ : a₃ ⟶ b₃} {L₄ : a₄ ⟶ b₄} (h : CastWord₄ θ L₁ L₂ L₃ L₄) {e : X ⟶ Y} (ρ : g ⟶ e) :
    θ ≫ ρ = eqToHom h.choose ≫ L₁ ≫ eqToHom h.choose_spec.choose ≫ L₂ ≫ eqToHom h.choose_spec.choose_spec.choose ≫ L₃ ≫
      eqToHom h.choose_spec.choose_spec.choose_spec.choose ≫ L₄ ≫ eqToHom h.choose_spec.choose_spec.choose_spec.choose_spec.choose ≫ ρ := by
  exact (congrArg (fun z => z ≫ ρ) h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec).trans (by simp only [Category.assoc])

end CastWordAlgebra

namespace MonoidalBicategory

section Generic
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Transport of an argument along a 1-cell equation -/

/-- `Σ_{f,k}` is `Σ_{f,k'}` when `k = k'` (the argument written as its factor word). -/
theorem s7_interchanger_congr_snd_hom {X X' Y Y' : B} (f : X ⟶ X') {k k' : Y ⟶ Y'} (e : k = k') :
    CastWord₁ (interchanger f k).hom (interchanger f k').hom := by
  subst e; exact CastWord₁.refl _

theorem s7_interchanger_congr_snd_inv {X X' Y Y' : B} (f : X ⟶ X') {k k' : Y ⟶ Y'} (e : k = k') :
    CastWord₁ (interchanger f k).inv (interchanger f k').inv := by
  subst e; exact CastWord₁.refl _

theorem s7_interchanger_congr_fst_hom {X X' Y Y' : B} {f f' : X ⟶ X'} (e : f = f') (k : Y ⟶ Y') :
    CastWord₁ (interchanger f k).hom (interchanger f' k).hom := by
  subst e; exact CastWord₁.refl _

theorem s7_interchanger_congr_fst_inv {X X' Y Y' : B} {f f' : X ⟶ X'} (e : f = f') (k : Y ⟶ Y') :
    CastWord₁ (interchanger f k).inv (interchanger f' k).inv := by
  subst e; exact CastWord₁.refl _

/-! ### (C) as two-letter words -/

/-- (C, right) `Σ_{f, k ⊙ k'} = Σ_{f,k} ▷ (U_{X'} ⊗ k') ; (U_X ⊗ k) ◁ Σ_{f,k'}` up to casts. -/
theorem s7_splitR_hom {X X' Y Y' Y'' : B} (f : X ⟶ X') (k : Y ⟶ Y') (k' : Y' ⟶ Y'') :
    CastWord₂ (interchanger f (k ≫ k')).hom ((interchanger f k).hom ▷ (𝟙 X' ⊗ₘ k')) ((𝟙 X ⊗ₘ k) ◁ (interchanger f k').hom) :=
  ⟨id_tensorHom_comp_comp_eq f k k', Bicategory.Strict.assoc _ _ _, comp_comp_id_tensorHom_eq f k k',
    interchanger_comp_right_eqToHom f k k'⟩

/-- (C, right) inverted: `Σ_{f, k ⊙ k'}⁻¹ = (U_X ⊗ k) ◁ Σ_{f,k'}⁻¹ ; Σ_{f,k}⁻¹ ▷ (U_{X'} ⊗ k')` (the last factor passes first). -/
theorem s7_splitR_inv {X X' Y Y' Y'' : B} (f : X ⟶ X') (k : Y ⟶ Y') (k' : Y' ⟶ Y'') :
    CastWord₂ (interchanger f (k ≫ k')).inv ((𝟙 X ⊗ₘ k) ◁ (interchanger f k').inv) ((interchanger f k).inv ▷ (𝟙 X' ⊗ₘ k')) := by
  have h : CastWord₂ (interchanger f (k ≫ k')).hom (whiskerRightIso (interchanger f k) (𝟙 X' ⊗ₘ k')).hom
      (whiskerLeftIso (𝟙 X ⊗ₘ k) (interchanger f k')).hom := by
    simpa only [whiskerRightIso_hom, whiskerLeftIso_hom] using s7_splitR_hom f k k'
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv] using CastWord₂.inv_of_hom h

/-- (C, left) `Σ_{f ⊙ f', k} = (f ⊗ U_Y) ◁ Σ_{f',k} ; Σ_{f,k} ▷ (f' ⊗ U_{Y'})` up to casts. -/
theorem s7_splitL_hom {X X' X'' Y Y' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (k : Y ⟶ Y') :
    CastWord₂ (interchanger (f ≫ f') k).hom ((f ⊗ₘ 𝟙 Y) ◁ (interchanger f' k).hom) ((interchanger f k).hom ▷ (f' ⊗ₘ 𝟙 Y')) :=
  ⟨comp_tensorHom_id_comp_eq f f' k, (Bicategory.Strict.assoc _ _ _).symm, comp_id_tensorHom_comp_eq f f' k,
    interchanger_comp_left_eqToHom f f' k⟩

/-- (C, left) inverted: `Σ_{f ⊙ f', k}⁻¹ = Σ_{f,k}⁻¹ ▷ (f' ⊗ U_{Y'}) ; (f ⊗ U_Y) ◁ Σ_{f',k}⁻¹` (the first factor passes first). -/
theorem s7_splitL_inv {X X' X'' Y Y' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (k : Y ⟶ Y') :
    CastWord₂ (interchanger (f ≫ f') k).inv ((interchanger f k).inv ▷ (f' ⊗ₘ 𝟙 Y')) ((f ⊗ₘ 𝟙 Y) ◁ (interchanger f' k).inv) := by
  have h : CastWord₂ (interchanger (f ≫ f') k).hom (whiskerLeftIso (f ⊗ₘ 𝟙 Y) (interchanger f' k)).hom
      (whiskerRightIso (interchanger f k) (f' ⊗ₘ 𝟙 Y')).hom := by
    simpa only [whiskerRightIso_hom, whiskerLeftIso_hom] using s7_splitL_hom f f' k
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv] using CastWord₂.inv_of_hom h

/-! ### Cast factors give cast letters -/

/-- The interchanger at a cast second argument is a cast (kit row `isCast_interchanger_eqToHom_snd`). -/
theorem s7_isCastIso_interchanger_castHom_snd {X X' Y Y' : B} (f : X ⟶ X') {k : Y ⟶ Y'} (h : IsCastHom k) :
    IsCastIso (interchanger f k) := by
  obtain ⟨p, rfl⟩ := h; exact isCast_interchanger_eqToHom_snd f p

/-- The interchanger at a cast first argument is a cast (kit row `isCast_interchanger_eqToHom_fst`). -/
theorem s7_isCastIso_interchanger_castHom_fst {X X' Y Y' : B} {f : X ⟶ X'} (h : IsCastHom f) (k : Y ⟶ Y') :
    IsCastIso (interchanger f k) := by
  obtain ⟨p, rfl⟩ := h; exact isCast_interchanger_eqToHom_fst p k

end Generic

end MonoidalBicategory

end Cattrace
