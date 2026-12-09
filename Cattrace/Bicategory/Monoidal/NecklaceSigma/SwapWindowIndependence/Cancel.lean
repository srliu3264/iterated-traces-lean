import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.Bricks
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.Steps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.StepsD7a
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.StepsD7b

/-!
# D7c/D7d: the inverse window of a Σ-move and the cancellation core (`swapCellSp_comp_swapCellSp`, node B)

Part of the head `SwapWindowIndependence` (G2 hand cb, 2026-11-17). A window `W : SwapWindow sp i sp₁` of the move `(e₁, e₂) ↦ (e₂, e₁)` is
read backwards as a window `W.inv : SwapWindow sp₁ i sp₂` of the swapped order (whose events at `i` are `e₂, e₁`: D7a) with the SAME rest, the
prefix followed by the block braid of the inputs and the suffix preceded by the block braid of the outputs (D7b: the standard window with `e₂`
first is the standard window with `e₁` first on the braided arrangement). B4 then identifies any window of `sp₁ → sp₂` with `W.inv`, and the
cancellation `swapCellSp W ≫ swapCellSp W.inv = cast` is the cancellation core D7d: `Σ_{f,ĝ} ≫ cast ≫ β ◁ Σ_{g,f̂} ▷ β'` is a cast ((Σ-b)
`blockInterchange_inv_braid_cancel` at depth `R`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Arrangements of the two events in either order -/

/-- The window arrangements of the two events in either order are permutations of each other. -/
theorem windowIn_perm_swap (a b : Ev n) (ρ : List (Strand m)) :
    (windowIn (r := r) a b ρ).Perm (windowIn (r := r) b a ρ) := by
  simp only [windowIn]
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right ρ

/-- The output arrangements of the two events in either order are permutations of each other. -/
theorem windowOut_perm_swap (a b : Ev n) (ρ : List (Strand m)) :
    (windowOut (r := r) a b ρ).Perm (windowOut (r := r) b a ρ) := by
  simp only [windowOut]
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right ρ

/-- The window arrangement of the swapped order's events at `i` is the window arrangement of `(ℓ i.succ, ℓ i.castSucc)` (D7a). -/
theorem windowIn_swapPos_eq (ℓ : Order n) (i : Pos n) (ρ : List (Strand m)) :
    windowIn (r := r) (ℓ i.succ) (ℓ i.castSucc) ρ = windowIn (r := r) (swapPos ℓ i i.castSucc) (swapPos ℓ i i.succ) ρ := by
  rw [swapPos_castSucc, swapPos_succ]

theorem windowOut_swapPos_eq (ℓ : Order n) (i : Pos n) (ρ : List (Strand m)) :
    windowOut (r := r) (ℓ i.succ) (ℓ i.castSucc) ρ = windowOut (r := r) (swapPos ℓ i i.castSucc) (swapPos ℓ i i.succ) ρ := by
  rw [swapPos_castSucc, swapPos_succ]

/-! ### The standard windows and the standard swap at equal events (casts) -/

/-- `windowFirst` at equal events, through the casts of the arrangements. -/
theorem windowFirst_cast (I : Interp r B) {a a' b b' : Ev n} (ha : a = a') (hb : b = b') (ρ : List (Strand m)) :
    windowFirst I a b ρ =
      eqToHom (congrArg (tensorStrands I.obj) (by rw [ha, hb] : windowIn (r := r) a b ρ = windowIn (r := r) a' b' ρ)) ≫
        windowFirst I a' b' ρ ≫
        eqToHom (congrArg (tensorStrands I.obj) (by rw [ha, hb] : windowOut (r := r) a' b' ρ = windowOut (r := r) a b ρ)) := by
  subst ha hb; simp

/-- `windowSecond` at equal events, through the casts of the arrangements. -/
theorem windowSecond_cast (I : Interp r B) {a a' b b' : Ev n} (ha : a = a') (hb : b = b') (ρ : List (Strand m)) :
    windowSecond I a b ρ =
      eqToHom (congrArg (tensorStrands I.obj) (by rw [ha, hb] : windowIn (r := r) a b ρ = windowIn (r := r) a' b' ρ)) ≫
        windowSecond I a' b' ρ ≫
        eqToHom (congrArg (tensorStrands I.obj) (by rw [ha, hb] : windowOut (r := r) a' b' ρ = windowOut (r := r) a b ρ)) := by
  subst ha hb; simp

/-- `standardSwap` at equal events: the standard swap at `(a', b')` whiskered by the casts of the arrangements is the standard swap at
`(a, b)` up to casts. -/
theorem standardSwap_cast (I : Interp r B) {a a' b b' : Ev n} (ha : a = a') (hb : b = b') (ρ : List (Strand m)) :
    CastConj (standardSwap I a b ρ)
      ((eqToHom (congrArg (tensorStrands I.obj) (by rw [ha, hb] : windowIn (r := r) a b ρ = windowIn (r := r) a' b' ρ)) ◁
          standardSwap I a' b' ρ) ▷
        eqToHom (congrArg (tensorStrands I.obj) (by rw [ha, hb] : windowOut (r := r) a' b' ρ = windowOut (r := r) a b ρ))) := by
  subst ha hb
  refine ⟨by simp, by simp, ?_⟩
  simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToHom_trans_assoc, eqToHom_trans]

/-! ### D7c: the inverse window -/

/-- **The inverse window** of `W : SwapWindow sp i sp₁`: the same rest, the prefix followed by the block braid of the inputs (onto the
swapped order's window arrangement), the suffix preceded by the block braid of the outputs; spelled by the same events (D7a), the windows'
1-cells by the QS.2 identities (D7b). `h` identifies the two spellings of `ℓ` (`swapPos (swapPos ℓ i) i = ℓ`, S0). -/
def SwapWindow.inv {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp₁ : Spelling I (swapPos ℓ i)}
    (W : SwapWindow sp i sp₁) {sp₂ : Spelling I (swapPos (swapPos ℓ i) i)} (h : sp.eval = sp₂.eval) : SwapWindow sp₁ i sp₂ where
  ρ := W.ρ
  prefix_ := W.prefix_ ≫ (blockBraidIn I (ℓ i.castSucc) (ℓ i.succ) W.ρ ≫
    eqToHom (congrArg (tensorStrands I.obj) (windowIn_swapPos_eq ℓ i W.ρ)))
  suffix_ := (eqToHom (congrArg (tensorStrands I.obj) (windowOut_swapPos_eq ℓ i W.ρ).symm) ≫
    blockBraidOut I (ℓ i.succ) (ℓ i.castSucc) W.ρ) ≫ W.suffix_
  prefix_spelled := by
    rw [orderList_swapPos_take]
    refine W.prefix_spelled.comp_word
      ((blockBraidIn_isBraidWord I _ _ _).comp (IsBraidWord.cast I.obj (windowIn_swapPos_eq ℓ i W.ρ))) ?_
    rw [← windowIn_swapPos_eq]
    exact (windowIn_perm_swap _ _ _).nodup_iff.mp W.prefix_spelled.tgt_nodup
  suffix_spelled := by
    rw [orderList_swapPos_drop]
    refine IsSpelledBy.word_comp
      ((IsBraidWord.cast I.obj (windowOut_swapPos_eq ℓ i W.ρ).symm).comp (blockBraidOut_isBraidWord I _ _ _)) ?_ W.suffix_spelled
    rw [← windowOut_swapPos_eq]
    exact (windowOut_perm_swap _ _ _).nodup_iff.mp W.suffix_spelled.src_nodup
  disj₁ := by rw [swapPos_castSucc, swapPos_succ]; exact W.disj₂
  disj₂ := by rw [swapPos_castSucc, swapPos_succ]; exact W.disj₁
  eval_first := by
    rw [W.eval_second, windowSecond_eq_blockBraid, windowFirst_cast I (swapPos_castSucc ℓ i).symm (swapPos_succ ℓ i).symm]
    simp only [Category.assoc]
  eval_second := by
    rw [← h, W.eval_first, windowFirst_eq_blockBraid, windowSecond_cast I (swapPos_castSucc ℓ i).symm (swapPos_succ ℓ i).symm]
    simp only [Category.assoc]

/-! ### D7d: the cancellation core -/

/-! #### Private helpers of D7d (G2 hand lv, 2026-11-17): the slot `(−) ⊗ U_R` on `CastConj`, the depth-0 core from (Σ-b), its lift,
and the bookkeeping of the casts over variable objects (every list object a variable with its cast equation, so that `subst` removes
the carrier's casts — the technique of D7b). -/

open scoped CategoryTheory.Prod in
/-- The slot `− ⊗ U_R` preserves cast conjugation (`tensor_map₂_eqToHom_id` for the two casts). -/
private theorem castConj_slot_lv {X Y : B} {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) (R : B) :
    CastConj ((tensorFun B).map₂ (W ×ₘ 𝟙 (𝟙 R) : s ×ₘ 𝟙 R ⟶ t ×ₘ 𝟙 R))
      ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 R) : s' ×ₘ 𝟙 R ⟶ t' ×ₘ 𝟙 R)) := by
  obtain ⟨p, q, rfl⟩ := h
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact CastConj.refl _

open scoped CategoryTheory.Prod in
/-- `(u ◁ θ) ⊗ U_R` is `(u ⊗ U_R) ◁ (θ ⊗ U_R)` up to the tensorator casts (`map₂_whisker_left`, cubical strictness). -/
private theorem castConj_slot_whiskerLeft_lv {P Q Q' : B} (u : P ⟶ Q) {s t : Q ⟶ Q'} (θ : s ⟶ t) (R : B) :
    CastConj ((u ⊗ₘ 𝟙 R) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 R) : s ×ₘ 𝟙 R ⟶ t ×ₘ 𝟙 R))
      ((tensorFun B).map₂ ((u ◁ θ) ×ₘ 𝟙 (𝟙 R) : (u ≫ s) ×ₘ 𝟙 R ⟶ (u ≫ t) ×ₘ 𝟙 R)) := by
  have key := (tensorFun B).map₂_whisker_left (g := s ×ₘ 𝟙 R) (h := t ×ₘ 𝟙 R) (u ×ₘ 𝟙 R) (θ ×ₘ 𝟙 (𝟙 R))
  have e : ((u ◁ θ) ×ₘ 𝟙 (𝟙 R) : (u ≫ s) ×ₘ 𝟙 R ⟶ (u ≫ t) ×ₘ 𝟙 R) =
      (𝟙 (u ≫ s) ×ₘ eqToHom (Category.id_comp (𝟙 R)).symm) ≫
        ((u ×ₘ 𝟙 R) ◁ (θ ×ₘ 𝟙 (𝟙 R) : s ×ₘ 𝟙 R ⟶ t ×ₘ 𝟙 R)) ≫ (𝟙 (u ≫ t) ×ₘ eqToHom (Category.id_comp (𝟙 R))) :=
    Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, key, tensor_map₂_id_eqToHom, tensor_map₂_id_eqToHom]
  exact CastConj.comp_left (IsCast.eqToHom _) (CastConj.comp_right
    (CastConj.comp_left (isCast_mapComp_tensorHom_id_left u R _)
      (CastConj.comp_right (CastConj.refl _) (IsCastIso.inv (isCast_mapComp_tensorHom_id_left u R _)))) (IsCast.eqToHom _))

open scoped CategoryTheory.Prod in
/-- `(θ ▷ v) ⊗ U_R` is `(θ ⊗ U_R) ▷ (v ⊗ U_R)` up to the tensorator casts (`map₂_whisker_right`, cubical strictness). -/
private theorem castConj_slot_whiskerRight_lv {P Q Q' : B} {s t : P ⟶ Q} (θ : s ⟶ t) (v : Q ⟶ Q') (R : B) :
    CastConj ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 R) : s ×ₘ 𝟙 R ⟶ t ×ₘ 𝟙 R) ▷ (v ⊗ₘ 𝟙 R))
      ((tensorFun B).map₂ ((θ ▷ v) ×ₘ 𝟙 (𝟙 R) : (s ≫ v) ×ₘ 𝟙 R ⟶ (t ≫ v) ×ₘ 𝟙 R)) := by
  have key := (tensorFun B).map₂_whisker_right (f := s ×ₘ 𝟙 R) (g := t ×ₘ 𝟙 R) (θ ×ₘ 𝟙 (𝟙 R)) (v ×ₘ 𝟙 R)
  have e : ((θ ▷ v) ×ₘ 𝟙 (𝟙 R) : (s ≫ v) ×ₘ 𝟙 R ⟶ (t ≫ v) ×ₘ 𝟙 R) =
      (𝟙 (s ≫ v) ×ₘ eqToHom (Category.id_comp (𝟙 R)).symm) ≫
        ((θ ×ₘ 𝟙 (𝟙 R) : s ×ₘ 𝟙 R ⟶ t ×ₘ 𝟙 R) ▷ (v ×ₘ 𝟙 R)) ≫ (𝟙 (t ≫ v) ×ₘ eqToHom (Category.id_comp (𝟙 R))) :=
    Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, key, tensor_map₂_id_eqToHom, tensor_map₂_id_eqToHom]
  exact CastConj.comp_left (IsCast.eqToHom _) (CastConj.comp_right
    (CastConj.comp_left (isCast_mapComp_tensorHom_id_left s R _)
      (CastConj.comp_right (CastConj.refl _) (IsCastIso.inv (isCast_mapComp_tensorHom_id_left t R _)))) (IsCast.eqToHom _))

open scoped CategoryTheory.Prod in
/-- `θ ▷ 𝟙` is `θ` up to the (strict) right unitor casts. -/
private theorem castConj_whiskerRight_id_lv {X Y : B} {s t : X ⟶ Y} (θ : s ⟶ t) : CastConj (θ ▷ 𝟙 Y) θ := by
  refine ⟨(Category.comp_id s).symm, Category.comp_id t, ?_⟩
  rw [Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
  simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

open scoped CategoryTheory.Prod in
/-- **The depth-0 core**: `(b_{X₁,X₂} ◁ Σ_{g,f}) ▷ b_{X₂',X₁'}` is `Σ_{f,g}⁻¹` up to casts — (Σ-b) `blockInterchange_inv_whiskerRight_braid`
whiskered by the second crossing, `b ⊙ b = 𝟙` (`braid_braid_eq_id`). -/
private theorem core_depth0_lv {X₁ X₁' X₂ X₂' : B} (f : X₁ ⟶ X₁') (g : X₂ ⟶ X₂') :
    CastConj ((braid X₁ X₂ ◁ (blockInterchange g f).hom) ▷ braid X₂' X₁') (blockInterchange f g).inv := by
  have h := congrArg (fun θ => θ ▷ braid X₂' X₁') (blockInterchange_inv_whiskerRight_braid f g)
  simp only [Bicategory.comp_whiskerRight, eqToHom_whiskerRight] at h
  have c1 : CastConj ((blockInterchange f g).inv ▷ 𝟙 _) (blockInterchange f g).inv := castConj_whiskerRight_id_lv _
  have c2 : CastConj ((blockInterchange f g).inv ▷ (braid X₁' X₂' ≫ braid X₂' X₁')) ((blockInterchange f g).inv ▷ 𝟙 _) :=
    castConj_whiskerRight_congr _ (SyllepticMonoidalBicategory.braid_braid_eq_id _ _)
  have c3 := castConj_whiskerRight_comp (blockInterchange f g).inv (braid X₁' X₂') (braid X₂' X₁')
  have c4 : CastConj ((braid X₁ X₂ ◁ (blockInterchange g f).hom) ▷ braid X₂' X₁')
      (((blockInterchange f g).inv ▷ braid X₁' X₂') ▷ braid X₂' X₁') := ⟨_, _, h⟩
  exact CastConj.trans (CastConj.trans (CastConj.trans c1 c2) c3) c4

open scoped CategoryTheory.Prod in
/-- **The depth-`R` core**: the depth-0 core lifted through the slot `(−) ⊗ U_R` and the slot distributed over the whiskers. -/
private theorem core_depthR_lv {X₁ X₁' X₂ X₂' : B} (f : X₁ ⟶ X₁') (g : X₂ ⟶ X₂') (R : B) :
    CastConj ((braid X₁ X₂ ⊗ₘ 𝟙 R) ◁
        ((tensorFun B).map₂ ((blockInterchange g f).hom ×ₘ 𝟙 (𝟙 R) :
          ((𝟙 X₂ ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X₁')) ×ₘ 𝟙 R ⟶ ((g ⊗ₘ 𝟙 X₁) ≫ (𝟙 X₂' ⊗ₘ f)) ×ₘ 𝟙 R) ▷ (braid X₂' X₁' ⊗ₘ 𝟙 R)))
      ((tensorFun B).map₂ ((blockInterchange f g).inv ×ₘ 𝟙 (𝟙 R) :
          ((f ⊗ₘ 𝟙 X₂) ≫ (𝟙 X₁' ⊗ₘ g)) ×ₘ 𝟙 R ⟶ ((𝟙 X₁ ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 X₂')) ×ₘ 𝟙 R)) := by
  have h0 := castConj_slot_lv (core_depth0_lv f g) R
  have h1 := castConj_slot_whiskerRight_lv (braid X₁ X₂ ◁ (blockInterchange g f).hom) (braid X₂' X₁') R
  have h2 := CastConj.whiskerRight (castConj_slot_whiskerLeft_lv (braid X₁ X₂) (blockInterchange g f).hom R)
    (braid X₂' X₁' ⊗ₘ 𝟙 R)
  have h3 := castConj_whisker_assoc (braid X₁ X₂ ⊗ₘ 𝟙 R)
    ((tensorFun B).map₂ ((blockInterchange g f).hom ×ₘ 𝟙 (𝟙 R) :
      ((𝟙 X₂ ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X₁')) ×ₘ 𝟙 R ⟶ ((g ⊗ₘ 𝟙 X₁) ≫ (𝟙 X₂' ⊗ₘ f)) ×ₘ 𝟙 R)) (braid X₂' X₁' ⊗ₘ 𝟙 R)
  exact CastConj.trans (CastConj.trans (CastConj.trans h0 h1) h2) h3

open scoped CategoryTheory.Prod in
/-- **The cancellation at depth `R`, as an `IsCast`**: `Σ⁻¹_{f,g} ⊗ U_R`, then the cast, then `(b ⊗ U_R) ◁ (Σ⁻¹_{g,f} ⊗ U_R) ▷ (b' ⊗ U_R)` is a
cast: by the depth-`R` core the first factor is `(b ⊗ U_R) ◁ (Σ_{g,f} ⊗ U_R) ▷ (b' ⊗ U_R)` up to casts, and `Σ_{g,f} ⊙ Σ⁻¹_{g,f} = 𝟙`. -/
private theorem cancel_depthR_lv {X₁ X₁' X₂ X₂' : B} (f : X₁ ⟶ X₁') (g : X₂ ⟶ X₂') (R : B)
    (q₀ : (((𝟙 X₁ ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 X₂')) ⊗ₘ 𝟙 R) =
      (braid X₁ X₂ ⊗ₘ 𝟙 R) ≫ (((g ⊗ₘ 𝟙 X₁) ≫ (𝟙 X₂' ⊗ₘ f)) ⊗ₘ 𝟙 R) ≫ (braid X₂' X₁' ⊗ₘ 𝟙 R)) :
    IsCast ((tensorFun B).map₂ ((blockInterchange f g).inv ×ₘ 𝟙 (𝟙 R) :
          ((f ⊗ₘ 𝟙 X₂) ≫ (𝟙 X₁' ⊗ₘ g)) ×ₘ 𝟙 R ⟶ ((𝟙 X₁ ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 X₂')) ×ₘ 𝟙 R) ≫ eqToHom q₀ ≫
        (braid X₁ X₂ ⊗ₘ 𝟙 R) ◁
          ((tensorFun B).map₂ ((blockInterchange g f).inv ×ₘ 𝟙 (𝟙 R) :
            ((g ⊗ₘ 𝟙 X₁) ≫ (𝟙 X₂' ⊗ₘ f)) ×ₘ 𝟙 R ⟶ ((𝟙 X₂ ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X₁')) ×ₘ 𝟙 R) ▷ (braid X₂' X₁' ⊗ₘ 𝟙 R))) := by
  obtain ⟨p, q, e⟩ := core_depthR_lv f g R
  rw [e]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  have hNM : ((blockInterchange g f).hom ×ₘ 𝟙 (𝟙 R) : ((𝟙 X₂ ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X₁')) ×ₘ 𝟙 R ⟶ ((g ⊗ₘ 𝟙 X₁) ≫ (𝟙 X₂' ⊗ₘ f)) ×ₘ 𝟙 R) ≫
      ((blockInterchange g f).inv ×ₘ 𝟙 (𝟙 R) : ((g ⊗ₘ 𝟙 X₁) ≫ (𝟙 X₂' ⊗ₘ f)) ×ₘ 𝟙 R ⟶ ((𝟙 X₂ ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X₁')) ×ₘ 𝟙 R) = 𝟙 _ :=
    Prod.ext (by simp) (by simp)
  rw [hNM, PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.comp_id]
  exact IsCast.eqToHom _


omit [SymmetricMonoidalBicategory B] in
/-- A cast appended to a three-fold composite that is a cast. -/
private theorem isCast_three_tail_lv {X Y : B} {a b c d e : X ⟶ Y} {θ₁ : a ⟶ b} {θ₂ : b ⟶ c} {θ₃ : c ⟶ d} {φ : d ⟶ e}
    (h : IsCast (θ₁ ≫ θ₂ ≫ θ₃)) (hφ : IsCast φ) : IsCast (θ₁ ≫ θ₂ ≫ θ₃ ≫ φ) := by
  have := IsCast.comp h hφ
  simpa only [Category.assoc] using this

/-- **Bookkeeping over variable objects**: the cancellation core at the flat objects `G₁, …` (`hcore`), read through the casts of the carrier
(`A, A', Bo, Bo'` the window objects, `F₁, …` the nested flat objects of S4″, `U₁, …` the `U_I ⊗ −` objects of the block braids; every cast
1-cell a variable `a₁, …` with its equation), is the cancellation on the carrier: `subst` removes every cast, and the strict unitors and
associators do the rest. -/
private theorem assemble_lv
    {A A' Bo Bo' F₁ F₁' F₂ F₂' G₁ G₁' G₂ G₂' U₁ U₂ U₃ U₄ : B}
    {W₁ W₂ : A ⟶ Bo} {V₁ V₂ : A' ⟶ Bo'} {Bin : A ⟶ A'} {Bout : Bo' ⟶ Bo}
    {S₁ T₁ : F₁ ⟶ F₁'} {S₂ T₂ : F₂ ⟶ F₂'} {s₁ t₁ : G₁ ⟶ G₁'} {s₂ t₂ : G₂ ⟶ G₂'}
    {M₁ : s₁ ⟶ t₁} {M₂ : s₂ ⟶ t₂} {β : G₁ ⟶ G₂} {β' : G₂' ⟶ G₁'} {β₀ : U₁ ⟶ U₂} {β₀' : U₃ ⟶ U₄}
    {a₁ : A ⟶ F₁} {b₁ : F₁' ⟶ Bo} {a₂ : A' ⟶ F₂} {b₂ : F₂' ⟶ Bo'}
    {d₁ : F₁ ⟶ G₁} {d₁' : G₁' ⟶ F₁'} {d₂ : F₂ ⟶ G₂} {d₂' : G₂' ⟶ F₂'}
    {e₁ : A ⟶ U₁} {e₂ : U₂ ⟶ A'} {v₁ : U₁ ⟶ G₁} {v₂ : G₂ ⟶ U₂}
    {x₁ : Bo' ⟶ U₃} {x₂ : U₄ ⟶ Bo} {y₁ : U₃ ⟶ G₂'} {y₂ : G₁' ⟶ U₄}
    {hA : A = F₁} {hB : F₁' = Bo} {hA' : A' = F₂} {hB' : F₂' = Bo'}
    {c₁ : F₁ = G₁} {c₁' : G₁' = F₁'} {c₂ : F₂ = G₂} {c₂' : G₂' = F₂'}
    {h₁ : A = U₁} {h₂ : U₂ = A'} {u₁ : U₁ = G₁} {u₂ : G₂ = U₂}
    {k₁ : Bo' = U₃} {k₂ : U₄ = Bo} {w₁ : U₃ = G₂'} {w₂ : G₁' = U₄}
    (ha₁ : a₁ = eqToHom hA) (hb₁ : b₁ = eqToHom hB) (ha₂ : a₂ = eqToHom hA') (hb₂ : b₂ = eqToHom hB')
    (hd₁ : d₁ = eqToHom c₁) (hd₁' : d₁' = eqToHom c₁') (hd₂ : d₂ = eqToHom c₂) (hd₂' : d₂' = eqToHom c₂')
    (he₁ : e₁ = eqToHom h₁) (he₂ : e₂ = eqToHom h₂) (hv₁ : v₁ = eqToHom u₁) (hv₂ : v₂ = eqToHom u₂)
    (hx₁ : x₁ = eqToHom k₁) (hx₂ : x₂ = eqToHom k₂) (hy₁ : y₁ = eqToHom w₁) (hy₂ : y₂ = eqToHom w₂)
    (p₁ : W₁ = (a₁ ≫ S₁) ≫ b₁) (q₁ : (a₁ ≫ T₁) ≫ b₁ = W₂)
    (p₂ : V₁ = (a₂ ≫ S₂) ≫ b₂) (q₂ : (a₂ ≫ T₂) ≫ b₂ = V₂)
    (pD₁ : S₁ = (d₁ ≫ s₁) ≫ d₁') (qD₁ : (d₁ ≫ t₁) ≫ d₁' = T₁)
    (pD₂ : S₂ = (d₂ ≫ s₂) ≫ d₂') (qD₂ : (d₂ ≫ t₂) ≫ d₂' = T₂)
    (hBin : Bin = e₁ ≫ β₀ ≫ e₂) (hβ : β₀ = v₁ ≫ β ≫ v₂)
    (hBout : Bout = x₁ ≫ β₀' ≫ x₂) (hβ' : β₀' = y₁ ≫ β' ≫ y₂)
    (Q : W₂ = Bin ≫ V₁ ≫ Bout)
    (hcore : ∀ q₀ : t₁ = β ≫ s₂ ≫ β', IsCast (M₁ ≫ eqToHom q₀ ≫ β ◁ (M₂ ▷ β'))) :
    IsCast ((eqToHom p₁ ≫ ((a₁ ◁ (eqToHom pD₁ ≫ ((d₁ ◁ M₁) ▷ d₁') ≫ eqToHom qD₁)) ▷ b₁) ≫ eqToHom q₁) ≫ eqToHom Q ≫
      Bin ◁ ((eqToHom p₂ ≫ ((a₂ ◁ (eqToHom pD₂ ≫ ((d₂ ◁ M₂) ▷ d₂') ≫ eqToHom qD₂)) ▷ b₂) ≫ eqToHom q₂) ▷ Bout)) := by
  subst hA hB hA' hB' c₁ c₁' c₂ c₂' h₁ h₂ k₁ k₂
  simp only [eqToHom_refl] at ha₁ hb₁ ha₂ hb₂ hd₁ hd₁' hd₂ hd₂' he₁ he₂ hv₁ hv₂ hx₁ hx₂ hy₁ hy₂
  subst ha₁ hb₁ ha₂ hb₂ hd₁ hd₁' hd₂ hd₂' he₁ he₂ hv₁ hv₂ hx₁ hx₂ hy₁ hy₂
  subst p₁ q₁ p₂ q₂ pD₁ qD₁ pD₂ qD₂ hBin hβ hBout hβ'
  simp only [Category.id_comp, Category.comp_id] at Q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc, Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id,
    Bicategory.comp_whiskerLeft, Bicategory.whiskerRight_comp, Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans,
    eqToHom_trans_assoc, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight]
  exact IsCast.comp (IsCast.eqToHom _) (isCast_three_tail_lv (hcore Q) (IsCast.eqToHom _))

/-- **D7d (the cancellation core).** The standard swap `Σ_{f,ĝ}` of `(a, b)` followed (through the QS.2 identity of the windows) by the
standard swap `Σ_{g,f̂}` of `(b, a)` read between the block braids is a cast: (Σ-b) `blockInterchange_inv_braid_cancel` at the flat objects
and depth `R` (`standardSwap_flat_castConj`, the lifting of the depth-0 identity into `(−) ⊗ U_R`, the unit `U_I ⊗ −` a cast). -/
theorem standardSwap_comp_blockBraid_isCast (I : Interp r B) (a b : Ev n) (ρ : List (Strand m)) :
    IsCast (standardSwap I a b ρ ≫ eqToHom (windowSecond_eq_blockBraid I a b ρ) ≫
      blockBraidIn I a b ρ ◁ (standardSwap I b a ρ ▷ blockBraidOut I b a ρ)) := by
  obtain ⟨p₁, q₁, e₁⟩ := standardSwap_flat_castConj I a b ρ
  obtain ⟨p₂, q₂, e₂⟩ := standardSwap_flat_castConj I b a ρ
  have hD₁ : CastConj (blockInterchange (I.cell a) (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj ρ))).hom
      (whiskerRightIso (whiskerLeftIso (eqToHom (tensorObj_assoc _ _ _).symm)
        ((tensorFun B).map₂Iso (Iso.prod (blockInterchange (I.cell a) (I.cell b)) (Iso.refl (𝟙 (tensorStrands I.obj ρ))))))
        (eqToHom (tensorObj_assoc _ _ _))).hom :=
    ⟨_, _, blockInterchange_tensorHom_id_eqToHom_conj (I.cell a) (I.cell b) (tensorStrands I.obj ρ)⟩
  have hD₂ : CastConj (blockInterchange (I.cell b) (I.cell a ⊗ₘ 𝟙 (tensorStrands I.obj ρ))).hom
      (whiskerRightIso (whiskerLeftIso (eqToHom (tensorObj_assoc _ _ _).symm)
        ((tensorFun B).map₂Iso (Iso.prod (blockInterchange (I.cell b) (I.cell a)) (Iso.refl (𝟙 (tensorStrands I.obj ρ))))))
        (eqToHom (tensorObj_assoc _ _ _))).hom :=
    ⟨_, _, blockInterchange_tensorHom_id_eqToHom_conj (I.cell b) (I.cell a) (tensorStrands I.obj ρ)⟩
  obtain ⟨pD₁, qD₁, eD₁⟩ := CastConj.symm (CastConj.inv hD₁)
  obtain ⟨pD₂, qD₂, eD₂⟩ := CastConj.symm (CastConj.inv hD₂)
  rw [e₁, e₂, eD₁, eD₂]
  simp only [whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  have hBin : blockBraidIn I a b ρ =
      eqToHom (tensorStrands_block I.obj (r.inputs a) (r.inputs b) ρ) ≫
        (𝟙 (tensorStrands I.obj []) ⊗ₘ
          (braid (tensorStrands I.obj (r.inputs a)) (tensorStrands I.obj (r.inputs b)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
        eqToHom (tensorStrands_block I.obj (r.inputs b) (r.inputs a) ρ).symm := rfl
  have hBout : blockBraidOut I b a ρ =
      eqToHom (tensorStrands_block I.obj (r.outputs b) (r.outputs a) ρ) ≫
        (𝟙 (tensorStrands I.obj []) ⊗ₘ
          (braid (tensorStrands I.obj (r.outputs b)) (tensorStrands I.obj (r.outputs a)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
        eqToHom (tensorStrands_block I.obj (r.outputs a) (r.outputs b) ρ).symm := rfl
  have hβ : (𝟙 (tensorStrands I.obj []) ⊗ₘ
        (braid (tensorStrands I.obj (r.inputs a)) (tensorStrands I.obj (r.inputs b)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) =
      eqToHom (unit_tensorObj _) ≫
        (braid (tensorStrands I.obj (r.inputs a)) (tensorStrands I.obj (r.inputs b)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ)) ≫
        eqToHom (unit_tensorObj _).symm :=
    id_tensorHom _
  have hβ' : (𝟙 (tensorStrands I.obj []) ⊗ₘ
        (braid (tensorStrands I.obj (r.outputs b)) (tensorStrands I.obj (r.outputs a)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) =
      eqToHom (unit_tensorObj _) ≫
        (braid (tensorStrands I.obj (r.outputs b)) (tensorStrands I.obj (r.outputs a)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ)) ≫
        eqToHom (unit_tensorObj _).symm :=
    id_tensorHom _
  exact assemble_lv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl p₁ q₁ p₂ q₂ pD₁ qD₁ pD₂ qD₂ hBin hβ hBout hβ'
    (windowSecond_eq_blockBraid I a b ρ) (fun q₀ => cancel_depthR_lv (I.cell a) (I.cell b) (tensorStrands I.obj ρ) q₀)


/-- **The cancellation core, whiskered** (the shape the head meets): for a prefix `P`, a suffix `S`, the swapped order's events `(q', p')` equal
to `(q, p)`, and ANY cast `κ` between the two windows' 1-cells, the composite `P ◁ (Σ_{p,q} ▷ S) ≫ κ ≫ (P ≫ βin ≫ cast) ◁ (Σ_{q',p'} ▷ ((cast ≫ βout) ≫ S))`
is a cast: `standardSwap_cast` removes the event casts, the structural `CastConj` lemmas regroup the whiskers to `P ◁ (core ▷ S)`, the core is a
cast (D7d), the casts between equal 1-cells are unique (`IsCast.ext`). -/
theorem swapCancel_whisker_isCast (I : Interp r B) {p q p' q' : Ev n} (hq : q = q') (hp : p = p') (ρ : List (Strand m)) {Q T : B}
    (P : Q ⟶ tensorStrands I.obj (windowIn (r := r) p q ρ)) (S : tensorStrands I.obj (windowOut (r := r) p q ρ) ⟶ T)
    {κ : P ≫ windowSecond I p q ρ ≫ S ⟶
      (P ≫ blockBraidIn I p q ρ ≫ eqToHom (congrArg (tensorStrands I.obj)
          (by rw [hq, hp] : windowIn (r := r) q p ρ = windowIn (r := r) q' p' ρ))) ≫
        windowFirst I q' p' ρ ≫
        ((eqToHom (congrArg (tensorStrands I.obj) (by rw [hq, hp] : windowOut (r := r) q' p' ρ = windowOut (r := r) q p ρ)) ≫
          blockBraidOut I q p ρ) ≫ S)}
    (hκ : IsCast κ) :
    IsCast (P ◁ (standardSwap I p q ρ ▷ S) ≫ κ ≫
      (P ≫ blockBraidIn I p q ρ ≫ eqToHom (congrArg (tensorStrands I.obj)
          (by rw [hq, hp] : windowIn (r := r) q p ρ = windowIn (r := r) q' p' ρ))) ◁
        (standardSwap I q' p' ρ ▷
          ((eqToHom (congrArg (tensorStrands I.obj) (by rw [hq, hp] : windowOut (r := r) q' p' ρ = windowOut (r := r) q p ρ)) ≫
            blockBraidOut I q p ρ) ≫ S))) := by
  -- the event casts: `(u ◁ Σ_{q',p'}) ▷ v` is `Σ_{q,p}` up to casts
  have c0 := standardSwap_cast I hq hp ρ
  -- Z := P ◁ ((βin ◁ (Σ_{q,p} ▷ βout)) ▷ S) is the head's second factor up to casts (structural CastConj chain, inside out)
  have c1 : CastConj (standardSwap I q p ρ)
      (eqToHom (congrArg (tensorStrands I.obj) (by rw [hq, hp] : windowIn (r := r) q p ρ = windowIn (r := r) q' p' ρ)) ◁
        (standardSwap I q' p' ρ ▷
          eqToHom (congrArg (tensorStrands I.obj) (by rw [hq, hp] : windowOut (r := r) q' p' ρ = windowOut (r := r) q p ρ)))) :=
    CastConj.trans (CastConj.symm (castConj_whisker_assoc _ _ _)) c0
  have c2 := CastConj.trans (CastConj.symm (castConj_whisker_assoc _ _ (blockBraidOut I q p ρ)))
    (CastConj.whiskerRight c1 (blockBraidOut I q p ρ))
  have c3 := CastConj.trans (CastConj.whiskerLeft _ (castConj_whiskerRight_comp (standardSwap I q' p' ρ) _ (blockBraidOut I q p ρ))) c2
  have c4a := CastConj.trans (CastConj.symm (castConj_whisker_assoc _ _ S)) (CastConj.whiskerRight c3 S)
  have c4 := CastConj.trans (CastConj.whiskerLeft _ (castConj_whiskerRight_comp (standardSwap I q' p' ρ) _ S)) c4a
  have c5 := CastConj.trans (castConj_comp_whiskerLeft (blockBraidIn I p q ρ) _ _) (CastConj.whiskerLeft (blockBraidIn I p q ρ) c4)
  have c6 := CastConj.trans (castConj_comp_whiskerLeft P _ _) (CastConj.whiskerLeft P c5)
  have hZ := CastConj.trans c6
    (CastConj.symm (CastConj.whiskerLeft P (castConj_whisker_assoc (blockBraidIn I p q ρ) (standardSwap I q p ρ ▷ blockBraidOut I q p ρ) S)))
  obtain ⟨d, d', eY⟩ := hZ
  have hW₀ : P ◁ ((standardSwap I p q ρ ≫ eqToHom (windowSecond_eq_blockBraid I p q ρ) ≫
        blockBraidIn I p q ρ ◁ (standardSwap I q p ρ ▷ blockBraidOut I q p ρ)) ▷ S) =
      P ◁ (standardSwap I p q ρ ▷ S) ≫ P ◁ (eqToHom (windowSecond_eq_blockBraid I p q ρ) ▷ S) ≫
        P ◁ ((blockBraidIn I p q ρ ◁ (standardSwap I q p ρ ▷ blockBraidOut I q p ρ)) ▷ S) := by
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  have hκ' : κ ≫ eqToHom d = P ◁ (eqToHom (windowSecond_eq_blockBraid I p q ρ) ▷ S) :=
    IsCast.ext (IsCast.comp hκ (IsCast.eqToHom _)) (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.eqToHom _) _))
  rw [eY, ← Category.assoc κ (eqToHom d), hκ']
  have hcore := IsCast.whiskerLeft P (IsCast.whiskerRight (standardSwap_comp_blockBraid_isCast I p q ρ) S)
  rw [hW₀] at hcore
  simpa only [Category.assoc] using IsCast.comp hcore (IsCast.eqToHom d')

end Cattrace.MonoidalBicategory.NecklaceSigma
