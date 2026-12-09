import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence
import Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence.SwapCellsKit

/-! # Galleries: concatenation, splitting and transport of `GalleryEval`s; the swapped spelling and its window (node A part module
`NecklaceSigmaCoherence/Galleries.lean`, s2core 2026-11-17; P0–P2 of sigma_A/PLAN_assembly.md). The Matsumoto-step transport and the
head's assembly (P3–P4) are `NecklaceSigmaCoherence/GalleriesStep.lean`, which imports this module and the swap cells. -/

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
  Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## P0: the gallery of a `GalleryEval` takes the first order to the last -/

theorem GalleryEval.applyGallery_eq {I : Interp r B} : ∀ {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {g : Gallery n} {sp' : Spelling I ℓ'},
    GalleryEval sp g sp' → applyGallery ℓ g = ℓ'
  | _, _, _, _, _, .nil _ _ h => by simp [applyGallery, wordProd_nil, h]
  | _, _, _, _, _, .cons i _ _ G => by rw [applyGallery_cons]; exact G.applyGallery_eq

/-- Two galleries between the same orders have the same product. -/
theorem GalleryEval.wordProd_eq {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {g g' : Gallery n} {sp' : Spelling I ℓ'}
    (G : GalleryEval sp g sp') (G' : GalleryEval sp g' sp') : wordProd g = wordProd g' := by
  have h := G.applyGallery_eq.trans G'.applyGallery_eq.symm
  simpa [applyGallery] using h

/-! ## P2: concatenation, splitting, transport -/

/-- A gallery re-based on another spelling of its start word (`SwapWindow.transportOfEq` on the first window; the re-spelling on the
empty gallery). -/
def GalleryEval.transportStart {I : Interp r B} {ℓ ℓ' : Order n} {sp sq : Spelling I ℓ} (h : sq.eval = sp.eval) :
    ∀ {g : Gallery n} {sp' : Spelling I ℓ'}, GalleryEval sp g sp' → GalleryEval sq g sp'
  | _, _, .nil _ sp' h' => .nil sq sp' h'
  | _, _, .cons i hi W G => .cons i hi (W.transportOfEq sq _ h rfl) G

theorem GalleryEval.transportStart_eval {I : Interp r B} {ℓ ℓ' : Order n} {sp sq : Spelling I ℓ} (h : sq.eval = sp.eval) :
    ∀ {g : Gallery n} {sp' : Spelling I ℓ'} (G : GalleryEval sp g sp'), (GalleryEval.transportStart h G).eval = eqToHom h ≫ G.eval
  | _, _, .nil _ sp' h' => by simp only [GalleryEval.transportStart, GalleryEval.eval, eqToHom_trans]
  | _, _, .cons i hi W G => by
    simp only [GalleryEval.transportStart, GalleryEval.eval, swapCellSp_transportOfEq, eqToHom_refl, Category.comp_id, Category.assoc]

/-- A gallery re-based on a spelling of a propositionally equal start order. -/
def GalleryEval.transportStartOrd {I : Interp r B} {ℓ₀ ℓ ℓ' : Order n} (h : ℓ₀ = ℓ) (sq : Spelling I ℓ₀) {sp : Spelling I ℓ} {g : Gallery n}
    {sp' : Spelling I ℓ'} (G : GalleryEval sp g sp') : GalleryEval sq g sp' := by
  subst h
  exact GalleryEval.transportStart (Spelling.eval_eq sq sp) G

theorem GalleryEval.transportStartOrd_eval {I : Interp r B} {ℓ₀ ℓ ℓ' : Order n} (h : ℓ₀ = ℓ) (sq : Spelling I ℓ₀) {sp : Spelling I ℓ}
    {g : Gallery n} {sp' : Spelling I ℓ'} (G : GalleryEval sp g sp') :
    (GalleryEval.transportStartOrd h sq G).eval = eqToHom (Spelling.eval_eq_of_order_eq h sq sp) ≫ G.eval := by
  subst h
  exact GalleryEval.transportStart_eval _ G

/-- Concatenation of two galleries with their windows. -/
def GalleryEval.append {I : Interp r B} : ∀ {ℓ ℓ' ℓ'' : Order n} {sp : Spelling I ℓ} {u : Gallery n} {sp' : Spelling I ℓ'} {v : Gallery n}
    {sp'' : Spelling I ℓ''}, GalleryEval sp u sp' → GalleryEval sp' v sp'' → GalleryEval sp (u ++ v) sp''
  | _, _, _, _, _, _, _, _, .nil _ _ h, G' => GalleryEval.transportStartOrd h _ G'
  | _, _, _, _, _, _, _, _, .cons i hi W G, G' => .cons i hi W (G.append G')

theorem GalleryEval.append_eval {I : Interp r B} : ∀ {ℓ ℓ' ℓ'' : Order n} {sp : Spelling I ℓ} {u : Gallery n} {sp' : Spelling I ℓ'}
    {v : Gallery n} {sp'' : Spelling I ℓ''} (G : GalleryEval sp u sp') (G' : GalleryEval sp' v sp''),
    (G.append G').eval = G.eval ≫ G'.eval
  | _, _, _, _, _, _, _, _, .nil _ _ h, G' => by
    simp only [GalleryEval.append, GalleryEval.eval, GalleryEval.transportStartOrd_eval]
  | _, _, _, _, _, _, _, _, .cons i hi W G, G' => by
    simp only [GalleryEval.append, GalleryEval.eval, GalleryEval.append_eval G G', Category.assoc]

/-- A gallery along `u ++ v` splits at the spelling after `u`. -/
def GalleryEval.splitAt {I : Interp r B} : ∀ (u : Gallery n) {ℓ ℓ'' : Order n} {sp : Spelling I ℓ} {v : Gallery n} {sp'' : Spelling I ℓ''},
    GalleryEval sp (u ++ v) sp'' → Σ' (ℓ' : Order n) (sp' : Spelling I ℓ'), GalleryEval sp u sp' × GalleryEval sp' v sp''
  | [], _, _, sp, _, _, G => ⟨_, sp, .nil sp sp rfl, G⟩
  | i :: u, _, _, _, _, _, .cons _ hi W G =>
    let s := GalleryEval.splitAt u G
    ⟨s.1, s.2.1, .cons i hi W s.2.2.1, s.2.2.2⟩

theorem GalleryEval.splitAt_eval {I : Interp r B} : ∀ (u : Gallery n) {ℓ ℓ'' : Order n} {sp : Spelling I ℓ} {v : Gallery n}
    {sp'' : Spelling I ℓ''} (G : GalleryEval sp (u ++ v) sp''),
    G.eval = (GalleryEval.splitAt u G).2.2.1.eval ≫ (GalleryEval.splitAt u G).2.2.2.eval
  | [], _, _, _, _, _, G => by simp [GalleryEval.splitAt, GalleryEval.eval]
  | i :: u, _, _, _, _, _, .cons _ hi W G => by
    show swapCellSp W ≫ G.eval = (swapCellSp W ≫ (GalleryEval.splitAt u G).2.2.1.eval) ≫ (GalleryEval.splitAt u G).2.2.2.eval
    rw [GalleryEval.splitAt_eval u G, Category.assoc]

/-- **Two galleries along ONE word, between spellings of the same words, have the same 2-cell** up to the S0 casts: B4 on the
transported window at each step. -/
theorem GalleryEval.eval_eq_of_same_word {I : Interp r B} : ∀ {ℓ ℓ' : Order n} {g : Gallery n} {sp₁ sp₂ : Spelling I ℓ}
    {sp' : Spelling I ℓ'} (G₁ : GalleryEval sp₁ g sp') (G₂ : GalleryEval sp₂ g sp'),
    G₁.eval = eqToHom (Spelling.eval_eq sp₁ sp₂) ≫ G₂.eval
  | _, _, _, _, _, _, .nil _ _ h₁, .nil _ _ h₂ => by simp only [GalleryEval.eval, eqToHom_trans]
  | _, _, _, _, _, _, .cons i hi W₁ G₁, .cons _ _ W₂ G₂ => by
    have ih := GalleryEval.eval_eq_of_same_word G₁ G₂
    have hW : swapCellSp W₁ = swapCellSp (W₂.transportOfEq _ _ (Spelling.eval_eq _ _) (Spelling.eval_eq _ _)) :=
      sigma_swap_layout_independent W₁ _
    show swapCellSp W₁ ≫ G₁.eval = eqToHom _ ≫ swapCellSp W₂ ≫ G₂.eval
    rw [ih, hW, swapCellSp_transportOfEq, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-! ## P1: the swapped spelling and its window -/

/-- The two events at an adjacent pair of positions do not feed each other (both facts of a `SwapWindow`). -/
def Disj (r : Routing n m) (e₁ e₂ : Ev n) : Prop :=
  (∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) ∧ (∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)

theorem Disj.symm {e₁ e₂ : Ev n} (h : Disj r e₁ e₂) : Disj r e₂ e₁ := ⟨h.2, h.1⟩

theorem SwapWindow.disj {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W : SwapWindow sp i sp') : Disj r (ℓ i.castSucc) (ℓ i.succ) := ⟨W.disj₁, W.disj₂⟩

/-- The two events at `i`, `i+1` of an order, as the block of its event list. -/
theorem drop_take_pair_orderList (ℓ : Order n) (i : Pos n) :
    ((orderList ℓ).drop i.val).take 2 = [ℓ i.castSucc, ℓ i.succ] := by
  have h := orderList_eq_take_pair_drop ℓ i
  have hlen : ((orderList ℓ).take i.val).length = i.val := by
    rw [List.length_take, orderList_length]; omega
  conv_lhs => rw [h]
  rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  rfl

/-- **The swapped spelling exists, with a window to it** (P1): from any spelling of `ℓ` and an adjacent pair that does not feed itself,
a spelling of `swapPos ℓ i` and a `SwapWindow` between them — the spelling split at the pair (`Spelling.exists_split`), the pair's block
brought to the standard window (`IsSpelledBy.two_eq_window`), the window with `e₂` first spelled (`windowSecond_isSpelledBy`), the pieces
re-concatenated (`IsSpelledBy.comp`, `orderList_swapPos`). -/
theorem exists_swap {I : Interp r B} {ℓ : Order n} (sp : Spelling I ℓ) (i : Pos n) (d : Disj r (ℓ i.castSucc) (ℓ i.succ)) :
    ∃ sp' : Spelling I (swapPos ℓ i), Nonempty (SwapWindow sp i sp') := by
  obtain ⟨α, ω, P, C, S, hP, hC, hS, hsp⟩ := Spelling.exists_split sp i.val 2
  rw [drop_take_pair_orderList] at hC
  obtain ⟨ρ, u, v, hu, hv, hin, hout, hCeq⟩ := IsSpelledBy.two_eq_window hC d.1
  have hα : α.Nodup := hu.perm.nodup_iff.mp hin
  have hω : ω.Nodup := hv.perm.symm.nodup_iff.mp hout
  have hC' : IsSpelledBy I [ℓ i.succ, ℓ i.castSucc] (u ≫ windowSecond I (ℓ i.castSucc) (ℓ i.succ) ρ ≫ v) :=
    IsSpelledBy.word_comp hu hα ((windowSecond_isSpelledBy I _ _ ρ hin hout d.2).comp_word hv hω)
  have hall : IsSpelledBy I (orderList (swapPos ℓ i)) (P ≫ (u ≫ windowSecond I (ℓ i.castSucc) (ℓ i.succ) ρ ≫ v) ≫ S) := by
    rw [orderList_swapPos, List.append_assoc]
    exact hP.comp (hC'.comp hS)
  obtain ⟨c, hc, hn, hceval⟩ := hall
  refine ⟨⟨c, hc, hn⟩, ⟨⟨ρ, P ≫ u, v ≫ S, hP.comp_word hu hin, IsSpelledBy.word_comp hv hout hS, d.1, d.2, ?_, ?_⟩⟩⟩
  · rw [hsp, hCeq]; simp only [Bicategory.Strict.assoc]
  · show c.eval = _
    rw [← hceval]; simp only [Bicategory.Strict.assoc]

/-- **A window between any two spellings of `ℓ` and `swapPos ℓ i`** (P1 with `SwapWindow.transportOfEq`). -/
theorem nonempty_swapWindow {I : Interp r B} {ℓ : Order n} (sp : Spelling I ℓ) (i : Pos n) (sp' : Spelling I (swapPos ℓ i))
    (d : Disj r (ℓ i.castSucc) (ℓ i.succ)) : Nonempty (SwapWindow sp i sp') := by
  obtain ⟨sq, ⟨W⟩⟩ := exists_swap sp i d
  exact ⟨W.transportOfEq sp sp' rfl (Spelling.eval_eq _ _)⟩

end Cattrace.MonoidalBicategory.NecklaceSigma
