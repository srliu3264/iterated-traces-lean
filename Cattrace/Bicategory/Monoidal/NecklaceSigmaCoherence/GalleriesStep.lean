import Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence.Galleries
import Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence.SwapCells
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.StepsD7a

/-! # Galleries, the Matsumoto step and the head's assembly (node A part module `NecklaceSigmaCoherence/GalleriesStep.lean`, s2core
2026-11-17; P3–P4 of sigma_A/PLAN_assembly.md): one Matsumoto step of a gallery's word keeps its 2-cell (deletion: B4-cancel; commutation:
the square S2; braid relation: the hexagon S3), hence Tits/Matsumoto paths do (`GalleryEval.exists_of_reflTransGen`); the head's A1 `sigma_gallery_coherence_reduced` and A2
`sigma_gallery_coherence` are proved in the head from these lemmas (one notion one home: no restatement of the head's theorems here). -/

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
  Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## P3: a Matsumoto step of the word, with the 2-cell kept -/

theorem swapPos_swapPos (ℓ : Order n) (i : Pos n) : swapPos (swapPos ℓ i) i = ℓ := by
  simp [swapPos, adjSwap, mul_assoc, Equiv.swap_mul_self]

/-- A gallery along `u ++ v` is a gallery along `v` from the order after `u`. -/
theorem IsGallery.of_append {ℓ : Order n} : ∀ {u v : Gallery n}, IsGallery r ℓ (u ++ v) → IsGallery r (applyGallery ℓ u) v := by
  intro u
  induction u generalizing ℓ with
  | nil => intro v h; simpa [applyGallery] using h
  | cons i u ih =>
    intro v h
    cases h with
    | cons _ hi hg => rw [applyGallery_cons]; exact ih hg

/-- **Deletion** `u ++ i :: i :: v → u ++ v`: the two windows cancel (`swapCellSp_comp_swapCellSp`), the tail is re-based on the spelling
before them (`swapPos_swapPos`). -/
theorem GalleryEval.exists_of_delete {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {u v : Gallery n} {i : Pos n}
    {sp' : Spelling I ℓ'} (G : GalleryEval sp (u ++ i :: i :: v) sp') : ∃ G'' : GalleryEval sp (u ++ v) sp', G.eval = G''.eval := by
  have hev := GalleryEval.splitAt_eval u G
  generalize GalleryEval.splitAt u G = s at hev
  obtain ⟨ℓᵤ, spᵤ, Gu, Grest⟩ := s
  cases Grest with
  | cons _ hi W Grest₁ =>
    cases Grest₁ with
    | cons _ hi' W' Gv =>
      have hord : ℓᵤ = swapPos (swapPos ℓᵤ i) i := (swapPos_swapPos ℓᵤ i).symm
      refine ⟨Gu.append (GalleryEval.transportStartOrd hord spᵤ Gv), ?_⟩
      rw [hev, GalleryEval.append_eval, GalleryEval.transportStartOrd_eval]
      show Gu.eval ≫ swapCellSp W ≫ swapCellSp W' ≫ Gv.eval = _
      rw [← Category.assoc (swapCellSp W), swapCellSp_comp_swapCellSp W W' (Spelling.eval_eq_of_order_eq hord spᵤ _)]


theorem applyGallery_pair (ℓ : Order n) (a b : Pos n) : applyGallery ℓ [a, b] = swapPos (swapPos ℓ a) b := by
  simp [applyGallery, wordProd, swapPos, mul_assoc]

theorem applyGallery_triple (ℓ : Order n) (a b c : Pos n) : applyGallery ℓ [a, b, c] = swapPos (swapPos (swapPos ℓ a) b) c := by
  simp [applyGallery, wordProd, swapPos, mul_assoc]

/-- A far letter leaves the two positions of another pair where they are (both orientations). -/
theorem far_apply (ℓ : Order n) {i j : Pos n} (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    swapPos ℓ i j.castSucc = ℓ j.castSucc ∧ swapPos ℓ i j.succ = ℓ j.succ := by
  rcases hij with h | h
  · exact ⟨swapPos_castSucc_far ℓ h, swapPos_succ_far ℓ h⟩
  · exact ⟨swapPos_castSucc_far' ℓ h, swapPos_succ_far' ℓ h⟩

/-- **Commutation** `u ++ i :: j :: v → u ++ j :: i :: v` (`|i − j| ≥ 2`): two new windows (P1, the pairs read off the old windows through
`far_apply`), the square S2, the tail re-based (`transportStartOrd`). -/
theorem GalleryEval.exists_of_comm {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {u v : Gallery n} {i j : Pos n}
    (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) {sp' : Spelling I ℓ'} (G : GalleryEval sp (u ++ i :: j :: v) sp')
    (hg'' : IsGallery r ℓ (u ++ j :: i :: v)) : ∃ G'' : GalleryEval sp (u ++ j :: i :: v) sp', G.eval = G''.eval := by
  have hev := GalleryEval.splitAt_eval u G
  generalize GalleryEval.splitAt u G = s at hev
  obtain ⟨ℓᵤ, spᵤ, Gu, Grest⟩ := s
  have hadm : IsGallery r ℓᵤ (j :: i :: v) := Gu.applyGallery_eq ▸ IsGallery.of_append hg''
  cases Grest with
  | cons _ hi Wi Grest₁ =>
    cases Grest₁ with
    | cons _ hj Wij Gv =>
      cases hadm with
      | cons _ hj' hadm₁ =>
        cases hadm₁ with
        | cons _ hi' _ =>
          have dJ : Disj r (ℓᵤ j.castSucc) (ℓᵤ j.succ) := by
            have d := Wij.disj
            rwa [(far_apply ℓᵤ hij).1, (far_apply ℓᵤ hij).2] at d
          have dI : Disj r ((swapPos ℓᵤ j) i.castSucc) ((swapPos ℓᵤ j) i.succ) := by
            rw [(far_apply ℓᵤ hij.symm).1, (far_apply ℓᵤ hij.symm).2]
            exact Wi.disj
          obtain ⟨sq₁, ⟨Vj⟩⟩ := exists_swap spᵤ j dJ
          obtain ⟨sq₂, ⟨Vji⟩⟩ := exists_swap sq₁ i dI
          have hord : swapPos (swapPos ℓᵤ j) i = swapPos (swapPos ℓᵤ i) j := by
            have h := (MatsumotoStep.comm [] [] i j hij).wordProd_eq
            simp only [List.nil_append] at h
            rw [← applyGallery_pair, ← applyGallery_pair]
            exact congrArg (fun w => ℓᵤ * w) h.symm
          refine ⟨Gu.append (.cons j hj' Vj (.cons i hi' Vji (GalleryEval.transportStartOrd hord sq₂ Gv))), ?_⟩
          have hsq := swapCell_square hij Wi Wij Vj Vji (Spelling.eval_eq_of_order_eq hord sq₂ _).symm
          rw [hev, GalleryEval.append_eval]
          show Gu.eval ≫ swapCellSp Wi ≫ swapCellSp Wij ≫ Gv.eval =
            Gu.eval ≫ swapCellSp Vj ≫ swapCellSp Vji ≫ (GalleryEval.transportStartOrd hord sq₂ Gv).eval
          rw [GalleryEval.transportStartOrd_eval, ← Category.assoc (swapCellSp Vj), ← hsq]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


/-! ### The braid relation: positions (`swapPos_castSucc`, `swapPos_succ` are cb's, StepsD7a) -/

theorem Pos.succ_eq_castSucc {i j : Pos n} (hij : i.val + 1 = j.val) : i.succ = j.castSucc := Fin.ext (by simp [hij])

/-- With `j = i + 1`: the letter at `j` fixes position `i`; the letter at `i` fixes position `j + 1`. -/
theorem adj_far (ℓ : Order n) {i j : Pos n} (hij : i.val + 1 = j.val) :
    swapPos ℓ j i.castSucc = ℓ i.castSucc ∧ swapPos ℓ i j.succ = ℓ j.succ :=
  ⟨swapPos_apply_far ℓ j _ (by simp; omega) (by simp; omega), swapPos_apply_far ℓ i _ (by simp; omega) (by simp; omega)⟩

/-- The pairs of the three windows of `[i, j, i]` (`j = i + 1`) on `ℓ`, read on `ℓ`: `(ℓ i, ℓ j)`, then `(ℓ i, ℓ (j+1))`, then `(ℓ j, ℓ (j+1))`. -/
theorem braid_pairs (ℓ : Order n) {i j : Pos n} (hij : i.val + 1 = j.val) :
    (swapPos ℓ i) j.castSucc = ℓ i.castSucc ∧ (swapPos ℓ i) j.succ = ℓ j.succ ∧
    (swapPos (swapPos ℓ i) j) i.castSucc = ℓ j.castSucc ∧ (swapPos (swapPos ℓ i) j) i.succ = ℓ j.succ := by
  have e := Pos.succ_eq_castSucc hij
  refine ⟨?_, (adj_far ℓ hij).2, ?_, ?_⟩
  · rw [← e, swapPos_succ]
  · rw [(adj_far _ hij).1, swapPos_castSucc, e]
  · rw [e, swapPos_castSucc, (adj_far ℓ hij).2]

/-- **Braid relation, forward** `u ++ i :: j :: i :: v → u ++ j :: i :: j :: v` (`j = i + 1`): three new windows (P1, pairs read off the old
ones by `braid_pairs`), the hexagon S3, the tail re-based. -/
theorem GalleryEval.exists_of_braid₁ {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {u v : Gallery n} {i j : Pos n}
    (hij : i.val + 1 = j.val) {sp' : Spelling I ℓ'} (G : GalleryEval sp (u ++ i :: j :: i :: v) sp')
    (hg'' : IsGallery r ℓ (u ++ j :: i :: j :: v)) : ∃ G'' : GalleryEval sp (u ++ j :: i :: j :: v) sp', G.eval = G''.eval := by
  have hev := GalleryEval.splitAt_eval u G
  generalize GalleryEval.splitAt u G = s at hev
  obtain ⟨ℓᵤ, spᵤ, Gu, Grest⟩ := s
  have hadm : IsGallery r ℓᵤ (j :: i :: j :: v) := Gu.applyGallery_eq ▸ IsGallery.of_append hg''
  cases Grest with
  | cons _ h₁ W₁ Grest₁ =>
    cases Grest₁ with
    | cons _ h₂ W₂ Grest₂ =>
      cases Grest₂ with
      | cons _ h₃ W₃ Gv =>
        cases hadm with
        | cons _ k₁ hadm₁ =>
          cases hadm₁ with
          | cons _ k₂ hadm₂ =>
            cases hadm₂ with
            | cons _ k₃ _ =>
              obtain ⟨e₁, e₂, e₃, e₄⟩ := braid_pairs ℓᵤ hij
              have e := Pos.succ_eq_castSucc hij
              -- new pairs: V₁ at j on ℓᵤ = W₃'s pair; V₂ at i on swapPos ℓᵤ j = W₂'s pair; V₃ at j on swapPos (swapPos ℓᵤ j) i = W₁'s pair
              have d₁ : Disj r (ℓᵤ j.castSucc) (ℓᵤ j.succ) := by have d := W₃.disj; rwa [e₃, e₄] at d
              have d₂ : Disj r ((swapPos ℓᵤ j) i.castSucc) ((swapPos ℓᵤ j) i.succ) := by
                rw [(adj_far ℓᵤ hij).1, e, swapPos_castSucc]
                have d := W₂.disj; rwa [e₁, e₂] at d
              have d₃ : Disj r ((swapPos (swapPos ℓᵤ j) i) j.castSucc) ((swapPos (swapPos ℓᵤ j) i) j.succ) := by
                rw [← e, swapPos_succ, (adj_far ℓᵤ hij).1, (adj_far _ hij).2, swapPos_succ, ← e]
                exact W₁.disj
              obtain ⟨sq₁, ⟨V₁⟩⟩ := exists_swap spᵤ j d₁
              obtain ⟨sq₂, ⟨V₂⟩⟩ := exists_swap sq₁ i d₂
              obtain ⟨sq₃, ⟨V₃⟩⟩ := exists_swap sq₂ j d₃
              have hord : swapPos (swapPos (swapPos ℓᵤ j) i) j = swapPos (swapPos (swapPos ℓᵤ i) j) i := by
                have h := (MatsumotoStep.braid [] [] i j (Or.inl hij)).wordProd_eq
                simp only [List.nil_append] at h
                rw [← applyGallery_triple, ← applyGallery_triple]
                exact congrArg (fun w => ℓᵤ * w) h.symm
              refine ⟨Gu.append (.cons j k₁ V₁ (.cons i k₂ V₂ (.cons j k₃ V₃ (GalleryEval.transportStartOrd hord sq₃ Gv)))), ?_⟩
              have hhex := swapCell_hexagon hij W₁ W₂ W₃ V₁ V₂ V₃ (Spelling.eval_eq_of_order_eq hord sq₃ _).symm
              rw [hev, GalleryEval.append_eval]
              show Gu.eval ≫ swapCellSp W₁ ≫ swapCellSp W₂ ≫ swapCellSp W₃ ≫ Gv.eval =
                Gu.eval ≫ swapCellSp V₁ ≫ swapCellSp V₂ ≫ swapCellSp V₃ ≫ (GalleryEval.transportStartOrd hord sq₃ Gv).eval
              rw [GalleryEval.transportStartOrd_eval, ← Category.assoc (swapCellSp V₂), ← Category.assoc (swapCellSp V₁), ← hhex]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


/-- **Braid relation, backward** `u ++ i :: j :: i :: v → u ++ j :: i :: j :: v` (`i = j + 1`): the hexagon read with the roles of `i`, `j`
exchanged (the old windows are its `V`-side). -/
theorem GalleryEval.exists_of_braid₂ {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {u v : Gallery n} {i j : Pos n}
    (hij : j.val + 1 = i.val) {sp' : Spelling I ℓ'} (G : GalleryEval sp (u ++ i :: j :: i :: v) sp')
    (hg'' : IsGallery r ℓ (u ++ j :: i :: j :: v)) : ∃ G'' : GalleryEval sp (u ++ j :: i :: j :: v) sp', G.eval = G''.eval := by
  have hev := GalleryEval.splitAt_eval u G
  generalize GalleryEval.splitAt u G = s at hev
  obtain ⟨ℓᵤ, spᵤ, Gu, Grest⟩ := s
  have hadm : IsGallery r ℓᵤ (j :: i :: j :: v) := Gu.applyGallery_eq ▸ IsGallery.of_append hg''
  cases Grest with
  | cons _ h₁ V₁ Grest₁ =>
    cases Grest₁ with
    | cons _ h₂ V₂ Grest₂ =>
      cases Grest₂ with
      | cons _ h₃ V₃ Gv =>
        cases hadm with
        | cons _ k₁ hadm₁ =>
          cases hadm₁ with
          | cons _ k₂ hadm₂ =>
            cases hadm₂ with
            | cons _ k₃ _ =>
              have e := Pos.succ_eq_castSucc hij   -- j.succ = i.castSucc
              have f₁ := adj_far ℓᵤ hij               -- swapPos ℓᵤ i j.castSucc = ℓᵤ j.castSucc ∧ swapPos ℓᵤ j i.succ = ℓᵤ i.succ
              -- W₁ at j on ℓᵤ = V₃'s pair (ℓ₂ i.castSucc, ℓ₂ i.succ) with ℓ₂ = swapPos (swapPos ℓᵤ i) j
              have d₁ : Disj r (ℓᵤ j.castSucc) (ℓᵤ j.succ) := by
                have d := V₃.disj
                rw [← e, swapPos_succ, f₁.1, (adj_far _ hij).2, swapPos_succ] at d
                rw [e]
                exact d
              -- W₂ at i on swapPos ℓᵤ j = V₂'s pair (ℓ₁ j.castSucc, ℓ₁ j.succ) with ℓ₁ = swapPos ℓᵤ i
              have d₂ : Disj r ((swapPos ℓᵤ j) i.castSucc) ((swapPos ℓᵤ j) i.succ) := by
                rw [← e, swapPos_succ, f₁.2]
                have d := V₂.disj
                rwa [f₁.1, e, swapPos_castSucc] at d
              -- W₃ at j on swapPos (swapPos ℓᵤ j) i = V₁'s pair (ℓᵤ i.castSucc, ℓᵤ i.succ)
              have d₃ : Disj r ((swapPos (swapPos ℓᵤ j) i) j.castSucc) ((swapPos (swapPos ℓᵤ j) i) j.succ) := by
                rw [(adj_far _ hij).1, swapPos_castSucc, e, swapPos_castSucc, f₁.2]
                exact V₁.disj
              obtain ⟨tq₁, ⟨W₁⟩⟩ := exists_swap spᵤ j d₁
              obtain ⟨tq₂, ⟨W₂⟩⟩ := exists_swap tq₁ i d₂
              obtain ⟨tq₃, ⟨W₃⟩⟩ := exists_swap tq₂ j d₃
              have hord : swapPos (swapPos (swapPos ℓᵤ j) i) j = swapPos (swapPos (swapPos ℓᵤ i) j) i := by
                have h := (MatsumotoStep.braid [] [] i j (Or.inr hij)).wordProd_eq
                simp only [List.nil_append] at h
                rw [← applyGallery_triple, ← applyGallery_triple]
                exact congrArg (fun w => ℓᵤ * w) h.symm
              refine ⟨Gu.append (.cons j k₁ W₁ (.cons i k₂ W₂ (.cons j k₃ W₃ (GalleryEval.transportStartOrd hord tq₃ Gv)))), ?_⟩
              have hhex := swapCell_hexagon hij W₁ W₂ W₃ V₁ V₂ V₃ (Spelling.eval_eq_of_order_eq hord tq₃ _)
              rw [hev, GalleryEval.append_eval]
              show Gu.eval ≫ swapCellSp V₁ ≫ swapCellSp V₂ ≫ swapCellSp V₃ ≫ Gv.eval =
                Gu.eval ≫ swapCellSp W₁ ≫ swapCellSp W₂ ≫ swapCellSp W₃ ≫ (GalleryEval.transportStartOrd hord tq₃ Gv).eval
              rw [GalleryEval.transportStartOrd_eval, ← Category.assoc (swapCellSp V₂), ← Category.assoc (swapCellSp V₁), ← hhex]
              simp only [Category.assoc]

/-- **P3: one Matsumoto step of the word keeps the 2-cell** (the new word a gallery, node D). -/
theorem GalleryEval.exists_of_matsumotoStep {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {g g'' : Gallery n} {sp' : Spelling I ℓ'}
    (G : GalleryEval sp g sp') (hs : MatsumotoStep g g'') (hg'' : IsGallery r ℓ g'') : ∃ G'' : GalleryEval sp g'' sp', G.eval = G''.eval := by
  cases hs with
  | braid u v i j hij =>
    rcases hij with hij | hij
    · exact GalleryEval.exists_of_braid₁ hij G hg''
    · exact GalleryEval.exists_of_braid₂ hij G hg''
  | comm u v i j hij => exact GalleryEval.exists_of_comm hij G hg''
  | delete u v i => exact GalleryEval.exists_of_delete G


/-! ## P4: along a Matsumoto path; the head theorems A1 and A2 -/

/-- **Along a Tits path** every word is a gallery (node D) and the 2-cell is kept (P3 at each step). -/
theorem GalleryEval.exists_of_reflTransGen {I : Interp r B} {ℓ ℓ' : Order n} {sp : Spelling I ℓ} {g g₀ : Gallery n} {sp' : Spelling I ℓ'}
    (G : GalleryEval sp g sp') (h : Relation.ReflTransGen MatsumotoStep g g₀) : ∃ G₀ : GalleryEval sp g₀ sp', G.eval = G₀.eval := by
  induction h with
  | refl => exact ⟨G, rfl⟩
  | tail hpath hstep ih =>
    obtain ⟨G₁, e₁⟩ := ih
    obtain ⟨G₂, e₂⟩ := GalleryEval.exists_of_matsumotoStep G₁ hstep
      ((G.isGallery.reflTransGen_matsumotoStep r hpath).matsumotoStep r hstep)
    exact ⟨G₂, e₁.trans e₂⟩

/-- A path of braid moves is a path of Matsumoto steps. -/
theorem reflTransGen_matsumotoStep_of_braidStep {w w' : List (Pos n)} (h : Relation.ReflTransGen BraidStep w w') :
    Relation.ReflTransGen MatsumotoStep w w' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail hstep.toMatsumotoStep

end Cattrace.MonoidalBicategory.NecklaceSigma
