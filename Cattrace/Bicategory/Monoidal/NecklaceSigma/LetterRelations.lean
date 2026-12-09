import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidWords
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws

/-!
# Letter-level relations of the braid words and D6 (node A part module; statements frozen by s2core 2026-11-17, proofs by G1 RB (R1, R3), G4 F1 (R2), s2core (R0))

Against the frozen carrier `NecklaceSigma/Formal.lean` d5f2caff (the set e49f82cd). The three relations of the adjacent letters
`letterCell obj k σ : tensorStrands obj σ ⟶ tensorStrands obj (swapAdj k σ)` as 1-cell EQUALITIES, the Coxeter relations of the
symmetric group realised strictly by the quasistrict symmetric monoidal bicategory. They are the three steps of D6
(`arrWordCell_eq_of_nodup`): every `MatsumotoStep` of G1's `MatsumotoFin` preserves the 1-cell of a word. Statements frozen (stub ed56d285); the
arrangement equalities are hypotheses (`h`), so that no list lemma is needed here; the in-range hypotheses make the statements true
(out of range a letter is the identity and the relation can fail on a non-nodup arrangement: `[a, a]`, `s_k s_k` vs `s_k`).

Carrier names used: `tensorStrands`, `swapAdj`, `letterCell`, `applyWord`, `arrWordCell` (Formal.lean); library: `braid`,
`braid_braid_eq_id` (Sylleptic), `braid_natural_id_snd` (QS.2, Braided.lean l. 166), `hexR_src_eq_tgt`/`hexS_src_eq_tgt` (QS.1, Braided.lean
l. 123 ff., with `hexRSrc`/`hexRTgt`), `isCast_interchanger_braid_snd` (Quasistrict.lean l. 588), `tensorHom_eq_comp` (Quasistrict.lean
l. 257), `tensorHom_assoc`, `comp_tensorHom_id`, `id_tensorHom_comp`, `id_tensorHom_id` (Gray.lean), `assoc_eqToHom`, `assocInv_eqToHom`,
`id_tensorHom_eqToHom`, `eqToHom_tensorHom_id` (Quasistrict.lean), `Bicategory.Strict.assoc/id_comp/comp_id`.
Descent under the strands below: `letterCell obj (k + 1) (x :: σ) = 𝟙 (obj x) ⊗ₘ letterCell obj k σ` and
`applyWord (x :: σ) [k+1, …] = x :: applyWord σ [k, …]` hold by `rfl`, so each proof is an induction on `k` reducing to `k = 0`, where the
arrangement is `a :: b :: c :: τ` (R1), `a :: b :: τ` (R3), and the letters are `assocInv ≫ (braid ⊗ₘ 𝟙) ≫ assoc` on the first strands;
`id_tensorHom_comp` and `id_tensorHom_eqToHom` carry the equation through `𝟙 (obj x) ⊗ₘ -`.
-/

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
  Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory Cattrace.SyllepticMonoidalBicategoryStruct
open scoped Cattrace.MonoidalBicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- Descent of a three-letter word under the strand `a`: `letterCell obj (k+1) (a :: σ) = 𝟙 (obj a) ⊗ₘ letterCell obj k σ` (rfl) and the
tensorator laws `id_tensorHom_comp`, `id_tensorHom_id`. -/
private theorem arrWordCell_cons_three_rb (obj : Strand m → B) (a : Strand m) (τ : List (Strand m)) (i j l : ℕ) :
    arrWordCell obj (a :: τ) [i + 1, j + 1, l + 1] = 𝟙 (obj a) ⊗ₘ arrWordCell obj τ [i, j, l] := by
  show (𝟙 (obj a) ⊗ₘ letterCell obj i τ) ≫ ((𝟙 (obj a) ⊗ₘ letterCell obj j (swapAdj i τ)) ≫
        ((𝟙 (obj a) ⊗ₘ letterCell obj l (swapAdj j (swapAdj i τ))) ≫
          𝟙 (obj a ⊗ tensorStrands obj (swapAdj l (swapAdj j (swapAdj i τ)))))) =
      𝟙 (obj a) ⊗ₘ (letterCell obj i τ ≫ (letterCell obj j (swapAdj i τ) ≫
        (letterCell obj l (swapAdj j (swapAdj i τ)) ≫ 𝟙 (tensorStrands obj (swapAdj l (swapAdj j (swapAdj i τ)))))))
  rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_id]

/-- **Yang–Baxter at `k = 0` on `a :: b :: c :: τ`**: `s_0 s_1 s_0 = s_1 s_0 s_1` as 1-cells, the letters spelled by `letterCell` with the
rest `T = tensorStrands obj τ`. The hexagon `hexR_src_eq_tgt` twice (at `(a, c, b)` and `(a, b, c)`) and `braid_natural_id_fst` at
`braid (obj b) (obj c)`; the cast bookkeeping (associators) by `Word.eval_eq_of_braids_eq` (two coherence words with the same positioned
braidings are the same 1-cell): the landed `braid_yangBaxter_right_rest` (`NecklaceSigma/YangBaxter.lean`) transcribed to these letters,
since that module is outside this file's frozen imports. -/
private theorem arrWordCell_yb_zero_rb (obj : Strand m → B) (a b c : Strand m) (τ : List (Strand m)) :
    arrWordCell obj (a :: b :: c :: τ) [0, 1, 0] = arrWordCell obj (a :: b :: c :: τ) [1, 0, 1] := by
  show (assocInv (obj a) (obj b) ((obj c) ⊗ (tensorStrands obj τ)) ≫ (((braid (obj a) (obj b)) ⊗ₘ (𝟙 ((obj c) ⊗ (tensorStrands obj τ)))) ≫ (assoc (obj b) (obj a) ((obj c) ⊗ (tensorStrands obj τ))))) ≫ (((𝟙 (obj b)) ⊗ₘ ((assocInv (obj a) (obj c) (tensorStrands obj τ)) ≫ (((braid (obj a) (obj c)) ⊗ₘ (𝟙 (tensorStrands obj τ))) ≫ (assoc (obj c) (obj a) (tensorStrands obj τ))))) ≫ (((assocInv (obj b) (obj c) ((obj a) ⊗ (tensorStrands obj τ))) ≫ (((braid (obj b) (obj c)) ⊗ₘ (𝟙 ((obj a) ⊗ (tensorStrands obj τ)))) ≫ (assoc (obj c) (obj b) ((obj a) ⊗ (tensorStrands obj τ))))) ≫ 𝟙 ((obj c) ⊗ ((obj b) ⊗ ((obj a) ⊗ (tensorStrands obj τ)))))) = ((𝟙 (obj a)) ⊗ₘ ((assocInv (obj b) (obj c) (tensorStrands obj τ)) ≫ (((braid (obj b) (obj c)) ⊗ₘ (𝟙 (tensorStrands obj τ))) ≫ (assoc (obj c) (obj b) (tensorStrands obj τ))))) ≫ (((assocInv (obj a) (obj c) ((obj b) ⊗ (tensorStrands obj τ))) ≫ (((braid (obj a) (obj c)) ⊗ₘ (𝟙 ((obj b) ⊗ (tensorStrands obj τ)))) ≫ (assoc (obj c) (obj a) ((obj b) ⊗ (tensorStrands obj τ))))) ≫ (((𝟙 (obj c)) ⊗ₘ ((assocInv (obj a) (obj b) (tensorStrands obj τ)) ≫ (((braid (obj a) (obj b)) ⊗ₘ (𝟙 (tensorStrands obj τ))) ≫ (assoc (obj b) (obj a) (tensorStrands obj τ))))) ≫ 𝟙 ((obj c) ⊗ ((obj b) ⊗ ((obj a) ⊗ (tensorStrands obj τ))))))
  simp only [Category.comp_id]

  have hx1 : ((braid (obj a) (obj c)) ⊗ₘ (𝟙 (obj b))) ≫ ((assoc (obj c) (obj a) (obj b)) ≫ ((𝟙 (obj c)) ⊗ₘ (braid (obj a) (obj b)))) = (assoc (obj a) (obj c) (obj b)) ≫ ((braid (obj a) ((obj c) ⊗ (obj b))) ≫ (assoc (obj c) (obj b) (obj a))) :=
    (hexR_src_eq_tgt (obj a) (obj c) (obj b)).symm
  have hn : ((𝟙 (obj a)) ⊗ₘ (braid (obj b) (obj c))) ≫ (braid (obj a) ((obj c) ⊗ (obj b))) = (braid (obj a) ((obj b) ⊗ (obj c))) ≫ ((braid (obj b) (obj c)) ⊗ₘ (𝟙 (obj a))) :=
    braid_natural_id_fst (X := (obj a)) (braid (obj b) (obj c))
  have hx2 : (assoc (obj a) (obj b) (obj c)) ≫ ((braid (obj a) ((obj b) ⊗ (obj c))) ≫ (assoc (obj b) (obj c) (obj a))) = ((braid (obj a) (obj b)) ⊗ₘ (𝟙 (obj c))) ≫ ((assoc (obj b) (obj a) (obj c)) ≫ ((𝟙 (obj b)) ⊗ₘ (braid (obj a) (obj c)))) :=
    hexR_src_eq_tgt (obj a) (obj b) (obj c)
  have s1 : Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.comp (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))))) (Word.comp (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj a)) (Obj.atom (obj c))) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))) (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))))) (Word.whiskerL (Obj.atom (obj c)) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj a)) (Obj.atom (obj b))) (Obj.atom (tensorStrands obj τ))) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))))) = Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.comp (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))))) (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (obj b))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj c)) (Obj.atom (obj b))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj a)) (Obj.atom (obj c))) (Obj.atom (obj b))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj a)) (Obj.atom (obj b))) (Word.whiskerL (Obj.atom (obj c)) (Word.braid (Obj.atom (obj a)) (Obj.atom (obj b)))))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))))))) :=
    Word.eval_eq_of_braids_eq _ _ (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.cons_append, List.nil_append, List.append_nil])
  have s2 : Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.comp (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))))) (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (obj b))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj c)) (Obj.atom (obj b))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj a)) (Obj.atom (obj c))) (Obj.atom (obj b))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj a)) (Obj.atom (obj b))) (Word.whiskerL (Obj.atom (obj c)) (Word.braid (Obj.atom (obj a)) (Obj.atom (obj b)))))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))))))) = Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.comp (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))))) (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (obj b))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj c)) (Obj.atom (obj b))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.assoc (Obj.atom (obj a)) (Obj.atom (obj c)) (Obj.atom (obj b))) (Word.comp (Word.braid (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (obj b)))) (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (obj a))))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))))))) := by
    simp only [Word.eval, Obj.eval]
    rw [hx1]
  have s3 : Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.comp (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))))) (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (obj b))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj c)) (Obj.atom (obj b))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.assoc (Obj.atom (obj a)) (Obj.atom (obj c)) (Obj.atom (obj b))) (Word.comp (Word.braid (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (obj b)))) (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (obj a))))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))))))) = Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c)))) (Word.braid (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (obj b))))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ))))))))) :=
    Word.eval_eq_of_braids_eq _ _ (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.cons_append, List.nil_append, List.append_nil])
  have s4 : Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c)))) (Word.braid (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (obj b))))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ))))))))) = Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c)))) (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (obj a)))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ))))))))) := by
    simp only [Word.eval, Obj.eval]
    rw [hn]
  have s5 : Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.braid (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c)))) (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (obj a)))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ))))))))) = Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.assoc (Obj.atom (obj a)) (Obj.atom (obj b)) (Obj.atom (obj c))) (Word.comp (Word.braid (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c)))) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (obj a))))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))))))))) :=
    Word.eval_eq_of_braids_eq _ _ (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.cons_append, List.nil_append, List.append_nil])
  have s6 : Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.assoc (Obj.atom (obj a)) (Obj.atom (obj b)) (Obj.atom (obj c))) (Word.comp (Word.braid (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c)))) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (obj a))))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))))))))) = Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj a)) (Obj.atom (obj b))) (Obj.atom (obj c))) (Word.comp (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (obj c))) (Word.whiskerL (Obj.atom (obj b)) (Word.braid (Obj.atom (obj a)) (Obj.atom (obj c)))))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))))))))) := by
    simp only [Word.eval, Obj.eval]
    rw [hx2]
  have s7 : Word.eval (Word.comp (Word.whiskerL (Obj.atom (obj a)) (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj a)) (Obj.atom (obj b))) (Obj.atom (obj c))) (Word.comp (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (obj c))) (Word.whiskerL (Obj.atom (obj b)) (Word.braid (Obj.atom (obj a)) (Obj.atom (obj c)))))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.assoc (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj b)) (Obj.atom (obj a))) (Obj.atom (tensorStrands obj τ))) (Word.whiskerL (Obj.atom (obj c)) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))))))))) = Word.eval (Word.comp (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj b)) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj a)) (Obj.atom (obj b))) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))) (Word.assoc (Obj.atom (obj b)) (Obj.atom (obj a)) (Obj.tensor (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ)))))) (Word.comp (Word.whiskerL (Obj.atom (obj b)) (Word.comp (Word.assocInv (Obj.atom (obj a)) (Obj.atom (obj c)) (Obj.atom (tensorStrands obj τ))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj a)) (Obj.atom (obj c))) (Obj.atom (tensorStrands obj τ))) (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))) (Word.comp (Word.assocInv (Obj.atom (obj b)) (Obj.atom (obj c)) (Obj.tensor (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (obj b)) (Obj.atom (obj c))) (Obj.tensor (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))) (Word.assoc (Obj.atom (obj c)) (Obj.atom (obj b)) (Obj.tensor (Obj.atom (obj a)) (Obj.atom (tensorStrands obj τ)))))))) :=
    Word.eval_eq_of_braids_eq _ _ (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.cons_append, List.nil_append, List.append_nil])
  exact (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7))))))).symm

/-- **(R1) Yang–Baxter for the letters** (fact): `s_k s_{k+1} s_k = s_{k+1} s_k s_{k+1}` as 1-cells, for three strands in range.
PROOF: induction on `k` (descent under `𝟙 (obj x) ⊗ₘ -`), then at `k = 0` on `a :: b :: c :: τ`, with `T := tensorStrands obj τ` and
all letters whiskered by `𝟙 T` through the `assoc`/`assocInv` casts (`tensorHom_assoc`, `comp_tensorHom_id`, `assoc_eqToHom`):
`(b_{a,b} ⊗ 𝟙 c) ≫ (𝟙 b ⊗ b_{a,c}) ≫ (b_{b,c} ⊗ 𝟙 a)
  = (b_{a,b} ⊗ 𝟙 c) ≫ b_{b ⊗ a, c}`                       (strict hexagon `hexR_src_eq_tgt b a c`: `b_{X⊗Y,Z} = (𝟙 X ⊗ b_{Y,Z}) ≫ (b_{X,Z} ⊗ 𝟙 Y)`)
`  = b_{a ⊗ b, c} ≫ (𝟙 c ⊗ b_{a,b})`                        (QS.2 `braid_natural_id_snd (braid a b)`, with `Y := c`)
`  = (𝟙 a ⊗ b_{b,c}) ≫ (b_{a,c} ⊗ 𝟙 b) ≫ (𝟙 c ⊗ b_{a,b})`  (strict hexagon `hexR_src_eq_tgt a b c`),
which is the right-hand word; if the library's `hexRSrc/hexRTgt` are bracketed the other way, `hexS_src_eq_tgt` is the one to use and the
casts `assoc_eqToHom` reconcile the bracketing. -/
theorem arrWordCell_yangBaxter (obj : Strand m → B) (σ : List (Strand m)) (k : ℕ) (hk : k + 2 < σ.length)
    (h : applyWord σ [k, k + 1, k] = applyWord σ [k + 1, k, k + 1]) :
    arrWordCell obj σ [k, k + 1, k] ≫ eqToHom (congrArg (tensorStrands obj) h) = arrWordCell obj σ [k + 1, k, k + 1] := by
  induction k generalizing σ with
  | zero =>
    rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨c, τ⟩⟩⟩
    · simp at hk
    · simp at hk
    · simp at hk
    · have e : eqToHom (congrArg (tensorStrands obj) h) =
          𝟙 (tensorStrands obj (applyWord (a :: b :: c :: τ) [0, 1, 0])) := eqToHom_refl _ _
      rw [e]
      erw [Category.comp_id]
      exact arrWordCell_yb_zero_rb obj a b c τ
  | succ k ih =>
    rcases σ with _ | ⟨a, τ⟩
    · simp at hk
    · have hk' : k + 2 < τ.length := by simp at hk; omega
      have h' : applyWord τ [k, k + 1, k] = applyWord τ [k + 1, k, k + 1] :=
        List.tail_eq_of_cons_eq (show a :: applyWord τ [k, k + 1, k] = a :: applyWord τ [k + 1, k, k + 1] from h)
      have e : eqToHom (congrArg (tensorStrands obj) h) =
          𝟙 (obj a) ⊗ₘ eqToHom (congrArg (tensorStrands obj) h') := by
        rw [id_tensorHom_eqToHom]; rfl
      rw [arrWordCell_cons_three_rb, e]
      erw [← id_tensorHom_comp]
      rw [ih τ hk' h', arrWordCell_cons_three_rb]

/-- (F1, R2 base) `k = 0` on `a :: b :: ρ`, the far letter `𝟙 a ⊗ₘ (𝟙 b ⊗ₘ g)` under the two strands: QS.3 with the braid in the first
slot (`isCast_blockInterchange_braid_fst`: `(𝟙 (a ⊗ b) ⊗ₘ g) ≫ (b_{a,b} ⊗ₘ 𝟙) = (b_{a,b} ⊗ₘ 𝟙) ≫ (𝟙 (b ⊗ a) ⊗ₘ g)`), the nested whiskers
flattened by `tensorHom_assoc`/`id_tensorHom_id`, the associators read as casts (`assoc_eqToHom`, `assocInv_eqToHom`). Bracketed as
`arrWordCell` composes: `(s_0 ≫ (s_j ≫ 𝟙)) ≫ cast = s_j ≫ (s_0 ≫ 𝟙)`. -/
private theorem farComm_base_g4 (a b : B) {R R' : B} (g : R ⟶ R') (p : b ⊗ (a ⊗ R') = b ⊗ (a ⊗ R')) :
    ((assocInv a b R ≫ (braid a b ⊗ₘ 𝟙 R) ≫ assoc b a R) ≫ ((𝟙 b ⊗ₘ (𝟙 a ⊗ₘ g)) ≫ 𝟙 (b ⊗ (a ⊗ R')))) ≫ eqToHom p =
      (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ g)) ≫ ((assocInv a b R' ≫ (braid a b ⊗ₘ 𝟙 R') ≫ assoc b a R') ≫ 𝟙 (b ⊗ (a ⊗ R'))) := by
  obtain ⟨q, -⟩ := isCast_blockInterchange_braid_fst (a := a) (b := b) g
  have h1 := tensorHom_assoc (𝟙 b) (𝟙 a) g
  have h2 := tensorHom_assoc (𝟙 a) (𝟙 b) g
  rw [id_tensorHom_id] at h1 h2
  rw [h1, h2] at q
  have q' := congrArg (fun z => eqToHom (tensorObj_assoc a b R).symm ≫ z ≫ eqToHom (tensorObj_assoc b a R')) q
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at q'
  rw [assoc_eqToHom, assoc_eqToHom, assocInv_eqToHom, assocInv_eqToHom]
  simp only [Category.assoc, eqToHom_refl, Category.comp_id]
  exact q'.symm

/-- (F1, R2 step) descent under `𝟙 x ⊗ₘ -`: the relation on the tail lifts through `id_tensorHom_comp`. -/
private theorem farComm_step_g4 (x : B) {A A' A'' C C' : B} (f : A ⟶ A') (g : A' ⟶ A'') (f' : A ⟶ C') (g' : C' ⟶ C) (p : A'' = C)
    (hyp : (f ≫ (g ≫ 𝟙 A'')) ≫ eqToHom p = f' ≫ (g' ≫ 𝟙 C)) (p' : x ⊗ A'' = x ⊗ C) :
    ((𝟙 x ⊗ₘ f) ≫ ((𝟙 x ⊗ₘ g) ≫ 𝟙 (x ⊗ A''))) ≫ eqToHom p' = (𝟙 x ⊗ₘ f') ≫ ((𝟙 x ⊗ₘ g') ≫ 𝟙 (x ⊗ C)) := by
  subst p
  simp only [Category.comp_id, eqToHom_refl] at hyp ⊢
  rw [← id_tensorHom_comp, ← id_tensorHom_comp, hyp]

/-- **(R2) Far commutation of the letters** (fact): `s_k s_j = s_j s_k` as 1-cells for `k + 2 ≤ j`, `j` in range. PROOF: descent under
`𝟙 (obj x) ⊗ₘ -` to `k = 0`: the arrangement is `a :: b :: ρ` and `s_j` acts on `ρ` at `j - 2`: `letterCell obj j (a :: b :: ρ) =
𝟙 (obj a) ⊗ₘ (𝟙 (obj b) ⊗ₘ letterCell obj (j-2) ρ)`, so the two letters are `f ⊗ₘ 𝟙 R` and `𝟙 _ ⊗ₘ g` for `f := b_{a,b}` (through the
`assoc` casts) and `g := letterCell obj (j-2) ρ`, and the claim is `(f ⊗ₘ 𝟙 R) ≫ (𝟙 ⊗ₘ g) = (𝟙 ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 R')`, i.e. the Gray
interchanger `Σ_{f,g}` is a cast (its source and target 1-cells equal): for `g` a bare braid this is QS.3 with the braid in the FIRST
slot, `isCast_blockInterchange_braid_fst`, read as the 1-cell equation (`IsCastIso` is `∃ p, e = eqToIso p`; `tensorHom_eq_comp` identifies the source with `f ⊗ₘ g`); for `g`
nested, `isCast_interchanger_id_tensorHom_left_of`, `isCast_interchanger_tensorHom_id_right_of`,
`isCast_interchanger_tensorHom_id_middle_iff` (QuasistrictInterchangerLaws l. 459–475) move the nesting of `g` (`𝟙 ⊗ₘ -`, `- ⊗ₘ 𝟙`) onto
`f`, and `isCast_interchanger_eqToHom_snd` with `interchanger_comp_right_eqToHom` absorb `g`'s `assoc`/`assocInv` casts. Alternatively a
direct induction on `j - 2` with the same four laws, or the slide `slide_of_isBraidWord` (R0 below) with `f := ` the bottom letter. -/
theorem arrWordCell_farComm (obj : Strand m → B) (σ : List (Strand m)) (k j : ℕ) (hkj : k + 2 ≤ j) (hj : j + 1 < σ.length)
    (h : applyWord σ [k, j] = applyWord σ [j, k]) :
    arrWordCell obj σ [k, j] ≫ eqToHom (congrArg (tensorStrands obj) h) = arrWordCell obj σ [j, k] := by
  induction k generalizing σ j with
  | zero =>
    obtain ⟨j'', rfl⟩ : ∃ j'', j = j'' + 2 := ⟨j - 2, by omega⟩
    rcases σ with _ | ⟨a, _ | ⟨b, ρ⟩⟩
    · simp only [List.length_nil] at hj; omega
    · simp only [List.length_cons, List.length_nil] at hj; omega
    · exact farComm_base_g4 (obj a) (obj b) (letterCell obj j'' ρ) _
  | succ k ih =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases σ with _ | ⟨x, σ'⟩
    · simp only [List.length_nil] at hj; omega
    · have h' : applyWord σ' [k, j'] = applyWord σ' [j', k] := List.cons_injective h
      exact farComm_step_g4 (obj x) _ _ _ _ (congrArg (tensorStrands obj) h')
        (ih σ' j' (by omega) (Nat.lt_of_succ_lt_succ hj) h') _

/-- `(b_{X,Y} ⊗ U_T) ⊙ (b_{Y,X} ⊗ U_T) = U` before any 1-cell: `comp_tensorHom_id`, `braid_braid_eq_id`, `id_tensorHom_id`. -/
private theorem braid_braid_tensorHom_id_comp_rb (X Y T : B) {W : B} (g : (X ⊗ Y) ⊗ T ⟶ W) :
    (braid X Y ⊗ₘ 𝟙 T) ≫ (braid Y X ⊗ₘ 𝟙 T) ≫ g = g := by
  rw [← Category.assoc, ← comp_tensorHom_id, braid_braid_eq_id, id_tensorHom_id, Category.id_comp]

/-- The word `s_0 s_0` on `a :: b :: τ` is the identity 1-cell: the middle `a ⊙ a•` cancels (`assoc_eqToHom`, `assocInv_eqToHom`),
`(b_{a,b} ⊗ U_T) ⊙ (b_{b,a} ⊗ U_T) = U` (`braid_braid_eq_id`), the outer `a• ⊙ a` cancels. -/
private theorem arrWordCell_two_zero_rb (obj : Strand m → B) (a b : Strand m) (τ : List (Strand m)) :
    arrWordCell obj (a :: b :: τ) [0, 0] = 𝟙 (tensorStrands obj (a :: b :: τ)) := by
  show (assocInv (obj a) (obj b) (tensorStrands obj τ) ≫ (braid (obj a) (obj b) ⊗ₘ 𝟙 (tensorStrands obj τ)) ≫
        assoc (obj b) (obj a) (tensorStrands obj τ)) ≫
      ((assocInv (obj b) (obj a) (tensorStrands obj τ) ≫ (braid (obj b) (obj a) ⊗ₘ 𝟙 (tensorStrands obj τ)) ≫
        assoc (obj a) (obj b) (tensorStrands obj τ)) ≫ 𝟙 (obj a ⊗ (obj b ⊗ tensorStrands obj τ))) =
    𝟙 (obj a ⊗ (obj b ⊗ tensorStrands obj τ))
  rw [assoc_eqToHom, assocInv_eqToHom, assoc_eqToHom, assocInv_eqToHom]
  simp only [Category.assoc, Category.comp_id, Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]
  rw [braid_braid_tensorHom_id_comp_rb]
  simp only [eqToHom_trans, eqToHom_refl]

/-- Descent of the word `s_{k+1} s_{k+1}` under the strand `a`: `letterCell obj (k+1) (a :: σ) = 𝟙 (obj a) ⊗ₘ letterCell obj k σ` (rfl) and
the tensorator laws `id_tensorHom_comp`, `id_tensorHom_id`. -/
private theorem arrWordCell_cons_two_rb (obj : Strand m → B) (a : Strand m) (τ : List (Strand m)) (k : ℕ) :
    arrWordCell obj (a :: τ) [k + 1, k + 1] = 𝟙 (obj a) ⊗ₘ arrWordCell obj τ [k, k] := by
  show (𝟙 (obj a) ⊗ₘ letterCell obj k τ) ≫ ((𝟙 (obj a) ⊗ₘ letterCell obj k (swapAdj k τ)) ≫
        𝟙 (obj a ⊗ tensorStrands obj (swapAdj k (swapAdj k τ)))) =
      𝟙 (obj a) ⊗ₘ (letterCell obj k τ ≫ (letterCell obj k (swapAdj k τ) ≫ 𝟙 (tensorStrands obj (swapAdj k (swapAdj k τ)))))
  rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_id]

/-- **(R3) Involution of a letter** (fact): `s_k s_k = 1` as 1-cells, `k` in range. PROOF: descent under `𝟙 (obj x) ⊗ₘ -` to `k = 0` on
`a :: b :: τ`: `(assocInv ≫ (b_{a,b} ⊗ 𝟙 T) ≫ assoc) ≫ (assocInv ≫ (b_{b,a} ⊗ 𝟙 T) ≫ assoc)`; the middle `assoc ≫ assocInv` is a cast
cancelling (`assoc_eqToHom`, `assocInv_eqToHom`, `eqToHom_trans`), `(b_{a,b} ⊗ 𝟙 T) ≫ (b_{b,a} ⊗ 𝟙 T) = (b_{a,b} ≫ b_{b,a}) ⊗ 𝟙 T`
(`comp_tensorHom_id`) `= 𝟙 (a ⊗ b) ⊗ₘ 𝟙 T = 𝟙` (`braid_braid_eq_id`, `id_tensorHom_id`), and the outer casts cancel to the cast of `h`. -/
theorem arrWordCell_involution (obj : Strand m → B) (σ : List (Strand m)) (k : ℕ) (hk : k + 1 < σ.length)
    (h : applyWord σ [k, k] = σ) :
    arrWordCell obj σ [k, k] ≫ eqToHom (congrArg (tensorStrands obj) h) = 𝟙 (tensorStrands obj σ) := by
  induction k generalizing σ with
  | zero =>
    rcases σ with _ | ⟨a, _ | ⟨b, τ⟩⟩
    · simp at hk
    · simp at hk
    · rw [arrWordCell_two_zero_rb]
      erw [Category.id_comp]
      exact eqToHom_refl _ _
  | succ k ih =>
    rcases σ with _ | ⟨a, τ⟩
    · simp at hk
    · have hk' : k + 1 < τ.length := by simpa using hk
      have h' : applyWord τ [k, k] = τ := List.tail_eq_of_cons_eq (show a :: applyWord τ [k, k] = a :: τ from h)
      have e : eqToHom (congrArg (tensorStrands obj) h) =
          𝟙 (obj a) ⊗ₘ eqToHom (congrArg (tensorStrands obj) h') := by
        rw [id_tensorHom_eqToHom]; rfl
      rw [arrWordCell_cons_two_rb, e]
      erw [← id_tensorHom_comp]
      rw [ih τ hk' h']
      exact id_tensorHom_id (obj a) (tensorStrands obj τ)

/-! ### R0, the slide: `Σ_{f, γ}` is a cast for every braid word `γ`, so a 1-cell on the strands below passes a braid word of the
strands above strictly (s2core, 2026-11-17) -/

/-- The interchanger with a composite second argument is a cast when it is one for both factors (`interchanger_comp_right_eqToHom`). -/
theorem isCast_interchanger_comp_snd {X X' Y Y' Y'' : B} (f : X ⟶ X') {k : Y ⟶ Y'} {k' : Y' ⟶ Y''}
    (h : IsCastIso (interchanger f k)) (h' : IsCastIso (interchanger f k')) : IsCastIso (interchanger f (k ≫ k')) := by
  show IsCast (interchanger f (k ≫ k')).hom
  rw [interchanger_comp_right_eqToHom]
  exact (IsCast.eqToHom _).comp ((h.whiskerRight _).comp ((IsCast.eqToHom _).comp
    ((IsCast.whiskerLeft _ h').comp (IsCast.eqToHom _))))

/-- **`Σ_{f, letter}` is a cast**: a letter under `k` strands is `𝟙 ⊗ₘ -` of a letter, moved onto `f` by
`isCast_interchanger_tensorHom_id_middle_iff`; the bottom letter is `assocInv ≫ (braid ⊗ₘ 𝟙) ≫ assoc`: casts (`isCast_interchanger_eqToHom_snd`),
a braid whiskered on the right (`isCast_interchanger_tensorHom_id_right_of`, QS.3 `isCast_interchanger_braid_snd`). -/
theorem isCast_interchanger_letterCell (obj : Strand m → B) :
    ∀ (k : ℕ) (σ : List (Strand m)) {X X' : B} (f : X ⟶ X'), IsCastIso (interchanger f (letterCell obj k σ))
  | 0, [], _, _, f => isCast_interchanger_id_snd f _
  | 0, [_], _, _, f => isCast_interchanger_id_snd f _
  | 0, a :: b :: τ, _, _, f => by
    show IsCastIso (interchanger f (assocInv (obj a) (obj b) (tensorStrands obj τ) ≫
      (braid (obj a) (obj b) ⊗ₘ 𝟙 (tensorStrands obj τ)) ≫ assoc (obj b) (obj a) (tensorStrands obj τ)))
    rw [assocInv_eqToHom, assoc_eqToHom]
    exact isCast_interchanger_comp_snd f (isCast_interchanger_eqToHom_snd f _)
      (isCast_interchanger_comp_snd f (isCast_interchanger_tensorHom_id_right_of _ (isCast_interchanger_braid_snd f))
        (isCast_interchanger_eqToHom_snd f _))
  | _ + 1, [], _, _, f => isCast_interchanger_id_snd f _
  | k + 1, a :: τ, _, _, f =>
    (isCast_interchanger_tensorHom_id_middle_iff f (obj a) (letterCell obj k τ)).mp
      (isCast_interchanger_letterCell obj k τ (f ⊗ₘ 𝟙 (obj a)))

/-- `Σ_{f, word}` is a cast (letters composed). -/
theorem isCast_interchanger_arrWordCell (obj : Strand m → B) (σ : List (Strand m)) (w : List ℕ) {X X' : B} (f : X ⟶ X') :
    IsCastIso (interchanger f (arrWordCell obj σ w)) := by
  induction w generalizing σ with
  | nil => exact isCast_interchanger_id_snd f _
  | cons k w ih =>
    show IsCastIso (interchanger f (letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) w))
    exact isCast_interchanger_comp_snd f (isCast_interchanger_letterCell obj k σ f) (ih _)

/-- `Σ_{f, γ}` is a cast for every braid word `γ`. -/
theorem isCast_interchanger_of_isBraidWord {obj : Strand m → B} {σ τ : List (Strand m)}
    {γ : tensorStrands obj σ ⟶ tensorStrands obj τ} (hγ : IsBraidWord obj γ) {X X' : B} (f : X ⟶ X') :
    IsCastIso (interchanger f γ) := by
  obtain ⟨w, h, rfl⟩ := hγ
  exact isCast_interchanger_comp_snd f (isCast_interchanger_arrWordCell obj σ w f) (isCast_interchanger_eqToHom_snd f _)

/-- **R0, the slide**: a 1-cell `f` on the strands below passes a braid word `γ` of the strands above strictly (the source and target
of the cast `Σ_{f,γ}`). -/
theorem slide_of_isBraidWord {obj : Strand m → B} {σ τ : List (Strand m)}
    {γ : tensorStrands obj σ ⟶ tensorStrands obj τ} (hγ : IsBraidWord obj γ) {X X' : B} (f : X ⟶ X') :
    (f ⊗ₘ 𝟙 (tensorStrands obj σ)) ≫ (𝟙 X' ⊗ₘ γ) = (𝟙 X ⊗ₘ γ) ≫ (f ⊗ₘ 𝟙 (tensorStrands obj τ)) := by
  obtain ⟨p, -⟩ := isCast_interchanger_of_isBraidWord hγ f
  exact p


/-! ## D6: two braid words with the same action on a nodup arrangement are the same 1-cell — the bridge to G1's Tits theorem
(s2core, 2026-11-17; public per the lead's choice (b): `swapAdj_eq_of_le`, `length_swapAdj`, `length_applyWord`, `letterCell_eq_of_le`,
`arrWordCell_congr`, `posWord`, `getElem?_applyWord`; the rest private `_s2`)

Letters out of range are identities (dropped); the letters in range are positions `Pos n` (`n + 1 = σ.length`); `applyWord` is the action
of `wordProd` on the entries; on a nodup arrangement equal actions mean equal permutations; `wordProd_eq_iff_eqvGen_matsumotoStep` (G1)
connects the two words by Matsumoto steps, each an equality of 1-cells by R1–R3 above, localised by `arrWordCell_append`. -/
/-! ### 1. Lists: lengths, out-of-range letters, entries after a letter -/

section Lists
variable {α : Type}

theorem length_swapAdj (k : ℕ) (σ : List α) : (swapAdj k σ).length = σ.length := (swapAdj_perm σ k).length_eq

theorem length_applyWord (σ : List α) (w : List ℕ) : (applyWord σ w).length = σ.length := (applyWord_perm σ w).length_eq

/-- An out-of-range letter does nothing to the arrangement. -/
theorem swapAdj_eq_of_le : ∀ (k : ℕ) (σ : List α), σ.length ≤ k + 1 → swapAdj k σ = σ
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | k + 1, a :: τ, h => by
    show a :: swapAdj k τ = a :: τ
    rw [swapAdj_eq_of_le k τ (by simpa using h)]

end Lists

/-! ### 2. Positions: the in-range letters of a word on an arrangement of length `n + 1` as `Pos n`; `applyWord` as the action of
`wordProd` on the entries -/

section Positions

/-- The letters of `w` that are in range on an arrangement of length `n + 1`, as positions; the others (identities) dropped. -/
def posWord (n : ℕ) (w : List ℕ) : List (Pos n) := w.filterMap fun k => if h : k < n then some ⟨k, h⟩ else none

private theorem posWord_nil_s2 (n : ℕ) : posWord n [] = [] := rfl

private theorem posWord_cons_of_lt_s2 (n : ℕ) {k : ℕ} (h : k < n) (w : List ℕ) : posWord n (k :: w) = ⟨k, h⟩ :: posWord n w := by
  simp [posWord, h]

private theorem posWord_cons_of_le_s2 (n : ℕ) {k : ℕ} (h : n ≤ k) (w : List ℕ) : posWord n (k :: w) = posWord n w := by
  simp [posWord, Nat.not_lt.mpr h]

private theorem posWord_map_val_s2 (n : ℕ) (u : List (Pos n)) : posWord n (u.map Fin.val) = u := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.map_cons, posWord_cons_of_lt_s2 n i.isLt, ih]

variable {α : Type}

/-- The entry of a letter's result, option form: the letter exchanges the entries at `k` and `k + 1`. -/
private theorem getElem?_swapAdj_s2 : ∀ (k : ℕ) (σ : List α) (i : ℕ), k + 1 < σ.length →
    (swapAdj k σ)[i]? = σ[if i = k then k + 1 else if i = k + 1 then k else i]?
  | 0, a :: b :: τ, 0, _ => rfl
  | 0, a :: b :: τ, 1, _ => rfl
  | 0, a :: b :: τ, i + 2, _ => rfl
  | k + 1, a :: τ, 0, _ => rfl
  | k + 1, a :: τ, i + 1, hk => by
    have ih := getElem?_swapAdj_s2 k τ i (by simpa using hk)
    show (swapAdj k τ)[i]? = _
    rw [ih]
    by_cases h1 : i = k
    · subst h1; simp
    · by_cases h2 : i = k + 1
      · subst h2; simp
      · simp [h1, h2]

/-- **`applyWord` is the action of `wordProd`**: the entry at `i` of the result is the entry of `σ` at the image of `i`. -/
theorem getElem?_applyWord {n : ℕ} (σ : List α) (hσ : σ.length = n + 1) (w : List ℕ) (i : ℕ) (hi : i < n + 1) :
    (applyWord σ w)[i]? = σ[(wordProd (posWord n w) ⟨i, hi⟩).val]? := by
  induction w generalizing σ i with
  | nil =>
    show σ[i]? = σ[(wordProd (posWord n []) ⟨i, hi⟩).val]?
    rw [posWord_nil_s2, wordProd_nil, Equiv.Perm.one_apply]
  | cons k w ih =>
    show (applyWord (swapAdj k σ) w)[i]? = _
    rw [ih (swapAdj k σ) ((length_swapAdj k σ).trans hσ)]
    by_cases hk : k < n
    · rw [posWord_cons_of_lt_s2 n hk, wordProd_cons, Equiv.Perm.mul_apply, getElem?_swapAdj_s2 k σ _ (by omega)]
      congr 1
      set p := wordProd (posWord n w) ⟨i, hi⟩ with hp
      by_cases h1 : p.val = k
      · have : p = Fin.castSucc ⟨k, hk⟩ := Fin.ext h1
        rw [adjSwap, this, Equiv.swap_apply_left]
        simp
      · by_cases h2 : p.val = k + 1
        · have : p = Fin.succ ⟨k, hk⟩ := Fin.ext h2
          rw [adjSwap, this, Equiv.swap_apply_right]
          simp
        · rw [adjSwap, Equiv.swap_apply_of_ne_of_ne (fun e => h1 (by rw [e]; rfl)) (fun e => h2 (by rw [e]; rfl))]
          simp [h1, h2]
    · rw [posWord_cons_of_le_s2 n (Nat.not_lt.mp hk), swapAdj_eq_of_le k σ (by omega)]

/-- On a nodup arrangement, equal actions are equal permutations. -/
private theorem wordProd_posWord_eq_of_applyWord_eq_s2 {n : ℕ} (σ : List α) (hσ : σ.length = n + 1) (hnd : σ.Nodup) (w w' : List ℕ)
    (h : applyWord σ w = applyWord σ w') : wordProd (posWord n w) = wordProd (posWord n w') := by
  ext i
  have hi := i.isLt
  have e := getElem?_applyWord σ hσ w i.val hi
  rw [h, getElem?_applyWord σ hσ w' i.val hi] at e
  exact (hnd.getElem?_inj (by rw [hσ]; exact Fin.isLt _)).mp e.symm

end Positions

/-! ### 3. Cells: out-of-range letters are casts; transport of `arrWordCell` along an equality of arrangements; dropping the
out-of-range letters -/

section Cells
/-- An out-of-range letter is the cast. -/
theorem letterCell_eq_of_le (obj : Strand m → B) : ∀ (k : ℕ) (σ : List (Strand m)) (h : σ.length ≤ k + 1),
    letterCell obj k σ = eqToHom (congrArg (tensorStrands obj) (swapAdj_eq_of_le k σ h).symm)
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | k + 1, a :: τ, h => by
    have ih := letterCell_eq_of_le obj k τ (by simpa using h)
    show 𝟙 (obj a) ⊗ₘ letterCell obj k τ = _
    rw [ih, id_tensorHom_eqToHom]
    rfl

/-- Transport of a word's cell along an equality of its arrangement. -/
theorem arrWordCell_congr (obj : Strand m → B) {σ σ' : List (Strand m)} (e : σ = σ') (w : List ℕ) :
    arrWordCell obj σ' w = eqToHom (congrArg (tensorStrands obj) e.symm) ≫ arrWordCell obj σ w ≫
      eqToHom (congrArg (tensorStrands obj) (congrArg (applyWord · w) e)) := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

/-- The action of a word is the action of its in-range letters. -/
private theorem applyWord_eq_applyWord_posWord_s2 {n : ℕ} (σ : List (Strand m)) (hσ : σ.length = n + 1) (w : List ℕ) :
    applyWord σ w = applyWord σ ((posWord n w).map Fin.val) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n + 1
  · rw [getElem?_applyWord σ hσ w i hi, getElem?_applyWord σ hσ _ i hi, posWord_map_val_s2]
  · rw [List.getElem?_eq_none_iff.mpr (by rw [length_applyWord]; omega),
      List.getElem?_eq_none_iff.mpr (by rw [length_applyWord]; omega)]

/-- **Dropping the out-of-range letters** keeps the cell (up to the cast); `u` is the word of in-range positions. -/
private theorem arrWordCell_eq_posWord_s2 (obj : Strand m → B) {n : ℕ} :
    ∀ (σ : List (Strand m)) (_hσ : σ.length = n + 1) (w : List ℕ) (u : List (Pos n)) (_hu : posWord n w = u)
      (e : applyWord σ w = applyWord σ (u.map Fin.val)),
    arrWordCell obj σ w ≫ eqToHom (congrArg (tensorStrands obj) e) = arrWordCell obj σ (u.map Fin.val)
  | σ, hσ, [], u, hu, e => by
    rw [posWord_nil_s2] at hu
    subst hu
    show 𝟙 _ ≫ eqToHom _ = 𝟙 _
    rw [Bicategory.Strict.id_comp]; rfl
  | σ, hσ, k :: w, u, hu, e => by
    have hσ' : (swapAdj k σ).length = n + 1 := (length_swapAdj k σ).trans hσ
    by_cases hk : k < n
    · rw [posWord_cons_of_lt_s2 n hk] at hu
      subst hu
      have ih := arrWordCell_eq_posWord_s2 obj (swapAdj k σ) hσ' w (posWord n w) rfl (applyWord_eq_applyWord_posWord_s2 _ hσ' w)
      show (letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) w) ≫ eqToHom _ =
        letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) ((posWord n w).map Fin.val)
      rw [Bicategory.Strict.assoc]
      exact congrArg (letterCell obj k σ ≫ ·) ih
    · rw [posWord_cons_of_le_s2 n (Nat.not_lt.mp hk)] at hu
      have hout : σ.length ≤ k + 1 := by omega
      have hs := swapAdj_eq_of_le k σ hout
      have e₁ : applyWord (swapAdj k σ) w = applyWord (swapAdj k σ) (u.map Fin.val) := by
        rw [← hu]; exact applyWord_eq_applyWord_posWord_s2 _ hσ' w
      have e₂ : applyWord (swapAdj k σ) (u.map Fin.val) = applyWord σ (u.map Fin.val) := by rw [hs]
      have ih := arrWordCell_eq_posWord_s2 obj (swapAdj k σ) hσ' w u hu e₁
      have hc : (letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) w) ≫ eqToHom (congrArg (tensorStrands obj) e) =
          (letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) w) ≫
            (eqToHom (congrArg (tensorStrands obj) e₁) ≫ eqToHom (congrArg (tensorStrands obj) e₂)) := by
        rw [eqToHom_trans]
      show (letterCell obj k σ ≫ arrWordCell obj (swapAdj k σ) w) ≫ eqToHom (congrArg (tensorStrands obj) e) = _
      rw [hc, letterCell_eq_of_le obj k σ hout, Bicategory.Strict.assoc, ← Bicategory.Strict.assoc (arrWordCell obj _ w), ih]
      exact (arrWordCell_congr obj hs (u.map Fin.val)).symm

end Cells

/-! ### 4. The cells with their target arrangement, the Matsumoto steps, and D6 -/

section D6
/-- The cell of a word with its target arrangement given: `arrWordCell` followed by the cast. -/
private def cellTo_s2 (obj : Strand m → B) (σ τ : List (Strand m)) (w : List ℕ) (h : applyWord σ w = τ) :
    tensorStrands obj σ ⟶ tensorStrands obj τ :=
  arrWordCell obj σ w ≫ eqToHom (congrArg (tensorStrands obj) h)

private theorem cellTo_nil_s2 (obj : Strand m → B) (σ τ : List (Strand m)) (h : applyWord σ [] = τ) :
    cellTo_s2 obj σ τ [] h = eqToHom (congrArg (tensorStrands obj) h) :=
  Bicategory.Strict.id_comp _

/-- Concatenation (`arrWordCell_append`, the carrier's fact). -/
private theorem cellTo_append_s2 (obj : Strand m → B) (σ τ υ : List (Strand m)) (A V : List ℕ) (h₁ : applyWord σ A = τ)
    (h₂ : applyWord τ V = υ) (h : applyWord σ (A ++ V) = υ) :
    cellTo_s2 obj σ υ (A ++ V) h = cellTo_s2 obj σ τ A h₁ ≫ cellTo_s2 obj τ υ V h₂ := by
  subst h₁; subst h₂
  show arrWordCell obj σ (A ++ V) ≫ eqToHom _ = (arrWordCell obj σ A ≫ eqToHom _) ≫ (arrWordCell obj _ V ≫ eqToHom _)
  rw [eqToHom_refl, eqToHom_refl, Bicategory.Strict.comp_id, Bicategory.Strict.comp_id]
  exact arrWordCell_append obj σ A V

/-- Two position words with one permutation act alike. -/
private theorem applyWord_map_val_eq_of_wordProd_eq_s2 {n : ℕ} (σ : List (Strand m)) (hσ : σ.length = n + 1) {x x' : List (Pos n)}
    (h : wordProd x = wordProd x') : applyWord σ (x.map Fin.val) = applyWord σ (x'.map Fin.val) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n + 1
  · rw [getElem?_applyWord σ hσ _ i hi, getElem?_applyWord σ hσ _ i hi, posWord_map_val_s2, posWord_map_val_s2, h]
  · rw [List.getElem?_eq_none_iff.mpr (by rw [length_applyWord]; omega),
      List.getElem?_eq_none_iff.mpr (by rw [length_applyWord]; omega)]

/-- **R1 in `cellTo_s2` form.** -/
private theorem cellTo_yangBaxter_s2 (obj : Strand m → B) (σ τ : List (Strand m)) (k : ℕ) (hk : k + 2 < σ.length)
    (h : applyWord σ [k, k + 1, k] = τ) (h' : applyWord σ [k + 1, k, k + 1] = τ) :
    cellTo_s2 obj σ τ [k, k + 1, k] h = cellTo_s2 obj σ τ [k + 1, k, k + 1] h' := by
  subst h'
  show arrWordCell obj σ [k, k + 1, k] ≫ eqToHom _ = arrWordCell obj σ [k + 1, k, k + 1] ≫ eqToHom _
  rw [eqToHom_refl, Bicategory.Strict.comp_id]
  exact arrWordCell_yangBaxter obj σ k hk h

/-- R1 with the second letter given by an equation (no dependent rewrite needed at the use site). -/
private theorem cellToYangBaxterEq_s2 (obj : Strand m → B) (σ τ : List (Strand m)) (k j : ℕ) (hj : j = k + 1) (hk : k + 2 < σ.length)
    (h : applyWord σ [k, j, k] = τ) (h' : applyWord σ [j, k, j] = τ) :
    cellTo_s2 obj σ τ [k, j, k] h = cellTo_s2 obj σ τ [j, k, j] h' := by
  subst hj
  exact cellTo_yangBaxter_s2 obj σ τ k hk h h'

/-- **R2 in `cellTo_s2` form.** -/
private theorem cellTo_farComm_s2 (obj : Strand m → B) (σ τ : List (Strand m)) (k j : ℕ) (hkj : k + 2 ≤ j) (hj : j + 1 < σ.length)
    (h : applyWord σ [k, j] = τ) (h' : applyWord σ [j, k] = τ) :
    cellTo_s2 obj σ τ [k, j] h = cellTo_s2 obj σ τ [j, k] h' := by
  subst h'
  show arrWordCell obj σ [k, j] ≫ eqToHom _ = arrWordCell obj σ [j, k] ≫ eqToHom _
  rw [eqToHom_refl, Bicategory.Strict.comp_id]
  exact arrWordCell_farComm obj σ k j hkj hj h

/-- **R3 in `cellTo_s2` form.** -/
private theorem cellTo_involution_s2 (obj : Strand m → B) (σ τ : List (Strand m)) (k : ℕ) (hk : k + 1 < σ.length)
    (h : applyWord σ [k, k] = τ) (h' : applyWord σ [] = τ) :
    cellTo_s2 obj σ τ [k, k] h = cellTo_s2 obj σ τ [] h' := by
  subst h'
  rw [cellTo_nil_s2, eqToHom_refl]
  exact arrWordCell_involution obj σ k hk h

/-- Localisation: two words differing in a middle piece with equal cells between the same arrangements have equal cells. -/
private theorem cellTo_middle_s2 (obj : Strand m → B) (σ τ : List (Strand m)) (A M M' V : List ℕ)
    (hM : applyWord (applyWord σ A) M = applyWord (applyWord σ A) M')
    (hV : applyWord (applyWord (applyWord σ A) M') V = τ)
    (e : applyWord σ (A ++ (M ++ V)) = τ) (e' : applyWord σ (A ++ (M' ++ V)) = τ)
    (hc : cellTo_s2 obj (applyWord σ A) (applyWord (applyWord σ A) M') M hM = cellTo_s2 obj (applyWord σ A) _ M' rfl) :
    cellTo_s2 obj σ τ (A ++ (M ++ V)) e = cellTo_s2 obj σ τ (A ++ (M' ++ V)) e' := by
  have h₂ : applyWord (applyWord σ A) (M ++ V) = τ := (applyWord_append σ A (M ++ V)).symm.trans e
  have h₂' : applyWord (applyWord σ A) (M' ++ V) = τ := (applyWord_append σ A (M' ++ V)).symm.trans e'
  rw [cellTo_append_s2 obj σ _ τ A (M ++ V) rfl h₂ e, cellTo_append_s2 obj σ _ τ A (M' ++ V) rfl h₂' e',
    cellTo_append_s2 obj _ _ τ M V hM hV h₂, cellTo_append_s2 obj _ _ τ M' V rfl hV h₂', hc]

/-- **One Matsumoto step keeps the cell**: localised by `cellTo_middle_s2`, the middle piece by R1–R3. -/
private theorem cellTo_eq_of_matsumotoStep_s2 (obj : Strand m → B) {n : ℕ} (σ τ : List (Strand m)) (hσ : σ.length = n + 1)
    {x x' : List (Pos n)} (hs : MatsumotoStep x x') (e : applyWord σ (x.map Fin.val) = τ) (e' : applyWord σ (x'.map Fin.val) = τ) :
    cellTo_s2 obj σ τ (x.map Fin.val) e = cellTo_s2 obj σ τ (x'.map Fin.val) e' := by
  have hlen : ∀ (A : List (Pos n)), (applyWord σ (A.map Fin.val)).length = n + 1 := fun A => (length_applyWord _ _).trans hσ
  cases hs with
  | braid u v i j hij =>
    have hmid : wordProd [i, j, i] = wordProd [j, i, j] := (MatsumotoStep.braid [] [] i j hij).wordProd_eq
    have e'' : applyWord σ (u.map Fin.val ++ j.val :: i.val :: j.val :: v.map Fin.val) = τ := by
      simpa only [List.map_append, List.map_cons] using e'
    simp only [List.map_append, List.map_cons]
    refine cellTo_middle_s2 obj σ τ (u.map Fin.val) [i.val, j.val, i.val] [j.val, i.val, j.val] (v.map Fin.val)
      (applyWord_map_val_eq_of_wordProd_eq_s2 _ (hlen u) hmid)
      ((applyWord_append _ _ _).symm.trans ((applyWord_append _ _ _).symm.trans e'')) _ _ ?_
    rcases hij with hij | hij
    · exact cellToYangBaxterEq_s2 obj _ _ i.val j.val hij.symm (by rw [hlen]; omega) _ _
    · exact (cellToYangBaxterEq_s2 obj _ _ j.val i.val hij.symm (by rw [hlen]; omega) _ _).symm
  | comm u v i j hij =>
    have hmid : wordProd [i, j] = wordProd [j, i] := (MatsumotoStep.comm [] [] i j hij).wordProd_eq
    have e'' : applyWord σ (u.map Fin.val ++ j.val :: i.val :: v.map Fin.val) = τ := by
      simpa only [List.map_append, List.map_cons] using e'
    simp only [List.map_append, List.map_cons]
    refine cellTo_middle_s2 obj σ τ (u.map Fin.val) [i.val, j.val] [j.val, i.val] (v.map Fin.val)
      (applyWord_map_val_eq_of_wordProd_eq_s2 _ (hlen u) hmid)
      ((applyWord_append _ _ _).symm.trans ((applyWord_append _ _ _).symm.trans e'')) _ _ ?_
    rcases hij with hij | hij
    · exact cellTo_farComm_s2 obj _ _ i.val j.val hij (by rw [hlen]; omega) _ _
    · exact (cellTo_farComm_s2 obj _ _ j.val i.val hij (by rw [hlen]; omega) _ _).symm
  | delete u v i =>
    have hmid : wordProd [i, i] = wordProd [] := (MatsumotoStep.delete [] [] i).wordProd_eq
    have e'' : applyWord σ (u.map Fin.val ++ v.map Fin.val) = τ := by
      simpa only [List.map_append] using e'
    simp only [List.map_append, List.map_cons]
    exact cellTo_middle_s2 obj σ τ (u.map Fin.val) [i.val, i.val] [] (v.map Fin.val)
      (applyWord_map_val_eq_of_wordProd_eq_s2 _ (hlen u) hmid)
      ((applyWord_append _ _ _).symm.trans ((applyWord_append _ _ _).symm.trans e'')) _ _
      (cellTo_involution_s2 obj _ _ i.val (by rw [hlen]; omega) _ _)

end D6

/-! ### 5. The `EqvGen` induction and D6 -/

section Final
/-- **Matsumoto-equivalent position words have the same cell.** -/
private theorem cellTo_eq_of_eqvGen_s2 (obj : Strand m → B) {n : ℕ} (σ : List (Strand m)) (hσ : σ.length = n + 1)
    {x x' : List (Pos n)} (h : Relation.EqvGen MatsumotoStep x x') :
    ∀ (τ : List (Strand m)) (e : applyWord σ (x.map Fin.val) = τ) (e' : applyWord σ (x'.map Fin.val) = τ),
      cellTo_s2 obj σ τ (x.map Fin.val) e = cellTo_s2 obj σ τ (x'.map Fin.val) e' := by
  induction h with
  | rel x y hxy => intro τ e e'; exact cellTo_eq_of_matsumotoStep_s2 obj σ τ hσ hxy e e'
  | refl x => intro τ e e'; rfl
  | symm x y _ ih => intro τ e e'; exact (ih τ e' e).symm
  | trans x y z hxy _ ih₁ ih₂ =>
    intro τ e e'
    have ey : applyWord σ (y.map Fin.val) = τ :=
      (applyWord_map_val_eq_of_wordProd_eq_s2 σ hσ ((wordProd_eq_iff_eqvGen_matsumotoStep x y).mpr hxy)).symm.trans e
    exact (ih₁ τ e ey).trans (ih₂ τ ey e')

private theorem applyWord_nil_arr_s2 {α : Type} (w : List ℕ) : applyWord ([] : List α) w = [] := by
  induction w with
  | nil => rfl
  | cons k w ih => show applyWord (swapAdj k []) w = []; rw [swapAdj_eq_of_le k [] (by simp)]; exact ih

/-- On the empty arrangement every word is a cast. -/
private theorem arrWordCell_nil_arr_s2 (obj : Strand m → B) (w : List ℕ) :
    arrWordCell obj [] w = eqToHom (congrArg (tensorStrands obj) (applyWord_nil_arr_s2 w).symm) := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    show letterCell obj k [] ≫ arrWordCell obj (swapAdj k []) w = _
    have hs : swapAdj k [] = ([] : List (Strand m)) := swapAdj_eq_of_le k [] (by simp)
    rw [letterCell_eq_of_le obj k [] (by simp), arrWordCell_congr obj hs.symm w, ih]
    simp only [eqToHom_trans]
    rfl

/-- **D6 (node B's key step, shared with S0): two braid words with the same action on a nodup arrangement are the same 1-cell** (PROVED 2026-11-17, s2core, by the bridge above).
PROOF: the letters act on positions; on a nodup arrangement the two words have the same permutation of positions, so by Tits
(`tits_adjacentTranspositions`) they are connected by braid moves `s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}`, far commutations
`s_i s_j = s_j s_i` (`|i-j| ≥ 2`) and insertions/deletions of `s_i s_i`; each move is an equality of 1-cells in the quasistrict
symmetric monoidal bicategory: the Yang–Baxter equality from the strict hexagons (`hexR_src_eq_tgt`, QS.1) and the naturality of `b`
at a braid letter (`braid_natural_id_fst/snd`, QS.2), the far commutation from the tensorator at a braid (`tensorHom_braid_fst/snd`,
QS.3, with the Gray tensor of 1-cells), the cancellation from `braid_braid_eq_id`; the casts by `IsCast.ext`. -/
theorem arrWordCell_eq_of_nodup (obj : Strand m → B) {σ : List (Strand m)} (hσ : σ.Nodup) (w w' : List ℕ)
    (h : applyWord σ w = applyWord σ w') :
    arrWordCell obj σ w ≫ eqToHom (congrArg (tensorStrands obj) h) = arrWordCell obj σ w' := by
  obtain _ | ⟨a, σ₀⟩ := σ
  · rw [arrWordCell_nil_arr_s2 obj w, arrWordCell_nil_arr_s2 obj w', eqToHom_trans]
  · have hl : (a :: σ₀).length = σ₀.length + 1 := rfl
    have ew := applyWord_eq_applyWord_posWord_s2 (a :: σ₀) hl w
    have ew' := applyWord_eq_applyWord_posWord_s2 (a :: σ₀) hl w'
    have A := arrWordCell_eq_posWord_s2 obj (a :: σ₀) hl w _ rfl ew
    have A' := arrWordCell_eq_posWord_s2 obj (a :: σ₀) hl w' _ rfl ew'
    have A2 : arrWordCell obj (a :: σ₀) w =
        arrWordCell obj (a :: σ₀) ((posWord σ₀.length w).map Fin.val) ≫ eqToHom (congrArg (tensorStrands obj) ew.symm) := by
      rw [← A, Bicategory.Strict.assoc, eqToHom_trans, eqToHom_refl, Bicategory.Strict.comp_id]
    have A2' : arrWordCell obj (a :: σ₀) w' =
        arrWordCell obj (a :: σ₀) ((posWord σ₀.length w').map Fin.val) ≫ eqToHom (congrArg (tensorStrands obj) ew'.symm) := by
      rw [← A', Bicategory.Strict.assoc, eqToHom_trans, eqToHom_refl, Bicategory.Strict.comp_id]
    have hg : Relation.EqvGen MatsumotoStep (posWord σ₀.length w) (posWord σ₀.length w') :=
      (wordProd_eq_iff_eqvGen_matsumotoStep _ _).mp (wordProd_posWord_eq_of_applyWord_eq_s2 (a :: σ₀) hl hσ w w' h)
    have C := cellTo_eq_of_eqvGen_s2 obj (a :: σ₀) hl hg _ (ew.symm.trans (h.trans ew')) rfl
    unfold cellTo_s2 at C
    rw [eqToHom_refl, Bicategory.Strict.comp_id] at C
    rw [A2, A2', ← C, Bicategory.Strict.assoc, Bicategory.Strict.assoc, eqToHom_trans, eqToHom_trans]

/-- **D6, for braid words** (from `arrWordCell_eq_of_nodup`): two braid words between the same nodup arrangements are equal. -/
theorem IsBraidWord.eq_of_nodup {obj : Strand m → B} {σ τ : List (Strand m)} (hσ : σ.Nodup)
    {f g : tensorStrands obj σ ⟶ tensorStrands obj τ} (hf : IsBraidWord obj f) (hg : IsBraidWord obj g) : f = g := by
  obtain ⟨w, hw, rfl⟩ := hf
  obtain ⟨w', hw', rfl⟩ := hg
  have D := arrWordCell_eq_of_nodup obj hσ w w' (hw.trans hw'.symm)
  rw [← D, Bicategory.Strict.assoc, eqToHom_trans]

end Final


/-! ## The shifted word: a braid word under a block of strands is a braid word (statement frozen as the stub ShiftedWord.lean e75253ef,
s2core 2026-11-17; proof G4 F1) -/

/-! #### Private helpers of `IsBraidWord.whiskerLeft_append` (G4 hand F1, text protocol for G2): the shifted arrangement (`applyWord_cons_map_succ`, BraidWords), the letter shift by one strand, `IsBraidWord` under `𝟙 (obj x) ⊗ₘ -`, and the two cast
lemmas over variable objects. Equations between cells whose types agree only after unfolding `tensorStrands` are composed in term mode
(`Eq.trans`, `congrArg₂`), since `rw` rejects such goals. -/

/-- (F1) **The letter shift by one strand**: a word's cell whiskered under one strand is the cell of the word raised by one, up to the
cast of `applyWord_cons_map_succ` (`letterCell obj (k + 1) (x :: σ) = 𝟙 (obj x) ⊗ₘ letterCell obj k σ` by `rfl`; `id_tensorHom_comp`). -/
private theorem id_tensorHom_arrWordCell_g4 (obj : Strand m → B) (x : Strand m) :
    ∀ (σ : List (Strand m)) (w : List ℕ),
      (𝟙 (obj x) ⊗ₘ arrWordCell obj σ w : tensorStrands obj (x :: σ) ⟶ tensorStrands obj (x :: applyWord σ w)) =
        arrWordCell obj (x :: σ) (w.map (· + 1)) ≫ eqToHom (congrArg (tensorStrands obj) (applyWord_cons_map_succ x σ w))
  | σ, [] => by
    show 𝟙 (obj x) ⊗ₘ 𝟙 (tensorStrands obj σ) =
      𝟙 (obj x ⊗ tensorStrands obj σ) ≫ eqToHom (rfl : obj x ⊗ tensorStrands obj σ = obj x ⊗ tensorStrands obj σ)
    rw [id_tensorHom_id, eqToHom_refl, Category.comp_id]
  | σ, k :: w =>
    ((id_tensorHom_comp (obj x) (letterCell obj k σ) (arrWordCell obj (swapAdj k σ) w)).trans
      (congrArg (fun z => (𝟙 (obj x) ⊗ₘ letterCell obj k σ) ≫ z) (id_tensorHom_arrWordCell_g4 obj x (swapAdj k σ) w))).trans
      (Category.assoc _ _ _).symm

/-- (F1) `IsBraidWord` is stable under whiskering by one strand: the word raised by one. -/
private theorem isBraidWord_id_tensorHom_g4 (obj : Strand m → B) (x : Strand m) {σ τ : List (Strand m)}
    {g : tensorStrands obj σ ⟶ tensorStrands obj τ} (hg : IsBraidWord obj g) :
    IsBraidWord obj (σ := x :: σ) (τ := x :: τ) (𝟙 (obj x) ⊗ₘ g) := by
  obtain ⟨w, h, rfl⟩ := hg
  refine ⟨w.map (· + 1), (applyWord_cons_map_succ x σ w).trans (congrArg (x :: ·) h), ?_⟩
  exact (id_tensorHom_comp (obj x) _ _).trans
    ((congrArg₂ (fun a b => a ≫ b) (id_tensorHom_arrWordCell_g4 obj x σ w)
      (id_tensorHom_eqToHom (obj x) (congrArg (tensorStrands obj) h))).trans
      ((Category.assoc _ _ _).trans (congrArg (fun z => arrWordCell obj (x :: σ) (w.map (· + 1)) ≫ z) (eqToHom_trans _ _))))

/-- (F1) A braid word's equal is a braid word. -/
private theorem isBraidWord_of_eq_g4 {obj : Strand m → B} {σ τ : List (Strand m)} {f g : tensorStrands obj σ ⟶ tensorStrands obj τ}
    (hf : IsBraidWord obj f) (e : f = g) : IsBraidWord obj g := e ▸ hf

/-- (F1) The empty prefix: `𝟙 (unitObj B) ⊗ₘ f` between the unit casts is `f` (`id_tensorHom`). -/
private theorem unit_whisker_eq_g4 {X Y : B} (f : X ⟶ Y) (p₁ : X = unitObj B ⊗ X) (p₂ : unitObj B ⊗ Y = Y) :
    eqToHom p₁ ≫ (𝟙 (unitObj B) ⊗ₘ f) ≫ eqToHom p₂ = f := by
  rw [id_tensorHom]
  simp

/-- (F1) Nesting one strand: `𝟙 (x ⊗ Y) ⊗ₘ γ` between the associativity casts is `𝟙 x ⊗ₘ -` of the cell under `Y` between its own casts
(`tensorHom_assoc`, `id_tensorHom_id`). -/
private theorem nest_whisker_eq_g4 (x : B) {Y Z Z' A A' : B} (γ : Z ⟶ Z') (hA : A = Y ⊗ Z) (hA' : A' = Y ⊗ Z')
    (P : x ⊗ A = (x ⊗ Y) ⊗ Z) (Q : (x ⊗ Y) ⊗ Z' = x ⊗ A') :
    eqToHom P ≫ (𝟙 (x ⊗ Y) ⊗ₘ γ) ≫ eqToHom Q = 𝟙 x ⊗ₘ (eqToHom hA ≫ (𝟙 Y ⊗ₘ γ) ≫ eqToHom hA'.symm) := by
  subst hA hA'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have h := tensorHom_assoc (𝟙 x) (𝟙 Y) γ
  rw [id_tensorHom_id] at h
  rw [h]
  simp

/-- **The shifted word** (proof by G4 hand F1, 2026-11-17): a braid word on `ρ` whiskered under the strands `ins`, between the `tensorStrands_append` casts, is a
braid word on `ins ++ ρ` (every letter raised by `ins.length`). -/
theorem IsBraidWord.whiskerLeft_append (obj : Strand m → B) (ins : List (Strand m)) {ρ ρ' : List (Strand m)}
    {γ : tensorStrands obj ρ ⟶ tensorStrands obj ρ'} (hγ : IsBraidWord obj γ) :
    IsBraidWord obj (eqToHom (tensorStrands_append obj ins ρ) ≫ (𝟙 (tensorStrands obj ins) ⊗ₘ γ) ≫
      eqToHom (tensorStrands_append obj ins ρ').symm) := by
  induction ins with
  | nil => exact isBraidWord_of_eq_g4 hγ (unit_whisker_eq_g4 γ _ _).symm
  | cons x ins' ih =>
    exact isBraidWord_of_eq_g4 (isBraidWord_id_tensorHom_g4 obj x ih)
      (nest_whisker_eq_g4 (obj x) γ (tensorStrands_append obj ins' ρ) (tensorStrands_append obj ins' ρ') _ _).symm

end Cattrace.MonoidalBicategory.NecklaceSigma
