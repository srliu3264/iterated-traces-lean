import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words

/-!
# Merge associativity (L2): the braided axiom (1,3) in the merge vocabulary

`mergeTop_assoc`: merging the single crossings `b_{Z,t}, b_{Z,r}` under `u` (`mergeTop₂`) and then `b_{Z,u}` with the
block (`mergeTop₃`) equals the stacked merge of `b_{Z,u}, b_{Z,t}` over `r` (`mergeUnder₂`) followed by the block merge
(`mergeBlockTop₂`), up to the associator of `⊙`. This is the braided axiom `shuffle_1_3 (z₁ ⊗ z₂) u t r` (Stay's
shuffling of one object past three) read in the vocabulary of the generated jumps.

**Method.** A bookkeeping cell between two coherence words with the same positioned braidings is `rebr` (the Words
module). `rebrConj a b η` transports a cell `η : w₁.eval ≅ w₂.eval` along `rebr` to any words `a, b` with the braids of
`w₁, w₂`; `ctxIso pre η post` is an atom in a word context. Every merge is `rebrConj S T (ctxIso pre (hexagon)⁻¹ post)`
with one of the hexagons `hexR Z u t`, `hexR Z u (t ⊗ r)`, `hexR Z (u ⊗ t) r`, `U_u ⊗ hexR Z t r`, `hexR Z u t ⊗ U_r`
(section `Merges`); the axiom (1,3) is an equation between such transports (`shuffle_rebrConj`), its six bookkeeping
stretches being explicit formal cells `cL₀ … cR₃`; contexts with equal braids are interchangeable (`rebrConj_ctx`);
`U_u ⊗ hexR Z t r` cancels against its inverse.

**Sorries.** None here. `#print axioms mergeTop_assoc` shows `sorryAx`, inherited through `rebr` from exactly two named
theorems of the Words module, `Cell.eval_unique` and `threeFoldBraid_quasistrictBookkeeping` (the quasistrict bookkeeping
nodes); the statement itself is built from `rebr`, so this dependence is intrinsic to it.

**Pitfall.** Proofs of braid equalities that enter a term must have the stated type: a bare `rfl` proof has the type
`A = A` of its left side, and `rw` then fails on every term containing it ("did not find an occurrence"), which is why
`rebrConj` defaults its proofs to `id rfl` and why the vocabulary's `rebr … (by rfl)` terms are rewritten with `erw`.
Cells typed on words (`wlIso`, `wrIso`, `tlW`, `trW`, `ctxIso`, `hexW`, `hexRVar₁W`, `assocW`) keep the implicit
1-cells in `Word.eval` form, which the `rebr` lemmas need to match; `show` converts a goal to that form before
rewriting, and `dsimp only [Word.eval]` (never `Obj.eval`) converts back for `bicategory`.
-/

set_option linter.unusedSectionVars false

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Positions

variable {B : Type u}

/-! ### Braid positions shift with the prefix -/

theorem Word.braidsAux_shift {s t : Obj B} (w : Word s t) (pre : List B) :
    w.braidsAux pre = (w.braidsAux []).map (fun b => (pre ++ b.1, b.2)) := by
  induction w generalizing pre with
  | id _ => rfl
  | assoc _ _ _ => rfl
  | assocInv _ _ _ => rfl
  | braid s t => simp [Word.braidsAux]
  | comp f g ihf ihg => simp only [Word.braidsAux]; rw [ihf pre, ihg pre, List.map_append]
  | whiskerL p f ih =>
    simp only [Word.braidsAux]
    rw [ih (pre ++ p.strands), ih ([] ++ p.strands), List.map_map]
    simp only [List.nil_append, Function.comp_def, List.append_assoc]
  | whiskerR f _ ih => simp only [Word.braidsAux]; exact ih pre

theorem Word.braidsAux_congr {s t : Obj B} {w₁ w₂ : Word s t} (h : w₁.braids = w₂.braids) (pre : List B) :
    w₁.braidsAux pre = w₂.braidsAux pre := by
  rw [Word.braidsAux_shift w₁, Word.braidsAux_shift w₂]; exact congrArg _ h

theorem braids_compL {r s t : Obj B} (u : Word r s) {w₁ w₂ : Word s t} (h : w₁.braids = w₂.braids) :
    (u.comp w₁).braids = (u.comp w₂).braids := by
  have h' : w₁.braidsAux [] = w₂.braidsAux [] := h
  show u.braidsAux [] ++ w₁.braidsAux [] = u.braidsAux [] ++ w₂.braidsAux []; rw [h']

theorem braids_compR {s t r : Obj B} {w₁ w₂ : Word s t} (h : w₁.braids = w₂.braids) (u : Word t r) :
    (w₁.comp u).braids = (w₂.comp u).braids := by
  have h' : w₁.braidsAux [] = w₂.braidsAux [] := h
  show w₁.braidsAux [] ++ u.braidsAux [] = w₂.braidsAux [] ++ u.braidsAux []; rw [h']

theorem braids_whiskerL (p : Obj B) {s t : Obj B} {w₁ w₂ : Word s t} (h : w₁.braids = w₂.braids) :
    (Word.whiskerL p w₁).braids = (Word.whiskerL p w₂).braids :=
  Word.braidsAux_congr h _

theorem braids_whiskerR {s t : Obj B} {w₁ w₂ : Word s t} (h : w₁.braids = w₂.braids) (q : Obj B) :
    (Word.whiskerR w₁ q).braids = (Word.whiskerR w₂ q).braids := h

end Positions

section Transport

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

noncomputable section

/-- The bookkeeping before the hexagon atom in `hexRVar₁ X Y Z`: `b_{X,Y⊗Z} ⟶ a• ⊙ (a ⊙ b_{X,Y⊗Z} ⊙ a) ⊙ a•`
(right unitor, unit of `a_{Y,Z,X}`, associators, left unitor, counit of `a_{X,Y,Z}`). -/
def hexRVar₁Pre (X Y Z : B) :
    braid X (Y ⊗ Z) ≅ assocInv X Y Z ≫ hexRSrc X Y Z ≫ assocInv Y Z X :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (braid X (Y ⊗ Z)) (assocUnit Y Z X) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (assocCounit X Y Z).symm _ ≪≫ α_ _ _ _) (assocInv Y Z X) ≪≫
    α_ _ _ _

/-- `R₁ = pre ; (a• ◁ R ▷ a•) ; post` with `post` the reassociation of the five factors. -/
theorem hexRVar₁_eq_pre_hexR (X Y Z : B) :
    hexRVar₁ X Y Z =
      hexRVar₁Pre X Y Z ≪≫ whiskerLeftIso (assocInv X Y Z) (whiskerRightIso (hexR X Y Z) (assocInv Y Z X)) ≪≫
        (whiskerLeftIso (assocInv X Y Z) (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _))) := by
  ext
  simp only [hexRVar₁, hexRVar₁Pre, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The source and target words of `R` at the tensor words `X Y Z`. -/
abbrev wHexRSrc (X Y Z : Obj B) : Word ((X.tensor Y).tensor Z) (Y.tensor (Z.tensor X)) :=
  (Word.assoc X Y Z).comp ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X))

abbrev wHexRTgt (X Y Z : Obj B) : Word ((X.tensor Y).tensor Z) (Y.tensor (Z.tensor X)) :=
  (Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z)))

/-- The hexagon atom `R_{X,Y,Z}` in a word context: `pre ◁ R ▷ post`. -/
abbrev hexAt {a b : Obj B} (X Y Z : Obj B) (pre : Word a ((X.tensor Y).tensor Z)) (post : Word (Y.tensor (Z.tensor X)) b) :
    (pre.comp ((wHexRSrc X Y Z).comp post)).eval ≅ (pre.comp ((wHexRTgt X Y Z).comp post)).eval :=
  whiskerLeftIso pre.eval (whiskerRightIso (hexR X.eval Y.eval Z.eval) post.eval)

/-- The word `a• ⊙ (a ⊙ b ⊙ a) ⊙ a•` after `pre`, and the target word of `R₁`. -/
abbrev wR₁Mid (X Y Z : Obj B) : Word (X.tensor (Y.tensor Z)) ((Y.tensor Z).tensor X) :=
  (Word.assocInv X Y Z).comp ((wHexRSrc X Y Z).comp (Word.assocInv Y Z X))

abbrev wR₁Tgt (X Y Z : Obj B) : Word (X.tensor (Y.tensor Z)) ((Y.tensor Z).tensor X) :=
  (Word.assocInv X Y Z).comp ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp
    ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))))

theorem hexRVar₁Pre_eq_rebr (X Y Z : Obj B) :
    hexRVar₁Pre X.eval Y.eval Z.eval = rebr (Word.braid X (Y.tensor Z)) (wR₁Mid X Y Z) :=
  (rebr_eq_cell (Cell.trans (Cell.symm (Cell.compId (Word.braid X (Y.tensor Z))))
    (Cell.trans (Cell.compL (Word.braid X (Y.tensor Z)) (Cell.assocUnit Y Z X))
    (Cell.trans (Cell.symm (Cell.compAssoc (Word.braid X (Y.tensor Z)) (Word.assoc Y Z X) (Word.assocInv Y Z X)))
    (Cell.trans (Cell.compR (Cell.trans (Cell.symm (Cell.idComp ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X))))
        (Cell.trans (Cell.compR (Cell.symm (Cell.assocCounit X Y Z)) ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X)))
          (Cell.compAssoc (Word.assocInv X Y Z) (Word.assoc X Y Z) ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X)))))
        (Word.assocInv Y Z X))
      (Cell.compAssoc (Word.assocInv X Y Z) ((Word.assoc X Y Z).comp ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X)))
        (Word.assocInv Y Z X)))))) rfl).symm

theorem hexRVar₁Post_eq_rebr (X Y Z : Obj B) :
    (whiskerLeftIso (assocInv X.eval Y.eval Z.eval) (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)) :
        ((Word.assocInv X Y Z).comp ((wHexRTgt X Y Z).comp (Word.assocInv Y Z X))).eval ≅ (wR₁Tgt X Y Z).eval) =
      rebr ((Word.assocInv X Y Z).comp ((wHexRTgt X Y Z).comp (Word.assocInv Y Z X))) (wR₁Tgt X Y Z) :=
  (rebr_eq_cell (Cell.compL (Word.assocInv X Y Z) (Cell.trans
      (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z)))
        (Word.assocInv Y Z X))
      (Cell.compL (Word.whiskerR (Word.braid X Y) Z)
        (Cell.compAssoc (Word.assoc Y X Z) (Word.whiskerL Y (Word.braid X Z)) (Word.assocInv Y Z X))))) rfl).symm

/-- **`R₁` in bookkeeping normal form**: `rebr ; (a• ◁ R ▷ a•) ; rebr`. -/
theorem hexRVar₁_eq_rebr_hexAt (X Y Z : Obj B) :
    hexRVar₁ X.eval Y.eval Z.eval =
      rebr (Word.braid X (Y.tensor Z)) (wR₁Mid X Y Z) ≪≫ hexAt X Y Z (Word.assocInv X Y Z) (Word.assocInv Y Z X) ≪≫
        rebr ((Word.assocInv X Y Z).comp ((wHexRTgt X Y Z).comp (Word.assocInv Y Z X))) (wR₁Tgt X Y Z) := by
  rw [hexRVar₁_eq_pre_hexR, hexRVar₁Pre_eq_rebr, ← hexRVar₁Post_eq_rebr]
  rfl

/-! ### Contexts: moving an atom between two bookkeeping contexts, tensor-whiskered contexts -/

/-- (G1) An atom `η` between the coherence words `ws`, `wt` in the context `pre ◁ − ▷ post` equals the same atom in the
context `pre' ◁ − ▷ post'` conjugated by the bookkeeping between the contexts (interchange of disjoint 2-cells). -/
theorem ctx_conj {a m n b : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre pre' : Word a m)
    (post post' : Word n b) (hp : pre.braids = pre'.braids) (hq : post.braids = post'.braids) :
    whiskerLeftIso pre.eval (whiskerRightIso η post.eval) =
      (whiskerRightIso (rebr pre pre' hp) (ws.eval ≫ post.eval) ≪≫
          whiskerLeftIso pre'.eval (whiskerLeftIso ws.eval (rebr post post' hq))) ≪≫
        whiskerLeftIso pre'.eval (whiskerRightIso η post'.eval) ≪≫
        (whiskerLeftIso pre'.eval (whiskerLeftIso wt.eval (rebr post post' hq).symm) ≪≫
          whiskerRightIso (rebr pre pre' hp).symm (wt.eval ≫ post.eval)) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  symm
  rw [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp_assoc, whisker_exchange,
    hom_inv_whiskerRight_assoc, whisker_exchange, Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- (G2, left) A tensor-whiskered context: `U_P ⊗ (pre ◁ η ▷ post)` is `(U_P ⊗ pre) ◁ (U_P ⊗ η) ▷ (U_P ⊗ post)` between
the tensorators `tensorLeftComp₃` (bookkeeping cells). -/
theorem tlIso_ctx (P : Obj B) {a m n b : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word a m)
    (post : Word n b) :
    tlIso P.eval (whiskerLeftIso pre.eval (whiskerRightIso η post.eval)) =
      (tensorLeftComp₃ P.eval pre.eval ws.eval post.eval).symm ≪≫
        whiskerLeftIso (𝟙 P.eval ⊗ₘ pre.eval) (whiskerRightIso (tlIso P.eval η) (𝟙 P.eval ⊗ₘ post.eval)) ≪≫
        tensorLeftComp₃ P.eval pre.eval wt.eval post.eval := by
  ext
  simp only [tensorLeftComp₃, tensorLeftComp, tlIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc,
    whiskerLeft_comp]
  rw [whiskerLeft_map₂_eq_assoc, Iso.hom_inv_id_assoc, map₂_whiskerRight_eq]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, whiskerLeft_map₂_eq_assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  apply Prod.ext
  · dsimp; simp
  · dsimp; simp

theorem tensorLeftComp₃_eq_rebr (P : Obj B) {a m n b : Obj B} (pre : Word a m) (ws : Word m n) (post : Word n b) :
    tensorLeftComp₃ P.eval pre.eval ws.eval post.eval =
      rebr ((Word.whiskerL P pre).comp ((Word.whiskerL P ws).comp (Word.whiskerL P post)))
        (Word.whiskerL P (pre.comp (ws.comp post))) :=
  (rebr_eq_cell (Cell.trans (Cell.compL (Word.whiskerL P pre) (Cell.whiskerLComp P ws post))
    (Cell.whiskerLComp P pre (ws.comp post))) rfl).symm

/-- (G2, right) `(pre ◁ η ▷ post) ⊗ U_Q` is `(pre ⊗ U_Q) ◁ (η ⊗ U_Q) ▷ (post ⊗ U_Q)` between the tensorators
`tensorRightComp₃`. -/
theorem trIso_ctx {a m n b : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (pre : Word a m) (post : Word n b)
    (Q : Obj B) :
    trIso (whiskerLeftIso pre.eval (whiskerRightIso η post.eval)) Q.eval =
      (tensorRightComp₃ pre.eval ws.eval post.eval Q.eval).symm ≪≫
        whiskerLeftIso (pre.eval ⊗ₘ 𝟙 Q.eval) (whiskerRightIso (trIso η Q.eval) (post.eval ⊗ₘ 𝟙 Q.eval)) ≪≫
        tensorRightComp₃ pre.eval wt.eval post.eval Q.eval := by
  ext
  simp only [tensorRightComp₃, tensorRightComp, trIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc,
    whiskerLeft_comp]
  rw [whiskerLeft_map₂_eq_assoc, Iso.hom_inv_id_assoc, map₂_whiskerRight_eq]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, whiskerLeft_map₂_eq_assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  apply Prod.ext
  · dsimp; simp
  · dsimp; simp

theorem tensorRightComp₃_eq_rebr {a m n b : Obj B} (pre : Word a m) (ws : Word m n) (post : Word n b) (Q : Obj B) :
    tensorRightComp₃ pre.eval ws.eval post.eval Q.eval =
      rebr ((Word.whiskerR pre Q).comp ((Word.whiskerR ws Q).comp (Word.whiskerR post Q)))
        (Word.whiskerR (pre.comp (ws.comp post)) Q) :=
  (rebr_eq_cell (Cell.trans (Cell.compL (Word.whiskerR pre Q) (Cell.whiskerRComp ws post Q))
    (Cell.whiskerRComp pre (ws.comp post) Q)) rfl).symm

/-! ### Bookkeeping absorbed by `rebr` -/

/-! ### The axiom (1,3) with its bookkeeping stretches as formal cells -/

section Shuffle

variable (X Y Z W : Obj B)

/-- `P`, the source word of axiom (1,3): `(a_{XYZ} ⊗ W) ⊙ a_{X,YZ,W} ⊙ b_{X,(YZ)W} ⊙ a_{YZ,W,X} ⊙ a_{Y,Z,WX}`. -/
abbrev wP : Word (((X.tensor Y).tensor Z).tensor W) (Y.tensor (Z.tensor (W.tensor X))) :=
  (Word.whiskerR (Word.assoc X Y Z) W).comp ((Word.assoc X (Y.tensor Z) W).comp
    ((Word.braid X ((Y.tensor Z).tensor W)).comp ((Word.assoc (Y.tensor Z) W X).comp (Word.assoc Y Z (W.tensor X)))))

/-- The word at the left hexagon: `a_{XY,Z,W} ⊙ (a_{X,Y,ZW} ⊙ b_{X,Y(ZW)} ⊙ a_{Y,ZW,X}) ⊙ (Y ⊗ a_{Z,W,X})`. -/
abbrev wLhex : Word (((X.tensor Y).tensor Z).tensor W) (Y.tensor (Z.tensor (W.tensor X))) :=
  (Word.assoc (X.tensor Y) Z W).comp ((wHexRSrc X Y (Z.tensor W)).comp (Word.whiskerL Y (Word.assoc Z W X)))

/-- The bookkeeping `P ⟶ wLhex`: L1 `π⁻¹_{Y,Z,W,X}`, L2 `b_{(U_X, a_{Y,Z,W})}⁻¹`, L3 `π_{X,Y,Z,W}`, with the associators. -/
def cL₀ : Cell (wP X Y Z W) (wLhex X Y Z W) :=
  Cell.trans (Cell.compL _ (Cell.compL _ (Cell.compL _ (Cell.symm (Cell.pentagon Y Z W X)))))
  (Cell.trans (Cell.compL _ (Cell.compL _ (Cell.trans
      (Cell.symm (Cell.compAssoc (Word.braid X ((Y.tensor Z).tensor W)) (Word.whiskerR (Word.assoc Y Z W) X) _))
      (Cell.trans (Cell.compR (Cell.symm (Cell.braidNatR X (Word.assoc Y Z W) rfl)) _)
        (Cell.compAssoc (Word.whiskerL X (Word.assoc Y Z W)) (Word.braid X (Y.tensor (Z.tensor W))) _)))))
  (Cell.trans (Cell.compL _ (Cell.symm (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (Word.assoc Y Z W)) _)))
  (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.assoc X Y Z) W)
      ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))) _))
  (Cell.trans (Cell.compR (Cell.pentagon X Y Z W) _)
  (Cell.trans (Cell.compAssoc (Word.assoc (X.tensor Y) Z W) (Word.assoc X Y (Z.tensor W)) _)
  (Cell.compL _ (Cell.trans (Cell.compL _ (Cell.symm (Cell.compAssoc (Word.braid X (Y.tensor (Z.tensor W)))
      (Word.assoc Y (Z.tensor W) X) (Word.whiskerL Y (Word.assoc Z W X)))))
    (Cell.symm (Cell.compAssoc (Word.assoc X Y (Z.tensor W))
      ((Word.braid X (Y.tensor (Z.tensor W))).comp (Word.assoc Y (Z.tensor W) X)) (Word.whiskerL Y (Word.assoc Z W X)))))))))))

end Shuffle

end

/-! ### `rebr` on the level of 2-cells -/

theorem rebr_hom_trans {s t : Obj B} (w₁ w₂ w₃ : Word s t) (h₁₂ : w₁.braids = w₂.braids) (h₂₃ : w₂.braids = w₃.braids) :
    (rebr w₁ w₂ h₁₂).hom ≫ (rebr w₂ w₃ h₂₃).hom = (rebr w₁ w₃ (h₁₂.trans h₂₃)).hom := by
  rw [← Iso.trans_hom, rebr_trans]

theorem rebr_hom_trans_assoc {s t : Obj B} (w₁ w₂ w₃ : Word s t) (h₁₂ : w₁.braids = w₂.braids)
    (h₂₃ : w₂.braids = w₃.braids) {X : s.eval ⟶ t.eval} (f : w₃.eval ⟶ X) :
    (rebr w₁ w₂ h₁₂).hom ≫ (rebr w₂ w₃ h₂₃).hom ≫ f = (rebr w₁ w₃ (h₁₂.trans h₂₃)).hom ≫ f := by
  rw [← Category.assoc, rebr_hom_trans]

theorem rebr_hom_self {s t : Obj B} (w : Word s t) (h : w.braids = w.braids) : (rebr w w h).hom = 𝟙 _ := by
  rw [rebr_refl]; rfl

theorem rebr_inv {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) :
    (rebr w₁ w₂ h).inv = (rebr w₂ w₁ h.symm).hom := by
  rw [← Iso.symm_hom, rebr_symm]

theorem whiskerLeft_rebr_hom {r s t : Obj B} (u : Word r s) (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) :
    u.eval ◁ (rebr w₁ w₂ h).hom = (rebr (u.comp w₁) (u.comp w₂) (braids_compL u h)).hom := by
  rw [rebr_compL u w₁ w₂ h (braids_compL u h)]; rfl

theorem rebr_hom_whiskerRight {s t r : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) (u : Word t r) :
    (rebr w₁ w₂ h).hom ▷ u.eval = (rebr (w₁.comp u) (w₂.comp u) (braids_compR h u)).hom := by
  rw [rebr_compR w₁ w₂ u h (braids_compR h u)]; rfl

theorem tlIso_rebr_hom (p : Obj B) {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) :
    (tlIso p.eval (rebr w₁ w₂ h)).hom = (rebr (Word.whiskerL p w₁) (Word.whiskerL p w₂) (braids_whiskerL p h)).hom := by
  rw [rebr_whiskerL p w₁ w₂ h (braids_whiskerL p h)]

theorem trIso_rebr_hom {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) (q : Obj B) :
    (trIso (rebr w₁ w₂ h) q.eval).hom = (rebr (Word.whiskerR w₁ q) (Word.whiskerR w₂ q) (braids_whiskerR h q)).hom := by
  rw [rebr_whiskerR w₁ w₂ q h (braids_whiskerR h q)]

theorem tlIso_trans_hom (P : B) {X Y : B} {f g k : X ⟶ Y} (α : f ≅ g) (β : g ≅ k) :
    (tlIso P (α ≪≫ β)).hom = (tlIso P α).hom ≫ (tlIso P β).hom := by
  simp only [tlIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1; apply Prod.ext <;> simp

theorem trIso_trans_hom {X Y : B} {f g k : X ⟶ Y} (α : f ≅ g) (β : g ≅ k) (Q : B) :
    (trIso (α ≪≫ β) Q).hom = (trIso α Q).hom ≫ (trIso β Q).hom := by
  simp only [trIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1; apply Prod.ext <;> simp

/-! ### Transport of a 2-cell along the bookkeeping -/

/-- `η : w₁.eval ≅ w₂.eval` transported along the bookkeeping to `a.eval ≅ b.eval`, for words `a, b` with the braids of
`w₁, w₂`: `rebr a w₁ ≪≫ η ≪≫ rebr w₂ b`. The braid equalities default to `id rfl`, a proof whose type is the stated
equality (a bare `rfl` has the type `_ = _` of its left side, which blocks `rw` on terms containing it). -/
noncomputable def rebrConj {s t : Obj B} (a b : Word s t) {w₁ w₂ : Word s t} (η : w₁.eval ≅ w₂.eval)
    (h₁ : a.braids = w₁.braids := by exact id rfl) (h₂ : w₂.braids = b.braids := by exact id rfl) : a.eval ≅ b.eval :=
  rebr a w₁ h₁ ≪≫ η ≪≫ rebr w₂ b h₂

variable {s t : Obj B} {a b c : Word s t} {w₁ w₂ : Word s t}

/-- `u ◁ η`, typed on words. -/
abbrev wlIso {r : Obj B} (u : Word r s) (η : w₁.eval ≅ w₂.eval) : (u.comp w₁).eval ≅ (u.comp w₂).eval :=
  whiskerLeftIso u.eval η

/-- `η ▷ u`, typed on words. -/
abbrev wrIso {r : Obj B} (η : w₁.eval ≅ w₂.eval) (u : Word t r) : (w₁.comp u).eval ≅ (w₂.comp u).eval :=
  whiskerRightIso η u.eval

/-- `U_P ⊗ η`, typed on words. -/
abbrev tlW (P : Obj B) (η : w₁.eval ≅ w₂.eval) : (Word.whiskerL P w₁).eval ≅ (Word.whiskerL P w₂).eval := tlIso P.eval η

/-- `η ⊗ U_Q`, typed on words. -/
abbrev trW (η : w₁.eval ≅ w₂.eval) (Q : Obj B) : (Word.whiskerR w₁ Q).eval ≅ (Word.whiskerR w₂ Q).eval := trIso η Q.eval

/-- An atom `η` in the context `pre ⊙ _ ⊙ post`, typed on words. -/
abbrev ctxIso {a' m n b' : Obj B} (pre : Word a' m) {ws wt : Word m n} (η : ws.eval ≅ wt.eval) (post : Word n b') :
    (pre.comp (ws.comp post)).eval ≅ (pre.comp (wt.comp post)).eval :=
  whiskerLeftIso pre.eval (whiskerRightIso η post.eval)

theorem rebrConj_hom (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) :
    (rebrConj a b η h₁ h₂).hom = (rebr a w₁ h₁).hom ≫ η.hom ≫ (rebr w₂ b h₂).hom := by
  simp [rebrConj]

theorem rebrConj_inv (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) :
    (rebrConj a b η h₁ h₂).inv = (rebr b w₂ h₂.symm).hom ≫ η.inv ≫ (rebr w₁ a h₁.symm).hom := by
  simp [rebrConj, rebr_inv]

theorem rebr_trans_rebrConj (x : Word s t) (hx : x.braids = a.braids) (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids)
    (h₂ : w₂.braids = b.braids) : rebr x a hx ≪≫ rebrConj a b η h₁ h₂ = rebrConj x b η (hx.trans h₁) h₂ := by
  ext; simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_trans_assoc]

theorem rebrConj_trans_rebr (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) (y : Word s t)
    (hy : b.braids = y.braids) : rebrConj a b η h₁ h₂ ≪≫ rebr b y hy = rebrConj a y η h₁ (h₂.trans hy) := by
  ext; simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans]

theorem rebrConj_symm (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) :
    (rebrConj a b η h₁ h₂).symm = rebrConj b a η.symm h₂.symm h₁.symm := by
  ext; simp only [Iso.symm_hom, rebrConj_inv, rebrConj_hom]

theorem rebrConj_conj {a' b' : Word s t} (η : w₁.eval ≅ w₂.eval) (h₁' : a'.braids = w₁.braids) (h₂' : w₂.braids = b'.braids)
    (h₁ : a.braids = a'.braids) (h₂ : b'.braids = b.braids) :
    rebrConj a b (rebrConj a' b' η h₁' h₂') h₁ h₂ = rebrConj a b η (h₁.trans h₁') (h₂'.trans h₂) := by
  ext; simp only [rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]

theorem rebrConj_whiskerLeft {r : Obj B} (u : Word r s) (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids)
    (h₂ : w₂.braids = b.braids) :
    whiskerLeftIso u.eval (rebrConj a b η h₁ h₂) =
      rebrConj (u.comp a) (u.comp b) (wlIso u η) (braids_compL u h₁) (braids_compL u h₂) := by
  ext; simp only [rebrConj_hom, whiskerLeftIso_hom, whiskerLeft_comp, whiskerLeft_rebr_hom]; rfl

theorem rebrConj_whiskerRight {r : Obj B} (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids)
    (u : Word t r) :
    whiskerRightIso (rebrConj a b η h₁ h₂) u.eval =
      rebrConj (a.comp u) (b.comp u) (wrIso η u) (braids_compR h₁ u) (braids_compR h₂ u) := by
  ext; simp only [rebrConj_hom, whiskerRightIso_hom, comp_whiskerRight, rebr_hom_whiskerRight]; rfl

theorem rebrConj_tlIso (P : Obj B) (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) :
    tlIso P.eval (rebrConj a b η h₁ h₂) =
      rebrConj (Word.whiskerL P a) (Word.whiskerL P b) (tlW P η) (braids_whiskerL P h₁) (braids_whiskerL P h₂) := by
  ext; rw [rebrConj]; simp only [rebrConj_hom, tlIso_trans_hom, tlIso_rebr_hom]; rfl

theorem rebrConj_trIso (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) (Q : Obj B) :
    trIso (rebrConj a b η h₁ h₂) Q.eval =
      rebrConj (Word.whiskerR a Q) (Word.whiskerR b Q) (trW η Q) (braids_whiskerR h₁ Q) (braids_whiskerR h₂ Q) := by
  ext; rw [rebrConj]; simp only [rebrConj_hom, trIso_trans_hom, trIso_rebr_hom]; rfl

/-- A transported cell followed by the transport of its inverse is the bookkeeping. -/
theorem rebrConj_trans_symm_self (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₂.braids) (h₂ : w₁.braids = b.braids)
    (h₁' : b.braids = w₁.braids) (h₂' : w₂.braids = c.braids) :
    rebrConj a b η.symm h₁ h₂ ≪≫ rebrConj b c η h₁' h₂' = rebr a c (h₁.trans h₂') := by
  ext; simp only [Iso.trans_hom, rebrConj_hom, Iso.symm_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_self,
    Category.id_comp, Iso.inv_hom_id_assoc, rebr_hom_trans]

theorem rebrConj_trans_self_symm (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids)
    (h₁' : b.braids = w₂.braids) (h₂' : w₁.braids = c.braids) :
    rebrConj a b η h₁ h₂ ≪≫ rebrConj b c η.symm h₁' h₂' = rebr a c (h₁.trans h₂') := by
  ext; simp only [Iso.trans_hom, rebrConj_hom, Iso.symm_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_self,
    Category.id_comp, Iso.hom_inv_id_assoc, rebr_hom_trans]

/-- A bookkeeping cell transported is the bookkeeping. -/
theorem rebrConj_eq_rebr (η : w₁.eval ≅ w₂.eval) (h : w₁.braids = w₂.braids) (hη : η = rebr w₁ w₂ h) (h₁ : a.braids = w₁.braids)
    (h₂ : w₂.braids = b.braids) : rebrConj a b η h₁ h₂ = rebr a b ((h₁.trans h).trans h₂) := by
  ext; simp only [rebrConj_hom, hη, rebr_hom_trans]

/-- Two cells that differ by bookkeeping on both sides transport to the same cell. -/
theorem rebrConj_congr_of_hom {p₁ p₂ q₁ q₂ : Word s t} (θ : p₁.eval ≅ q₂.eval) (θ' : p₂.eval ≅ q₁.eval)
    (h : p₁.braids = p₂.braids) (h' : q₁.braids = q₂.braids)
    (e : θ.hom = (rebr p₁ p₂ h).hom ≫ θ'.hom ≫ (rebr q₁ q₂ h').hom) (h₁ : a.braids = p₁.braids) (h₂ : q₂.braids = b.braids) :
    rebrConj a b θ h₁ h₂ = rebrConj a b θ' (h₁.trans h) (h'.trans h₂) := by
  ext; simp only [rebrConj_hom, e, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]

/-- The same, with the bookkeeping on the level of isos. -/
theorem rebrConj_congr_of_iso {p₁ p₂ q₁ q₂ : Word s t} (θ : p₁.eval ≅ q₂.eval) (θ' : p₂.eval ≅ q₁.eval)
    (h : p₁.braids = p₂.braids) (h' : q₁.braids = q₂.braids) (e : θ = rebr p₁ p₂ h ≪≫ θ' ≪≫ rebr q₁ q₂ h')
    (h₁ : a.braids = p₁.braids) (h₂ : q₂.braids = b.braids) :
    rebrConj a b θ h₁ h₂ = rebrConj a b θ' (h₁.trans h) (h'.trans h₂) := by
  rw [e]; ext; simp only [rebrConj_hom, Iso.trans_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]

/-- The right hexagon `hexR`, typed on words. -/
abbrev hexW (X Y Z : Obj B) : (wHexRSrc X Y Z).eval ≅ (wHexRTgt X Y Z).eval := hexR X.eval Y.eval Z.eval

theorem braids_ctx {a m n b : Obj B} {pre pre' : Word a m} (w : Word m n) {post post' : Word n b}
    (hp : pre.braids = pre'.braids) (hq : post.braids = post'.braids) :
    (pre.comp (w.comp post)).braids = (pre'.comp (w.comp post')).braids := by
  have hp' : pre.braidsAux [] = pre'.braidsAux [] := hp
  have hq' : post.braidsAux [] = post'.braidsAux [] := hq
  show pre.braidsAux [] ++ (w.braidsAux [] ++ post.braidsAux []) = pre'.braidsAux [] ++ (w.braidsAux [] ++ post'.braidsAux [])
  rw [hp', hq']

theorem rebr_hom_whiskerRight_comp {s t r q : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) (v : Word t r)
    (u : Word r q) :
    (rebr w₁ w₂ h).hom ▷ (v.eval ≫ u.eval) = (rebr (w₁.comp (v.comp u)) (w₂.comp (v.comp u)) (braids_compR h _)).hom :=
  rebr_hom_whiskerRight w₁ w₂ h (v.comp u)

section Ctx

variable {a m n b : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) {x y : Word a b}

/-- The bookkeeping of a context change is the whiskered bookkeeping of its two parts. -/
theorem rebr_ctx_hom (w : Word m n) {pre pre' : Word a m} {post post' : Word n b} (hp : pre.braids = pre'.braids)
    (hq : post.braids = post'.braids) (h : (pre.comp (w.comp post)).braids = (pre'.comp (w.comp post')).braids) :
    (rebr (pre.comp (w.comp post)) (pre'.comp (w.comp post')) h).hom =
      (rebr pre pre' hp).hom ▷ (w.eval ≫ post.eval) ≫ pre'.eval ◁ (w.eval ◁ (rebr post post' hq).hom) := by
  rw [← rebr_hom_trans _ (pre'.comp (w.comp post)) _ (braids_compR hp _) (braids_compL pre' (braids_compL w hq)),
    rebr_compR pre pre' (w.comp post) hp, rebr_compL pre' (w.comp post) (w.comp post') (braids_compL w hq),
    rebr_compL w post post' hq]
  rfl

/-- The bookkeeping of a context change, the other way round. -/
theorem rebr_ctx_hom' (w : Word m n) {pre pre' : Word a m} {post post' : Word n b} (hp : pre.braids = pre'.braids)
    (hq : post.braids = post'.braids) (h : (pre'.comp (w.comp post')).braids = (pre.comp (w.comp post)).braids) :
    (rebr (pre'.comp (w.comp post')) (pre.comp (w.comp post)) h).hom =
      pre'.eval ◁ (w.eval ◁ (rebr post' post hq.symm).hom) ≫ (rebr pre' pre hp.symm).hom ▷ (w.eval ≫ post.eval) := by
  rw [← rebr_hom_trans _ (pre'.comp (w.comp post)) _ (braids_compL pre' (braids_compL w hq.symm)) (braids_compR hp.symm _),
    rebr_compR pre' pre (w.comp post) hp.symm, rebr_compL pre' (w.comp post') (w.comp post) (braids_compL w hq.symm),
    rebr_compL w post' post hq.symm]
  rfl

/-- (C1) The context of an atom may be replaced by a context with the same braids. -/
theorem rebrConj_ctx (pre pre' : Word a m) (post post' : Word n b) (hp : pre.braids = pre'.braids)
    (hq : post.braids = post'.braids) (h₁ : x.braids = (pre.comp (ws.comp post)).braids)
    (h₂ : (pre.comp (wt.comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre η post) h₁ h₂ =
      rebrConj x y (ctxIso pre' η post') (h₁.trans (braids_ctx ws hp hq)) ((braids_ctx wt hp hq).symm.trans h₂) := by
  refine rebrConj_congr_of_hom _ _ (braids_ctx ws hp hq) (braids_ctx wt hp hq).symm ?_ h₁ h₂
  show (whiskerLeftIso pre.eval (whiskerRightIso η post.eval)).hom = _
  rw [rebr_ctx_hom ws hp hq, rebr_ctx_hom' wt hp hq, ctx_conj η pre pre' post post' hp hq]
  dsimp only [ctxIso, Word.eval]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, rebr_inv]

theorem braids_nest {a₂ m₂ n₂ b₂ : Obj B} (a₁ : Word a a₂) (b₁ : Word a₂ m₂) (w : Word m₂ n₂) (c₁ : Word n₂ b₂)
    (d₁ : Word b₂ b) :
    (a₁.comp ((b₁.comp (w.comp c₁)).comp d₁)).braids = ((a₁.comp b₁).comp (w.comp (c₁.comp d₁))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

/-- (C2) A context inside a context is the composite context. -/
theorem rebrConj_ctx_nest {a₂ b₂ : Obj B} (a₁ : Word a a₂) (b₁ : Word a₂ m) (c₁ : Word n b₂) (d₁ : Word b₂ b)
    (h₁ : x.braids = (a₁.comp ((b₁.comp (ws.comp c₁)).comp d₁)).braids)
    (h₂ : (a₁.comp ((b₁.comp (wt.comp c₁)).comp d₁)).braids = y.braids) :
    rebrConj x y (ctxIso a₁ (ctxIso b₁ η c₁) d₁) h₁ h₂ =
      rebrConj x y (ctxIso (a₁.comp b₁) η (c₁.comp d₁)) (h₁.trans (braids_nest a₁ b₁ ws c₁ d₁))
        ((braids_nest a₁ b₁ wt c₁ d₁).symm.trans h₂) := by
  refine rebrConj_congr_of_hom _ _ (braids_nest a₁ b₁ ws c₁ d₁) (braids_nest a₁ b₁ wt c₁ d₁).symm ?_ h₁ h₂
  rw [rebr_eq_cell (Cell.trans (Cell.compL a₁ (Cell.compAssoc b₁ (ws.comp c₁) d₁))
      (Cell.trans (Cell.compL a₁ (Cell.compL b₁ (Cell.compAssoc ws c₁ d₁))) (Cell.symm (Cell.compAssoc a₁ b₁ _)))),
    rebr_eq_cell (Cell.symm (Cell.trans (Cell.compL a₁ (Cell.compAssoc b₁ (wt.comp c₁) d₁))
      (Cell.trans (Cell.compL a₁ (Cell.compL b₁ (Cell.compAssoc wt c₁ d₁))) (Cell.symm (Cell.compAssoc a₁ b₁ _)))))]
  simp only [Cell.eval, ctxIso, Word.eval, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc]
  bicategory

theorem braids_wl_ctx {a₂ : Obj B} (a₁ : Word a a₂) (b₁ : Word a₂ m) (w : Word m n) (c₁ : Word n b) :
    (a₁.comp (b₁.comp (w.comp c₁))).braids = ((a₁.comp b₁).comp (w.comp c₁)).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

theorem braids_ctx_wr {b₂ : Obj B} (a₁ : Word a m) (w : Word m n) (c₁ : Word n b₂) (d₁ : Word b₂ b) :
    ((a₁.comp (w.comp c₁)).comp d₁).braids = (a₁.comp (w.comp (c₁.comp d₁))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]

theorem braids_wl_pad (a₁ : Word a m) (w : Word m n) : (a₁.comp w).braids = (a₁.comp (w.comp (Word.id n))).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_nil]

theorem braids_wr_pad (w : Word m n) (d₁ : Word n b) : (w.comp d₁).braids = ((Word.id m).comp (w.comp d₁)).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append]

/-- (C2') A context under a left whiskering. -/
theorem rebrConj_wl_ctx {a₂ : Obj B} (a₁ : Word a a₂) (b₁ : Word a₂ m) (c₁ : Word n b)
    (h₁ : x.braids = (a₁.comp (b₁.comp (ws.comp c₁))).braids) (h₂ : (a₁.comp (b₁.comp (wt.comp c₁))).braids = y.braids) :
    rebrConj x y (wlIso a₁ (ctxIso b₁ η c₁)) h₁ h₂ =
      rebrConj x y (ctxIso (a₁.comp b₁) η c₁) (h₁.trans (braids_wl_ctx a₁ b₁ ws c₁)) ((braids_wl_ctx a₁ b₁ wt c₁).symm.trans h₂) := by
  refine rebrConj_congr_of_hom _ _ (braids_wl_ctx a₁ b₁ ws c₁) (braids_wl_ctx a₁ b₁ wt c₁).symm ?_ h₁ h₂
  rw [rebr_eq_cell (Cell.symm (Cell.compAssoc a₁ b₁ (ws.comp c₁))), rebr_eq_cell (Cell.compAssoc a₁ b₁ (wt.comp c₁))]
  dsimp only [Cell.eval, ctxIso, wlIso, Word.eval]
  simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- (C2'') A context under a right whiskering. -/
theorem rebrConj_ctx_wr {b₂ : Obj B} (a₁ : Word a m) (c₁ : Word n b₂) (d₁ : Word b₂ b)
    (h₁ : x.braids = ((a₁.comp (ws.comp c₁)).comp d₁).braids) (h₂ : ((a₁.comp (wt.comp c₁)).comp d₁).braids = y.braids) :
    rebrConj x y (wrIso (ctxIso a₁ η c₁) d₁) h₁ h₂ =
      rebrConj x y (ctxIso a₁ η (c₁.comp d₁)) (h₁.trans (braids_ctx_wr a₁ ws c₁ d₁)) ((braids_ctx_wr a₁ wt c₁ d₁).symm.trans h₂) := by
  refine rebrConj_congr_of_hom _ _ (braids_ctx_wr a₁ ws c₁ d₁) (braids_ctx_wr a₁ wt c₁ d₁).symm ?_ h₁ h₂
  rw [rebr_eq_cell (Cell.trans (Cell.compAssoc a₁ (ws.comp c₁) d₁) (Cell.compL a₁ (Cell.compAssoc ws c₁ d₁))),
    rebr_eq_cell (Cell.symm (Cell.trans (Cell.compAssoc a₁ (wt.comp c₁) d₁) (Cell.compL a₁ (Cell.compAssoc wt c₁ d₁))))]
  dsimp only [Cell.eval, ctxIso, wrIso, Word.eval]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    Category.assoc]
  bicategory

/-- (C3) A left whiskering is a context with the empty word after. -/
theorem rebrConj_wl_pad (a₁ : Word a m) {x y : Word a n} (h₁ : x.braids = (a₁.comp ws).braids)
    (h₂ : (a₁.comp wt).braids = y.braids) :
    rebrConj x y (wlIso a₁ η) h₁ h₂ =
      rebrConj x y (w₁ := a₁.comp (ws.comp (Word.id n))) (w₂ := a₁.comp (wt.comp (Word.id n))) (ctxIso a₁ η (Word.id n))
        (h₁.trans (braids_wl_pad a₁ ws)) ((braids_wl_pad a₁ wt).symm.trans h₂) := by
  refine rebrConj_congr_of_hom _ _ (braids_wl_pad a₁ ws) (braids_wl_pad a₁ wt).symm ?_ h₁ h₂
  rw [rebr_eq_cell (Cell.compL a₁ (Cell.symm (Cell.compId ws))), rebr_eq_cell (Cell.compL a₁ (Cell.compId wt))]
  dsimp only [Cell.eval, ctxIso, wlIso, Word.eval]
  simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- (C3') A right whiskering is a context with the empty word before. -/
theorem rebrConj_wr_pad (d₁ : Word n b) {x y : Word m b} (h₁ : x.braids = (ws.comp d₁).braids)
    (h₂ : (wt.comp d₁).braids = y.braids) :
    rebrConj x y (wrIso η d₁) h₁ h₂ =
      rebrConj x y (w₁ := (Word.id m).comp (ws.comp d₁)) (w₂ := (Word.id m).comp (wt.comp d₁)) (ctxIso (Word.id m) η d₁)
        (h₁.trans (braids_wr_pad ws d₁)) ((braids_wr_pad wt d₁).symm.trans h₂) := by
  refine rebrConj_congr_of_hom _ _ (braids_wr_pad ws d₁) (braids_wr_pad wt d₁).symm ?_ h₁ h₂
  rw [rebr_eq_cell (Cell.symm (Cell.idComp (ws.comp d₁))), rebr_eq_cell (Cell.idComp (wt.comp d₁))]
  dsimp only [Cell.eval, ctxIso, wrIso, Word.eval]
  simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

theorem braids_bare_pad (w : Word m n) : w.braids = ((Word.id m).comp (w.comp (Word.id n))).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]

/-- (C3'') A bare atom is a context with empty words on both sides. -/
theorem rebrConj_bare_pad {x y : Word m n} (h₁ : x.braids = ws.braids) (h₂ : wt.braids = y.braids) :
    rebrConj x y η h₁ h₂ =
      rebrConj x y (ctxIso (Word.id m) η (Word.id n)) (h₁.trans (braids_bare_pad ws)) ((braids_bare_pad wt).symm.trans h₂) := by
  refine rebrConj_congr_of_hom _ _ (braids_bare_pad ws) (braids_bare_pad wt).symm ?_ h₁ h₂
  rw [rebr_eq_cell (Cell.trans (Cell.symm (Cell.compId ws)) (Cell.symm (Cell.idComp (ws.comp (Word.id n))))),
    rebr_eq_cell (Cell.trans (Cell.idComp (wt.comp (Word.id n))) (Cell.compId wt))]
  dsimp only [Cell.eval, ctxIso, Word.eval]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

theorem braids_tl_ctx (P : Obj B) (pre : Word a m) (w : Word m n) (post : Word n b) :
    (Word.whiskerL P (pre.comp (w.comp post))).braids =
      ((Word.whiskerL P pre).comp ((Word.whiskerL P w).comp (Word.whiskerL P post))).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append]

/-- (C4) `U_P ⊗ _` of an atom in a context is the atom `U_P ⊗ η` in the tensored context. -/
theorem rebrConj_tlW_ctx (P : Obj B) (pre : Word a m) (post : Word n b) {x y : Word (P.tensor a) (P.tensor b)}
    (h₁ : x.braids = (Word.whiskerL P (pre.comp (ws.comp post))).braids)
    (h₂ : (Word.whiskerL P (pre.comp (wt.comp post))).braids = y.braids) :
    rebrConj x y (tlW P (ctxIso pre η post)) h₁ h₂ =
      rebrConj x y (ctxIso (Word.whiskerL P pre) (tlW P η) (Word.whiskerL P post)) (h₁.trans (braids_tl_ctx P pre ws post))
        ((braids_tl_ctx P pre wt post).symm.trans h₂) := by
  refine rebrConj_congr_of_iso _ _ (braids_tl_ctx P pre ws post) (braids_tl_ctx P pre wt post).symm ?_ h₁ h₂
  rw [← rebr_symm _ _ (braids_tl_ctx P pre ws post).symm, ← tensorLeftComp₃_eq_rebr P pre ws post,
    ← tensorLeftComp₃_eq_rebr P pre wt post]
  exact tlIso_ctx P η pre post

theorem braids_tr_ctx (pre : Word a m) (w : Word m n) (post : Word n b) (Q : Obj B) :
    (Word.whiskerR (pre.comp (w.comp post)) Q).braids =
      ((Word.whiskerR pre Q).comp ((Word.whiskerR w Q).comp (Word.whiskerR post Q))).braids := by
  simp only [Word.braids, Word.braidsAux]

/-- (C4') `_ ⊗ U_Q` of an atom in a context is the atom `η ⊗ U_Q` in the tensored context. -/
theorem rebrConj_trW_ctx (pre : Word a m) (post : Word n b) (Q : Obj B) {x y : Word (a.tensor Q) (b.tensor Q)}
    (h₁ : x.braids = (Word.whiskerR (pre.comp (ws.comp post)) Q).braids)
    (h₂ : (Word.whiskerR (pre.comp (wt.comp post)) Q).braids = y.braids) :
    rebrConj x y (trW (ctxIso pre η post) Q) h₁ h₂ =
      rebrConj x y (ctxIso (Word.whiskerR pre Q) (trW η Q) (Word.whiskerR post Q)) (h₁.trans (braids_tr_ctx pre ws post Q))
        ((braids_tr_ctx pre wt post Q).symm.trans h₂) := by
  refine rebrConj_congr_of_iso _ _ (braids_tr_ctx pre ws post Q) (braids_tr_ctx pre wt post Q).symm ?_ h₁ h₂
  rw [← rebr_symm _ _ (braids_tr_ctx pre ws post Q).symm, ← tensorRightComp₃_eq_rebr pre ws post Q,
    ← tensorRightComp₃_eq_rebr pre wt post Q]
  exact trIso_ctx η pre post Q

/-- (C5) A transported cell in a context is the transport of the cell in the context. -/
theorem ctxIso_rebrConj (pre : Word a m) {a' b' : Word m n} (θ : ws.eval ≅ wt.eval) (h₁ : a'.braids = ws.braids)
    (h₂ : wt.braids = b'.braids) (post : Word n b) :
    ctxIso pre (rebrConj a' b' θ h₁ h₂) post =
      rebrConj (pre.comp (a'.comp post)) (pre.comp (b'.comp post)) (ctxIso pre θ post)
        (braids_compL pre (braids_compR h₁ post)) (braids_compL pre (braids_compR h₂ post)) := by
  rw [rebrConj, rebrConj, rebr_compL pre (a'.comp post) (ws.comp post) (braids_compR h₁ post),
    rebr_compR a' ws post h₁, rebr_compL pre (wt.comp post) (b'.comp post) (braids_compR h₂ post), rebr_compR wt b' post h₂]
  ext; dsimp only [ctxIso, Word.eval]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight]

/-- (C6) `symm` passes into a context and into a tensoring. -/
theorem ctxIso_symm (pre : Word a m) (post : Word n b) : (ctxIso pre η post).symm = ctxIso pre η.symm post := Iso.ext rfl

theorem tlW_symm (P : Obj B) : (tlW P η).symm = tlW P η.symm := Iso.ext rfl

theorem trW_symm (Q : Obj B) : (trW η Q).symm = trW η.symm Q := Iso.ext rfl

/-- (C4, iso level) `U_P ⊗ (η in context)` is the atom `U_P ⊗ η` in the tensored context, framed by the tensorators. -/
theorem tlW_ctx_eq (P : Obj B) (pre : Word a m) (post : Word n b) :
    tlW P (ctxIso pre η post) =
      rebrConj (Word.whiskerL P (pre.comp (ws.comp post))) (Word.whiskerL P (pre.comp (wt.comp post)))
        (ctxIso (Word.whiskerL P pre) (tlW P η) (Word.whiskerL P post)) (braids_tl_ctx P pre ws post)
        (braids_tl_ctx P pre wt post).symm := by
  rw [rebrConj, ← rebr_symm _ _ (braids_tl_ctx P pre ws post).symm, ← tensorLeftComp₃_eq_rebr P pre ws post,
    ← tensorLeftComp₃_eq_rebr P pre wt post]
  exact tlIso_ctx P η pre post

/-- (C4', iso level) `(η in context) ⊗ U_Q` is the atom `η ⊗ U_Q` in the tensored context, framed by the tensorators. -/
theorem trW_ctx_eq (pre : Word a m) (post : Word n b) (Q : Obj B) :
    trW (ctxIso pre η post) Q =
      rebrConj (Word.whiskerR (pre.comp (ws.comp post)) Q) (Word.whiskerR (pre.comp (wt.comp post)) Q)
        (ctxIso (Word.whiskerR pre Q) (trW η Q) (Word.whiskerR post Q)) (braids_tr_ctx pre ws post Q)
        (braids_tr_ctx pre wt post Q).symm := by
  rw [rebrConj, ← rebr_symm _ _ (braids_tr_ctx pre ws post Q).symm, ← tensorRightComp₃_eq_rebr pre ws post Q,
    ← tensorRightComp₃_eq_rebr pre wt post Q]
  exact trIso_ctx η pre post Q

/-- The word between two transported cells is immaterial. -/
theorem rebrConj_trans_rebrConj_mid {s t : Obj B} {a b b' c : Word s t} {w₁ w₂ v₁ v₂ : Word s t} (η : w₁.eval ≅ w₂.eval)
    (θ : v₁.eval ≅ v₂.eval) (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) (h₁' : b.braids = v₁.braids)
    (h₂' : v₂.braids = c.braids) (k₂ : w₂.braids = b'.braids) (k₁' : b'.braids = v₁.braids) :
    rebrConj a b η h₁ h₂ ≪≫ rebrConj b c θ h₁' h₂' = rebrConj a b' η h₁ k₂ ≪≫ rebrConj b' c θ k₁' h₂' := by
  ext; simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]

end Ctx

/-! The whiskering lemmas of `rebrConj`, stated on the word-typed cells. -/

theorem rebrConj_wlIso {s t r : Obj B} {a b w₁ w₂ : Word s t} (u : Word r s) (η : w₁.eval ≅ w₂.eval)
    (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) :
    wlIso u (rebrConj a b η h₁ h₂) = rebrConj (u.comp a) (u.comp b) (wlIso u η) (braids_compL u h₁) (braids_compL u h₂) :=
  rebrConj_whiskerLeft u η h₁ h₂

theorem rebrConj_wrIso {s t r : Obj B} {a b w₁ w₂ : Word s t} (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids)
    (h₂ : w₂.braids = b.braids) (u : Word t r) :
    wrIso (rebrConj a b η h₁ h₂) u = rebrConj (a.comp u) (b.comp u) (wrIso η u) (braids_compR h₁ u) (braids_compR h₂ u) :=
  rebrConj_whiskerRight η h₁ h₂ u

theorem rebrConj_tlW {s t : Obj B} {a b w₁ w₂ : Word s t} (P : Obj B) (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids)
    (h₂ : w₂.braids = b.braids) :
    tlW P (rebrConj a b η h₁ h₂) =
      rebrConj (Word.whiskerL P a) (Word.whiskerL P b) (tlW P η) (braids_whiskerL P h₁) (braids_whiskerL P h₂) :=
  rebrConj_tlIso P η h₁ h₂

theorem rebrConj_trW {s t : Obj B} {a b w₁ w₂ : Word s t} (η : w₁.eval ≅ w₂.eval) (h₁ : a.braids = w₁.braids)
    (h₂ : w₂.braids = b.braids) (Q : Obj B) :
    trW (rebrConj a b η h₁ h₂) Q =
      rebrConj (Word.whiskerR a Q) (Word.whiskerR b Q) (trW η Q) (braids_whiskerR h₁ Q) (braids_whiskerR h₂ Q) :=
  rebrConj_trIso η h₁ h₂ Q

/-- Left whiskering distributes over composition, typed on words. -/
theorem wlIso_trans {s t r : Obj B} {w₁ w₂ w₃ : Word s t} (u : Word r s) (α : w₁.eval ≅ w₂.eval) (β : w₂.eval ≅ w₃.eval) :
    wlIso u (α ≪≫ β) = wlIso u α ≪≫ wlIso u β :=
  Iso.ext (whiskerLeft_comp _ _ _)

/-- (C1) with the new context explicit and the old one implicit, for `rw`. -/
theorem rebrConj_ctx' {a m n b : Obj B} {ws wt : Word m n} (η : ws.eval ≅ wt.eval) {x y : Word a b} {pre : Word a m}
    {post : Word n b} (pre' : Word a m) (post' : Word n b) (hp : pre.braids = pre'.braids) (hq : post.braids = post'.braids)
    (h₁ : x.braids = (pre.comp (ws.comp post)).braids) (h₂ : (pre.comp (wt.comp post)).braids = y.braids) :
    rebrConj x y (ctxIso pre η post) h₁ h₂ =
      rebrConj x y (ctxIso pre' η post') (h₁.trans (braids_ctx ws hp hq)) ((braids_ctx wt hp hq).symm.trans h₂) :=
  rebrConj_ctx η pre pre' post post' hp hq h₁ h₂

/-- A transported threefold composite of transported cells. -/
theorem rebrConj_trans₃ {s t : Obj B} {a b a₁ b₁ c₁ d₁ u₁ u₂ v₁ v₂ x₁ x₂ : Word s t} (X : u₁.eval ≅ u₂.eval)
    (Y : v₁.eval ≅ v₂.eval) (W : x₁.eval ≅ x₂.eval) (k₁ : a₁.braids = u₁.braids) (k₂ : u₂.braids = b₁.braids)
    (l₁ : b₁.braids = v₁.braids) (l₂ : v₂.braids = c₁.braids) (m₁ : c₁.braids = x₁.braids) (m₂ : x₂.braids = d₁.braids)
    (h₁ : a.braids = a₁.braids) (h₂ : d₁.braids = b.braids) :
    rebrConj a b (rebrConj a₁ b₁ X k₁ k₂ ≪≫ rebrConj b₁ c₁ Y l₁ l₂ ≪≫ rebrConj c₁ d₁ W m₁ m₂) h₁ h₂ =
      rebrConj a b₁ X (h₁.trans k₁) k₂ ≪≫ rebrConj b₁ c₁ Y l₁ l₂ ≪≫ rebrConj c₁ b W m₁ (m₂.trans h₂) := by
  ext; simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]

/-- A transported cell is the transport of the cell transported anywhere else. -/
theorem rebrConj_eq_rebrConj_rebrConj {s t : Obj B} {x y w₁ w₂ : Word s t} (η : w₁.eval ≅ w₂.eval) (a b : Word s t)
    (h₁ : a.braids = w₁.braids) (h₂ : w₂.braids = b.braids) (k₁ : x.braids = w₁.braids) (k₂ : w₂.braids = y.braids) :
    rebrConj x y η k₁ k₂ = rebrConj x y (rebrConj a b η h₁ h₂) (k₁.trans h₁.symm) (h₂.symm.trans k₂) :=
  (rebrConj_conj η h₁ h₂ _ _).symm

section ShuffleWords

variable (X Y Z W : Obj B)

/-! The factors of the two sides, named as in the docstring of `shuffle_1_3` (left side `L`, right side `R`). -/

abbrev sPreL := Word.assoc (X.tensor Y) Z W
abbrev sD := Word.whiskerL Y (Word.assoc Z W X)
abbrev sA := Word.whiskerR (Word.braid X Y) (Z.tensor W)
abbrev sBl := Word.assoc Y X (Z.tensor W)
abbrev sC := Word.whiskerL Y (Word.braid X (Z.tensor W))
abbrev sE := Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) W
abbrev sF := Word.assoc (Y.tensor X) Z W
abbrev sG := Word.whiskerR (Word.assoc Y X Z) W
abbrev sH := Word.assoc Y (X.tensor Z) W
abbrev sK := Word.whiskerL Y (Word.assoc X Z W)
abbrev sA₀ := Word.whiskerR (Word.assoc X Y Z) W
abbrev sA₁ := Word.assoc X (Y.tensor Z) W
abbrev sBx := Word.braid X ((Y.tensor Z).tensor W)
abbrev sA₂ := Word.assoc (Y.tensor Z) W X
abbrev sA₃ := Word.assoc Y Z (W.tensor X)
abbrev sB₁ := Word.whiskerR (Word.braid X (Y.tensor Z)) W
abbrev sA₄ := Word.assoc (Y.tensor Z) X W
abbrev sC₁ := Word.whiskerL (Y.tensor Z) (Word.braid X W)
abbrev sA₅ := Word.assoc Y Z (X.tensor W)
abbrev sC₂ := Word.whiskerL Y (Word.whiskerL Z (Word.braid X W))
abbrev sA₆ := Word.whiskerR (Word.assoc Y Z X) W
abbrev sA₇ := Word.assoc Y (Z.tensor X) W
abbrev sA₈ := Word.whiskerL Y (Word.assoc Z X W)
abbrev sK' := Word.whiskerR (Word.whiskerL Y (Word.braid X Z)) W
abbrev sC₃ := Word.whiskerL Y (Word.whiskerR (Word.braid X Z) W)

/-- `Q`, the target word of axiom (1,3). -/
abbrev wQ : Word (((X.tensor Y).tensor Z).tensor W) (Y.tensor (Z.tensor (W.tensor X))) :=
  (sE X Y Z W).comp ((sG X Y Z W).comp ((sH X Y Z W).comp ((sK X Y Z W).comp ((sC X Y Z W).comp (sD X Y Z W)))))

/-- The word after the left hexagon. -/
abbrev wLhex' := (sPreL X Y Z W).comp ((wHexRTgt X Y (Z.tensor W)).comp (sD X Y Z W))

/-- The words around the right hexagons `R1`, `R4`, `R6`. -/
abbrev wR1s := (sA₀ X Y Z W).comp ((wHexRSrc X (Y.tensor Z) W).comp (sA₃ X Y Z W))
abbrev wM₁ := (sA₀ X Y Z W).comp ((wHexRTgt X (Y.tensor Z) W).comp (sA₃ X Y Z W))
abbrev sP₄ := (sA₇ X Y Z W).comp ((sA₈ X Y Z W).comp (sC₂ X Y Z W))
abbrev wR4s := (Word.id (((X.tensor Y).tensor Z).tensor W)).comp ((Word.whiskerR (wHexRSrc X Y Z) W).comp (sP₄ X Y Z W))
abbrev wR4t := (Word.id (((X.tensor Y).tensor Z).tensor W)).comp ((Word.whiskerR (wHexRTgt X Y Z) W).comp (sP₄ X Y Z W))
abbrev sPre₆ := (sE X Y Z W).comp ((sG X Y Z W).comp (sH X Y Z W))
abbrev wM₂ := (sPre₆ X Y Z W).comp ((Word.whiskerL Y (wHexRTgt X Z W)).comp (Word.id (Y.tensor (Z.tensor (W.tensor X)))))
abbrev wR6t := (sPre₆ X Y Z W).comp ((Word.whiskerL Y (wHexRSrc X Z W)).comp (Word.id (Y.tensor (Z.tensor (W.tensor X)))))

/-! The bookkeeping stretches of the two sides as formal cells (`cL₀ : Cell wP wLhex` is in HexNormal). -/

/-- Left, after the hexagon: `L5` (`tensorIdRight⁻¹`, `assocNat⁻¹` at `(b_{X,Y}, U_Z, U_W)`), `L6` (`π⁻¹_{Y,X,Z,W}`). -/
def cL₁ : Cell (wLhex' X Y Z W) (wQ X Y Z W) :=
  .trans (.compL (sPreL X Y Z W) (.compAssoc (sA X Y Z W) ((sBl X Y Z W).comp (sC X Y Z W)) (sD X Y Z W)))
  (.trans (.compL (sPreL X Y Z W) (.compL (sA X Y Z W) (.compAssoc (sBl X Y Z W) (sC X Y Z W) (sD X Y Z W))))
  (.trans (.symm (.compAssoc (sPreL X Y Z W) (sA X Y Z W) ((sBl X Y Z W).comp ((sC X Y Z W).comp (sD X Y Z W)))))
  (.trans (.compR (.symm (.assocNatL (Word.braid X Y) Z W)) ((sBl X Y Z W).comp ((sC X Y Z W).comp (sD X Y Z W))))
  (.trans (.compAssoc (sE X Y Z W) (sF X Y Z W) ((sBl X Y Z W).comp ((sC X Y Z W).comp (sD X Y Z W))))
  (.trans (.compL (sE X Y Z W) (.symm (.compAssoc (sF X Y Z W) (sBl X Y Z W) ((sC X Y Z W).comp (sD X Y Z W)))))
  (.trans (.compL (sE X Y Z W) (.compR (.symm (.pentagon Y X Z W)) ((sC X Y Z W).comp (sD X Y Z W))))
  (.trans (.compL (sE X Y Z W) (.compAssoc (sG X Y Z W) ((sH X Y Z W).comp (sK X Y Z W)) ((sC X Y Z W).comp (sD X Y Z W))))
  (.compL (sE X Y Z W) (.compL (sG X Y Z W) (.compAssoc (sH X Y Z W) (sK X Y Z W) ((sC X Y Z W).comp (sD X Y Z W))))))))))))

/-- Right, before `R1`: associators only. -/
def cR₀ : Cell (wP X Y Z W) (wR1s X Y Z W) :=
  .compL (sA₀ X Y Z W) (.trans (.compL (sA₁ X Y Z W) (.symm (.compAssoc (sBx X Y Z W) (sA₂ X Y Z W) (sA₃ X Y Z W)))) (.symm (.compAssoc (sA₁ X Y Z W) ((sBx X Y Z W).comp (sA₂ X Y Z W)) (sA₃ X Y Z W))))

/-- Right, between `R1` and `R4`: `R2` (`tensorIdLeft⁻¹`, `assocNat` at `(U_Y, U_Z, b_{X,W})`), `R3` (`π⁻¹_{Y,Z,X,W}`), the
tensorator `tensorRightComp₃` of `R4`. -/
def cR₁ : Cell (wM₁ X Y Z W) (wR4s X Y Z W) :=
  .trans (.compL (sA₀ X Y Z W) (.compAssoc (sB₁ X Y Z W) ((sA₄ X Y Z W).comp (sC₁ X Y Z W)) (sA₃ X Y Z W)))
  (.trans (.compL (sA₀ X Y Z W) (.compL (sB₁ X Y Z W) (.compAssoc (sA₄ X Y Z W) (sC₁ X Y Z W) (sA₃ X Y Z W))))
  (.trans (.compL (sA₀ X Y Z W) (.compL (sB₁ X Y Z W) (.compL (sA₄ X Y Z W) (.assocNatR Y Z (Word.braid X W)))))
  (.trans (.compL (sA₀ X Y Z W) (.compL (sB₁ X Y Z W) (.symm (.compAssoc (sA₄ X Y Z W) (sA₅ X Y Z W) (sC₂ X Y Z W)))))
  (.trans (.compL (sA₀ X Y Z W) (.compL (sB₁ X Y Z W) (.compR (.symm (.pentagon Y Z X W)) (sC₂ X Y Z W))))
  (.trans (.compL (sA₀ X Y Z W) (.compL (sB₁ X Y Z W) (.compAssoc (sA₆ X Y Z W) ((sA₇ X Y Z W).comp (sA₈ X Y Z W)) (sC₂ X Y Z W))))
  (.trans (.compL (sA₀ X Y Z W) (.compL (sB₁ X Y Z W) (.compL (sA₆ X Y Z W) (.compAssoc (sA₇ X Y Z W) (sA₈ X Y Z W) (sC₂ X Y Z W)))))
  (.trans (.compL (sA₀ X Y Z W) (.symm (.compAssoc (sB₁ X Y Z W) (sA₆ X Y Z W) (sP₄ X Y Z W))))
  (.trans (.symm (.compAssoc (sA₀ X Y Z W) ((sB₁ X Y Z W).comp (sA₆ X Y Z W)) (sP₄ X Y Z W)))
  (.trans (.compR (.trans (.compL (Word.whiskerR (Word.assoc X Y Z) W) (.whiskerRComp (Word.braid X (Y.tensor Z)) (Word.assoc Y Z X) W)) (.whiskerRComp (Word.assoc X Y Z) ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X)) W)) (sP₄ X Y Z W))
  (.symm (.idComp _)))))))))))

/-- Right, between `R4` and `R6`: the tensorator of `R4` back, `R5` (`assocNat` at `(U_Y, b_{X,Z}, U_W)`), the tensorator
`tensorLeftComp₃` of `R6`. -/
def cR₂ : Cell (wR4t X Y Z W) (wM₂ X Y Z W) :=
  .trans (.idComp _)
  (.trans (.compR (.symm (.trans (.compL (Word.whiskerR (Word.whiskerR (Word.braid X Y) Z) W) (.whiskerRComp (Word.assoc Y X Z) (Word.whiskerL Y (Word.braid X Z)) W)) (.whiskerRComp (Word.whiskerR (Word.braid X Y) Z) ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z))) W))) (sP₄ X Y Z W))
  (.trans (.compAssoc (sE X Y Z W) ((sG X Y Z W).comp (sK' X Y Z W)) (sP₄ X Y Z W))
  (.trans (.compL (sE X Y Z W) (.compAssoc (sG X Y Z W) (sK' X Y Z W) (sP₄ X Y Z W)))
  (.trans (.compL (sE X Y Z W) (.compL (sG X Y Z W) (.symm (.compAssoc (sK' X Y Z W) (sA₇ X Y Z W) ((sA₈ X Y Z W).comp (sC₂ X Y Z W))))))
  (.trans (.compL (sE X Y Z W) (.compL (sG X Y Z W) (.compR (.assocNatM Y (Word.braid X Z) W) ((sA₈ X Y Z W).comp (sC₂ X Y Z W)))))
  (.trans (.compL (sE X Y Z W) (.compL (sG X Y Z W) (.compAssoc (sH X Y Z W) (sC₃ X Y Z W) ((sA₈ X Y Z W).comp (sC₂ X Y Z W)))))
  (.trans (.compL (sE X Y Z W) (.compL (sG X Y Z W) (.compL (sH X Y Z W) (.trans (.compL (Word.whiskerL Y (Word.whiskerR (Word.braid X Z) W)) (.whiskerLComp Y (Word.assoc Z X W) (Word.whiskerL Z (Word.braid X W)))) (.whiskerLComp Y (Word.whiskerR (Word.braid X Z) W) ((Word.assoc Z X W).comp (Word.whiskerL Z (Word.braid X W))))))))
  (.trans (.compL (sE X Y Z W) (.compL (sG X Y Z W) (.compL (sH X Y Z W) (.symm (.compId _)))))
  (.trans (.compL (sE X Y Z W) (.symm (.compAssoc (sG X Y Z W) (sH X Y Z W) _)))
  (.symm (.compAssoc (sE X Y Z W) ((sG X Y Z W).comp (sH X Y Z W)) _)))))))))))

/-- Right, after `R6`: the tensorator of `R6` back. -/
def cR₃ : Cell (wR6t X Y Z W) (wQ X Y Z W) :=
  .trans (.compAssoc (sE X Y Z W) ((sG X Y Z W).comp (sH X Y Z W)) _)
  (.trans (.compL (sE X Y Z W) (.compAssoc (sG X Y Z W) (sH X Y Z W) _))
  (.trans (.compL (sE X Y Z W) (.compL (sG X Y Z W) (.compL (sH X Y Z W) (.compId _))))
  (.compL (sE X Y Z W) (.compL (sG X Y Z W) (.compL (sH X Y Z W) (.symm (.trans (.compL (Word.whiskerL Y (Word.assoc X Z W)) (.whiskerLComp Y (Word.braid X (Z.tensor W)) (Word.assoc Z W X))) (.whiskerLComp Y (Word.assoc X Z W) ((Word.braid X (Z.tensor W)).comp (Word.assoc Z W X))))))))))

/-- Braid positions of two words that differ by bookkeeping, with the strands of compound objects unfolded. -/
macro "braids_eq" : tactic =>
  `(tactic| simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil])

/-- **Axiom (1,3) in the transport vocabulary.** The left side is the hexagon `hexR X Y (Z ⊗ W)` in its context; the right
side is `hexR X (Y ⊗ Z) W`, then `hexR X Y Z ⊗ U_W`, then `(U_Y ⊗ hexR X Z W)⁻¹`, each in its context; all bookkeeping of
`shuffle_1_3` (pentagonators, `braidNat` at an associator, the unit constraints with `assocNat`, the tensorators) is
`rebr`. -/
theorem shuffle_rebrConj (X Y Z W : Obj B) :
    rebrConj (wP X Y Z W) (wQ X Y Z W) (ctxIso (sPreL X Y Z W) (hexW X Y (Z.tensor W)) (sD X Y Z W)) (by braids_eq) (by braids_eq) =
      rebrConj (wP X Y Z W) (wM₁ X Y Z W) (ctxIso (sA₀ X Y Z W) (hexW X (Y.tensor Z) W) (sA₃ X Y Z W)) (by braids_eq) (by braids_eq) ≪≫
      rebrConj (wM₁ X Y Z W) (wM₂ X Y Z W) (ctxIso (Word.id _) (trW (hexW X Y Z) W) (sP₄ X Y Z W)) (by braids_eq) (by braids_eq) ≪≫
      rebrConj (wM₂ X Y Z W) (wQ X Y Z W) (ctxIso (sPre₆ X Y Z W) (tlW Y (hexW X Z W)).symm (Word.id _)) (by braids_eq) (by braids_eq) := by
  dsimp only [rebrConj]
  rw [rebr_eq_cell (cL₀ X Y Z W), rebr_eq_cell (cL₁ X Y Z W), rebr_eq_cell (cR₀ X Y Z W), rebr_refl (wM₁ X Y Z W),
    rebr_eq_cell (cR₁ X Y Z W), rebr_eq_cell (cR₂ X Y Z W), rebr_refl (wM₂ X Y Z W), rebr_eq_cell (cR₃ X Y Z W)]
  ext
  dsimp only [cL₀, cL₁, cR₀, cR₁, cR₂, cR₃, Cell.eval, ctxIso, hexW, tlW, trW, tlIso, trIso, tensorIsoL, tensorIsoR, Word.eval,
    whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, PrelaxFunctor.map₂Iso, Iso.prod]
  refine Eq.trans ?_ (Eq.trans (shuffle_1_3 X.eval Y.eval Z.eval W.eval) ?_)
  · dsimp only [tensorIdRight, PrelaxFunctor.map₂Iso, Iso.prod, Iso.refl]
    bicategory
  · dsimp only [tensorRightIso₃₃, tensorLeftIso₃₃, tensorRightComp₃, tensorLeftComp₃, tensorIdLeft, whiskerLeftIso,
      whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, PrelaxFunctor.map₂Iso, Iso.prod]
    bicategory

end ShuffleWords

end Transport

section Sylleptic

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

section Merges

variable (z₁ z₂ u t r : B)

/-- The pair `z₁ z₂` as a compound strand. -/
abbrev oZ : Obj B := (Obj.atom z₁).tensor (Obj.atom z₂)

/-- `R₁(X,Y,Z)`, typed on words. -/
abbrev hexRVar₁W (X Y Z : Obj B) : (Word.braid X (Y.tensor Z)).eval ≅ (wR₁Tgt X Y Z).eval := hexRVar₁ X.eval Y.eval Z.eval

/-- `R₁(X,Y,Z)` is the hexagon `hexR X Y Z` under `a•_{X,Y,Z}` and over `a•_{Y,Z,X}`, framed by bookkeeping. -/
theorem hexRVar₁W_rebrConj (X Y Z : Obj B) :
    hexRVar₁W X Y Z =
      rebrConj (Word.braid X (Y.tensor Z)) (wR₁Tgt X Y Z) (ctxIso (Word.assocInv X Y Z) (hexW X Y Z) (Word.assocInv Y Z X)) :=
  hexRVar₁_eq_rebr_hexAt X Y Z

/-- `R₁(X,Y,Z)⁻¹` is `(hexR X Y Z)⁻¹` in its context, framed. -/
theorem hexRVar₁W_symm_rebrConj (X Y Z : Obj B) :
    (hexRVar₁W X Y Z).symm =
      rebrConj (wR₁Tgt X Y Z) (Word.braid X (Y.tensor Z))
        (ctxIso (Word.assocInv X Y Z) (hexW X Y Z).symm (Word.assocInv Y Z X)) := by
  rw [hexRVar₁W_rebrConj, rebrConj_symm, ctxIso_symm]

/-- Jumps 11 / slot step 15: `mergeTop₂` is `(hexR Z u t)⁻¹` in the context `a•_{z₁,z₂,u⊗t} ⊙ a•_{Z,u,t} ⊙ _ ⊙ a•_{u,t,Z} ⊙ a_{u,t,Z}`. -/
theorem mergeTop₂_rebrConj :
    mergeTop₂ z₁ z₂ u t =
      rebrConj (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) (.atom t))
          (.whiskerL (.atom u) (wCrossTop (.atom z₁) (.atom z₂) (.atom t))))
        (wBlock₂ (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.braid (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t))))
        (ctxIso ((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t))).comp
            (Word.assocInv (oZ z₁ z₂) (.atom u) (.atom t)))
          (hexW (oZ z₁ z₂) (.atom u) (.atom t)).symm
          ((Word.assocInv (.atom u) (.atom t) (oZ z₁ z₂)).comp (Word.assoc (.atom u) (.atom t) (oZ z₁ z₂)))) := by
  rw [mergeTop₂]
  show rebr _ _ _ ≪≫ ctxIso (Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t)))
    (hexRVar₁W (oZ z₁ z₂) (.atom u) (.atom t)).symm (Word.assoc (.atom u) (.atom t) (oZ z₁ z₂)) = _
  rw [hexRVar₁W_symm_rebrConj, ctxIso_rebrConj]; erw [rebr_trans_rebrConj]; rw [rebrConj_ctx_nest]

/-- Jumps 12: `mergeTop₃` is `(hexR Z u (t ⊗ r))⁻¹` in its context. -/
theorem mergeTop₃_rebrConj :
    mergeTop₃ z₁ z₂ u t r =
      rebrConj (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))
          (.whiskerL (.atom u) (wBlock₂ (.atom z₁) (.atom z₂) (.atom t) (.atom r)
            (.braid (oZ z₁ z₂) ((Obj.atom t).tensor (.atom r))))))
        (wBlock₃ (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r)
          (.braid (oZ z₁ z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r)))))
        (ctxIso ((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r)))).comp
            (Word.assocInv (oZ z₁ z₂) (.atom u) ((Obj.atom t).tensor (.atom r))))
          (hexW (oZ z₁ z₂) (.atom u) ((Obj.atom t).tensor (.atom r))).symm
          ((Word.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) (oZ z₁ z₂)).comp
            ((Word.assoc (.atom u) ((Obj.atom t).tensor (.atom r)) (oZ z₁ z₂)).comp
              (Word.whiskerL (.atom u) (Word.assoc (.atom t) (.atom r) (oZ z₁ z₂)))))) := by
  rw [mergeTop₃]
  show rebr _ _ _ ≪≫ ctxIso (Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r))))
    (hexRVar₁W (oZ z₁ z₂) (.atom u) ((Obj.atom t).tensor (.atom r))).symm
    ((Word.assoc (.atom u) ((Obj.atom t).tensor (.atom r)) (oZ z₁ z₂)).comp
      (Word.whiskerL (.atom u) (Word.assoc (.atom t) (.atom r) (oZ z₁ z₂)))) = _
  rw [hexRVar₁W_symm_rebrConj, ctxIso_rebrConj]; erw [rebr_trans_rebrConj]; rw [rebrConj_ctx_nest]

/-- Stacked merge (Jumps 15-18): `mergeUnder₂ … (.atom r)` is `(hexR Z u t)⁻¹ ⊗ U_r` in its context. -/
theorem mergeUnder₂_rebrConj :
    mergeUnder₂ z₁ z₂ u t (.atom r) =
      rebrConj (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))
          (.whiskerL (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) (.atom r))))
        ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) (.atom r)))).comp
            (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor (.atom r)))).comp
          (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) (.atom r))).comp
          ((Word.whiskerR (Word.braid (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t))) (.atom r)).comp
            ((Word.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) (.atom r)).comp
              ((Word.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor (.atom r))).comp
                (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.assoc (.atom z₁) (.atom z₂) (.atom r))))))))
        (ctxIso ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) (.atom r)))).comp
              (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor (.atom r)))).comp
            (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) (.atom r))).comp
            (Word.whiskerR (Word.assocInv (oZ z₁ z₂) (.atom u) (.atom t)) (.atom r)))
          (trW (hexW (oZ z₁ z₂) (.atom u) (.atom t)).symm (.atom r))
          ((Word.whiskerR (Word.assocInv (.atom u) (.atom t) (oZ z₁ z₂)) (.atom r)).comp
            ((Word.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) (.atom r)).comp
              ((Word.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor (.atom r))).comp
                (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.assoc (.atom z₁) (.atom z₂) (.atom r)))))))) := by
  rw [mergeUnder₂]
  show rebr _ _ _ ≪≫ ctxIso (((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) (.atom r)))).comp
      (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor (.atom r)))).comp
      (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) (.atom r)))
    (trW (hexRVar₁W (oZ z₁ z₂) (.atom u) (.atom t)).symm (.atom r))
    ((Word.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) (.atom r)).comp
      ((Word.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor (.atom r))).comp
        (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.assoc (.atom z₁) (.atom z₂) (.atom r)))))) = _
  rw [hexRVar₁W_symm_rebrConj, rebrConj_trW, ctxIso_rebrConj]; erw [rebr_trans_rebrConj]
  rw [trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]


/-- Jumps 19, stacked: `mergeBlockTop₂` is `(hexR Z (u ⊗ t) r)⁻¹` in its context. -/
theorem mergeBlockTop₂_rebrConj :
    mergeBlockTop₂ z₁ z₂ u t r =
      rebrConj (.comp (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r) (.braid (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t))))
          (.whiskerL (.atom u) (.whiskerL (.atom t) (wCrossTop (.atom z₁) (.atom z₂) (.atom r)))))
        (wBlock₃ (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r) (.braid (oZ z₁ z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r)))))
        (ctxIso (((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) (.atom r)))).comp
              (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor (.atom r)))).comp (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) (.atom r)))
          (hexW (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) (.atom r)).symm
          ((Word.assocInv ((Obj.atom u).tensor (.atom t)) (.atom r) (oZ z₁ z₂)).comp
            ((Word.assoc ((Obj.atom u).tensor (.atom t)) (.atom r) (oZ z₁ z₂)).comp (Word.assoc (.atom u) (.atom t) ((Obj.atom r).tensor (oZ z₁ z₂)))))) := by
  rw [mergeBlockTop₂]
  show rebr _ _ _ ≪≫ (ctxIso ((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) (.atom r)))).comp
      (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor (.atom r)))) (hexRVar₁W (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) (.atom r)).symm
      ((Word.assoc ((Obj.atom u).tensor (.atom t)) (.atom r) (oZ z₁ z₂)).comp (Word.assoc (.atom u) (.atom t) ((Obj.atom r).tensor (oZ z₁ z₂)))) ≪≫ rebr _ _ _) = _
  rw [hexRVar₁W_symm_rebrConj, ctxIso_rebrConj]; erw [rebrConj_trans_rebr, rebr_trans_rebrConj]; rw [rebrConj_ctx_nest]

/-- `tlComp₂₁ u (mergeTop₂ z₁ z₂ t r)`: `U_u ⊗ (hexR Z t r)⁻¹` in its context. -/
theorem tlComp₂₁_mergeTop₂_rebrConj :
    tlComp₂₁ u (mergeTop₂ z₁ z₂ t r) =
      rebrConj (.comp (.whiskerL (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) (.atom r)))
          (.whiskerL (.atom u) (.whiskerL (.atom t) (wCrossTop (.atom z₁) (.atom z₂) (.atom r)))))
        (.whiskerL (.atom u) (wBlock₂ (.atom z₁) (.atom z₂) (.atom t) (.atom r) (.braid (oZ z₁ z₂) ((Obj.atom t).tensor (.atom r)))))
        (ctxIso (Word.whiskerL (.atom u) ((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom t).tensor (.atom r))).comp (Word.assocInv (oZ z₁ z₂) (.atom t) (.atom r))))
          (tlW (.atom u) (hexW (oZ z₁ z₂) (.atom t) (.atom r)).symm)
          (Word.whiskerL (.atom u) ((Word.assocInv (.atom t) (.atom r) (oZ z₁ z₂)).comp (Word.assoc (.atom t) (.atom r) (oZ z₁ z₂))))) := by
  have e : tensorLeftComp u (crossUnder z₁ z₂ t r) (𝟙 t ⊗ₘ crossTop z₁ z₂ r) =
      rebr (.comp (.whiskerL (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) (.atom r)))
          (.whiskerL (.atom u) (.whiskerL (.atom t) (wCrossTop (.atom z₁) (.atom z₂) (.atom r)))))
        (.whiskerL (.atom u) (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) (.atom r)) (.whiskerL (.atom t) (wCrossTop (.atom z₁) (.atom z₂) (.atom r)))))
        (id rfl) :=
    (rebr_eq_cell (Cell.whiskerLComp (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) (.atom r))
      (.whiskerL (.atom t) (wCrossTop (.atom z₁) (.atom z₂) (.atom r)))) _).symm
  rw [tlComp₂₁, e, mergeTop₂_rebrConj]
  show rebr _ _ _ ≪≫ tlW (.atom u) (rebrConj _ _ _ _ _) = _
  rw [rebrConj_tlW, tlW_ctx_eq, rebrConj_conj, rebr_trans_rebrConj]


end Merges

/-- The associator of `⊙`, typed on words. -/
abbrev assocW {s t r q : Obj B} (u : Word s t) (v : Word t r) (w : Word r q) :
    ((u.comp v).comp w).eval ≅ (u.comp (v.comp w)).eval :=
  α_ u.eval v.eval w.eval

theorem assocW_eq_rebr {s t r q : Obj B} (u : Word s t) (v : Word t r) (w : Word r q)
    (h : ((u.comp v).comp w).braids = (u.comp (v.comp w)).braids) :
    assocW u v w = rebr ((u.comp v).comp w) (u.comp (v.comp w)) h :=
  (rebr_eq_cell (Cell.compAssoc u v w) h).symm

/-- **(L2) Merge associativity**: merging `b_{Z,t}, b_{Z,r}` under `u` and then `b_{Z,u}` with the block equals the
stacked merge of `b_{Z,u}, b_{Z,t}` over `r` and then the block merge. Proof: every merge is a hexagon in a context
framed by bookkeeping (`Merge`), the braided axiom (1,3) is the same for its four hexagons (`Shuffle`), whiskered to the
source object of the merges; the contexts are aligned, `U_u ⊗ hexR Z t r` cancels against its inverse. -/
theorem mergeTop_assoc (z₁ z₂ u t r : B) :
    whiskerLeftIso (crossUnder z₁ z₂ u (t ⊗ r)) (tlComp₂₁ u (mergeTop₂ z₁ z₂ t r)) ≪≫ mergeTop₃ z₁ z₂ u t r =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (mergeUnder₂ z₁ z₂ u t (.atom r)) (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ crossTop z₁ z₂ r)) ≪≫
        mergeBlockTop₂ z₁ z₂ u t r := by
  rw [tlComp₂₁_mergeTop₂_rebrConj, mergeTop₃_rebrConj, mergeUnder₂_rebrConj, mergeBlockTop₂_rebrConj]
  show wlIso (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r)))
      (rebrConj ((Word.whiskerL (Obj.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom t) (Obj.atom r))).comp
          (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (wCrossTop (.atom z₁) (.atom z₂) (Obj.atom r)))))
        (Word.whiskerL (Obj.atom u) (wBlock₂ (.atom z₁) (.atom z₂) (Obj.atom t) (Obj.atom r)
          (.braid (oZ z₁ z₂) ((Obj.atom t).tensor (Obj.atom r))))) _ _ _) ≪≫ rebrConj _ _ _ _ _ =
    (assocW (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))) (Word.whiskerL (Obj.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom t) (Obj.atom r))) (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (wCrossTop (.atom z₁) (.atom z₂) (Obj.atom r))))).symm ≪≫
      (wrIso (rebrConj ((wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).comp
            (Word.whiskerL (Obj.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom t) (Obj.atom r))))
          (wBlock₂T (.atom z₁) (.atom z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r) (.braid (oZ z₁ z₂) ((Obj.atom u).tensor (Obj.atom t))))
          _ _ _)
        (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (wCrossTop (.atom z₁) (.atom z₂) (Obj.atom r)))) ≪≫
        rebrConj _ _ _ _ _)
  rw [rebrConj_wlIso, rebrConj_wl_ctx, rebrConj_wrIso, rebrConj_ctx_wr,
    assocW_eq_rebr (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))) (Word.whiskerL (Obj.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (Obj.atom t) (Obj.atom r))) (Word.whiskerL (Obj.atom u) (Word.whiskerL (Obj.atom t) (wCrossTop (.atom z₁) (.atom z₂) (Obj.atom r)))) (id rfl), rebr_symm,
    ← Iso.trans_assoc, rebr_trans_rebrConj]
  -- the right side's contexts, as in the axiom
  rw [rebrConj_ctx' (trW (hexW (oZ z₁ z₂) (Obj.atom u) (Obj.atom t)).symm (Obj.atom r)) (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (Obj.atom r)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).comp (Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) (Obj.atom r)))).comp (Word.id _)) (sP₄ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)),
    rebrConj_ctx' (hexW (oZ z₁ z₂) ((Obj.atom u).tensor (Obj.atom t)) (Obj.atom r)).symm (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (Obj.atom r)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).comp (Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) (Obj.atom r)))).comp (sA₀ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r))) (sA₃ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r))]
  rotate_left; exact id rfl; exact id rfl; exact id rfl; exact id rfl
  -- the axiom, whiskered to the source of the merges and inverted
  have axs := congrArg Iso.symm (congrArg (wlIso ((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (Obj.atom r)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).comp (Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) (Obj.atom r))))) (shuffle_rebrConj (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)))
  simp only [wlIso_trans, rebrConj_wlIso, rebrConj_wl_ctx, Iso.trans_symm, rebrConj_symm, ctxIso_symm, trW_symm,
    Iso.symm_symm_eq, Iso.trans_assoc] at axs
  -- the left side: the second merge through the axiom
  rw [rebrConj_ctx' (hexW (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).symm (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (Obj.atom r)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).comp (Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) (Obj.atom r)))).comp (sPreL (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r))) (sD (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r))]
  rotate_left; exact id rfl; exact id rfl
  rw [rebrConj_eq_rebrConj_rebrConj (ctxIso (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (Obj.atom r)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).comp (Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) (Obj.atom r)))).comp (sPreL (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r))) (hexW (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).symm (sD (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)))
    (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (Obj.atom r)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).comp (Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) (Obj.atom r)))).comp (wQ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r))) (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (Obj.atom r)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).comp (Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) (Obj.atom r)))).comp (wP (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r)))]
  rotate_left; exact id rfl; exact id rfl
  rw [axs, rebrConj_trans₃]
  -- cancel `U_u ⊗ hexR Z t r` against its inverse
  rw [rebrConj_ctx' (tlW (Obj.atom u) (hexW (oZ z₁ z₂) (Obj.atom t) (Obj.atom r)).symm) (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (Obj.atom r)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).comp (Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) (Obj.atom r)))).comp (sPre₆ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r))) (Word.id _)]
  rotate_left; exact id rfl; exact id rfl
  rw [← tlW_symm (hexW (oZ z₁ z₂) (Obj.atom t) (Obj.atom r)) (Obj.atom u), ← ctxIso_symm (tlW (Obj.atom u) (hexW (oZ z₁ z₂) (Obj.atom t) (Obj.atom r))) (((Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor (Obj.atom r)))).comp ((Word.assocInv (oZ z₁ z₂) (Obj.atom u) ((Obj.atom t).tensor (Obj.atom r))).comp (Word.assocInv ((oZ z₁ z₂).tensor (Obj.atom u)) (Obj.atom t) (Obj.atom r)))).comp (sPre₆ (oZ z₁ z₂) (Obj.atom u) (Obj.atom t) (Obj.atom r))) (Word.id _),
    ← Iso.trans_assoc, rebrConj_trans_symm_self, ← Iso.trans_assoc, rebr_trans_rebrConj]
  exact rebrConj_trans_rebrConj_mid _ _ _ _ _ _ (by exact id rfl) (by exact id rfl)

end Sylleptic

end BraidedMonoidalBicategory
end Cattrace
