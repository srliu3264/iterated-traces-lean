import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.Generic
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm

/-!
# The bricks of block A' of the right hand program as atoms in a bookkeeping context (`lem_right_composite_closed_core`, part HandRead.Support.AGeneric)

The mirror of the left's `Support.Generic` (whose `rebrCell`, `eq_rebrConj_bare`, `symm_eq_rebrConj_ctx` are imported, not restated): the
rows of `cyclicShiftMirrorBraid` that `XiNormalForm`/`MergeAssoc` lack as atoms in a context are `hexRVarFirst` (rows L1, L2, R2⁻¹: `R'_1`,
the hexagon `R` under `a•`), the hand's syllepsis counit `whiskerRightEquivCounit (syllepsis X Y) Q` (rows L5, R7⁻¹: the atom `ν ⊗ U_Q`),
`cyclicShiftMirrorHexR4` (row R4⁻¹: `R₁` with its target regrouped), and the pentagon variations `cyclicShiftMirrorPentR3`, `cyclicShiftMirrorPentR0`
(rows R3⁻¹, R0: bookkeeping cells, `rebr`). The formal cells of the pentagon variations mirror the library's definitions (`varSrcLast`,
`varTgtFirst`, `pentRev` = `fullMate` of the pentagonator with `compCounit₂`/`compUnit₂`, the whiskered units/counits); built by cellgen.py
(G4 worker, gen_right_generic.py).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

/-! #### `R'_1 = varSrcFirst (assocCounit X Y Z) (hexR X Y Z)`: the hexagon `R` under `a•_{X,Y,Z}` -/

/-- The source word of `R'_1(X,Y,Z)`: `b_{X,Y⊗Z} ⊙ a_{Y,Z,X}`. -/
abbrev wRF₀ (X Y Z : Obj B) : Word (X.tensor (Y.tensor Z)) (Y.tensor (Z.tensor X)) :=
  (Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X)
/-- The target word of `R'_1(X,Y,Z)`: `a•_{X,Y,Z} ⊙ (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z})`. -/
abbrev wRF₁ (X Y Z : Obj B) : Word (X.tensor (Y.tensor Z)) (Y.tensor (Z.tensor X)) :=
  (Word.assocInv X Y Z).comp (wHexRTgt X Y Z)
/-- `R'_1(X,Y,Z)`, typed on words. -/
abbrev hexRVarFirstW (X Y Z : Obj B) : (wRF₀ X Y Z).eval ≅ (wRF₁ X Y Z).eval :=
  varSrcFirst (assocCounit X.eval Y.eval Z.eval) (hexR X.eval Y.eval Z.eval)

section Explicit
variable (X Y Z : B)

/-- The bookkeeping before the atom in `hexRVarFirst`: `F' → (a• ⊙ a) ⊙ F' → a• ⊙ (a ⊙ F')` (left unitor, counit of `a`, associator). -/
def hexRVarFirstPre₀ : braid X (Y ⊗ Z) ≫ assoc Y Z X ≅ assocInv X Y Z ≫ hexRSrc X Y Z :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocCounit X Y Z).symm _ ≪≫ α_ _ _ _

/-- `R'_1 = pre ; (a• ◁ R ▷ 𝟙) ; (a• ◁ ρ)`. -/
theorem hexRVarFirst_eq_pre_hexR :
    varSrcFirst (assocCounit X Y Z) (hexR X Y Z) =
      (hexRVarFirstPre₀ X Y Z ≪≫ whiskerLeftIso (assocInv X Y Z) (ρ_ (hexRSrc X Y Z)).symm) ≪≫
        whiskerLeftIso (assocInv X Y Z) (whiskerRightIso (hexR X Y Z) (𝟙 (Y ⊗ (Z ⊗ X)))) ≪≫
        whiskerLeftIso (assocInv X Y Z) (ρ_ (hexRTgt X Y Z)) := by
  ext
  simp only [varSrcFirst, hexRVarFirstPre₀, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  bicategory

end Explicit

/-- The bookkeeping before the atom of `hexRVarFirst`, as a formal cell. -/
abbrev cRF₀ (X Y Z : Obj B) : Cell (wRF₀ X Y Z) ((Word.assocInv X Y Z).comp (wHexRSrc X Y Z)) :=
  Cell.trans (Cell.symm (Cell.idComp (wRF₀ X Y Z)))
    (Cell.trans (Cell.compR (Cell.symm (Cell.assocCounit X Y Z)) (wRF₀ X Y Z))
      (Cell.compAssoc (Word.assocInv X Y Z) (Word.assoc X Y Z) (wRF₀ X Y Z)))

theorem hexRVarFirstPre_eq_rebr (X Y Z : Obj B) :
    (hexRVarFirstPre₀ X.eval Y.eval Z.eval ≪≫ whiskerLeftIso (assocInv X.eval Y.eval Z.eval) (ρ_ (hexRSrc X.eval Y.eval Z.eval)).symm) =
      rebr (wRF₀ X Y Z) ((Word.assocInv X Y Z).comp ((wHexRSrc X Y Z).comp (Word.id (Y.tensor (Z.tensor X))))) :=
  (rebr_eq_cell (Cell.trans (cRF₀ X Y Z) (Cell.compL (Word.assocInv X Y Z) (Cell.symm (Cell.compId (wHexRSrc X Y Z))))) rfl).symm

theorem hexRVarFirstPost_eq_rebr (X Y Z : Obj B) :
    (whiskerLeftIso (assocInv X.eval Y.eval Z.eval) (ρ_ (hexRTgt X.eval Y.eval Z.eval)) :
        ((Word.assocInv X Y Z).comp ((wHexRTgt X Y Z).comp (Word.id (Y.tensor (Z.tensor X))))).eval ≅ (wRF₁ X Y Z).eval) =
      rebr ((Word.assocInv X Y Z).comp ((wHexRTgt X Y Z).comp (Word.id (Y.tensor (Z.tensor X))))) (wRF₁ X Y Z) :=
  (rebr_eq_cell (Cell.compL (Word.assocInv X Y Z) (Cell.compId (wHexRTgt X Y Z))) rfl).symm

/-- `R'_1` is the hexagon `R` under `a•_{X,Y,Z}`, framed by bookkeeping. -/
theorem hexRVarFirstW_rebrConj (X Y Z : Obj B) :
    hexRVarFirstW X Y Z =
      rebrConj (wRF₀ X Y Z) (wRF₁ X Y Z) (ctxIso (Word.assocInv X Y Z) (hexW X Y Z) (Word.id (Y.tensor (Z.tensor X)))) := by
  rw [rebrConj, ← hexRVarFirstPre_eq_rebr, ← hexRVarFirstPost_eq_rebr]
  exact hexRVarFirst_eq_pre_hexR X.eval Y.eval Z.eval

/-! #### The hand's syllepsis counit `whiskerRightEquivCounit (syllepsis X Y) Q`: the atom `ν ⊗ U_Q` -/

/-- The unit constraint of `⊗` at identities on the right, as a bookkeeping cell (the twin of `mapId_eq_rebr`). -/
theorem mapIdR_eq_rebr (s q : Obj B) :
    (tensorFun B).mapId (s.eval, q.eval) = rebr (Word.whiskerR (Word.id s) q) (Word.id (s.tensor q)) :=
  (rebr_eq_cell (Cell.whiskerRId s q) rfl).symm

/-- The counit `whiskerRightEquivCounit (syllepsis X Y) Q` of the hand program, typed on words. -/
abbrev wrECW (X Y Q : Obj B) :
    ((Word.whiskerR (Word.braid X Y) Q).comp (Word.whiskerR (Word.braid Y X) Q)).eval ≅
      (Word.id ((X.tensor Y).tensor Q)).eval :=
  whiskerRightEquivCounit (syllepsis X.eval Y.eval) Q.eval

theorem wrECW_eq_rebrConj_bare (X Y Q : Obj B) :
    wrECW X Y Q =
      rebrConj ((Word.whiskerR (Word.braid X Y) Q).comp (Word.whiskerR (Word.braid Y X) Q)) (Word.id ((X.tensor Y).tensor Q))
        (trW (nuW X Y) Q) := by
  rw [rebrConj, ← tensorRightComp_eq_rebr (Word.braid X Y) (Word.braid Y X) Q, ← mapIdR_eq_rebr (X.tensor Y) Q]
  rfl

/-- The hand's syllepsis counit is the atom `ν ⊗ U_Q` in the empty context, framed by bookkeeping. -/
theorem wrECW_rebrConj (X Y Q : Obj B) :
    wrECW X Y Q =
      rebrConj ((Word.whiskerR (Word.braid X Y) Q).comp (Word.whiskerR (Word.braid Y X) Q)) (Word.id ((X.tensor Y).tensor Q))
        (ctxIso (Word.id ((X.tensor Y).tensor Q)) (trW (nuW X Y) Q) (Word.id ((X.tensor Y).tensor Q))) := by
  rw [wrECW_eq_rebrConj_bare]
  conv_lhs => rw [eq_rebrConj_bare (trW (nuW X Y) Q)]
  rw [rebrConj_conj]

/-! #### `cyclicShiftMirrorHexR4`: `R₁(W^m, S, S')` with its target regrouped -/

/-- The target word of `cyclicShiftMirrorHexR4 R R' S S'` (the first four factors grouped). -/
abbrev wHexR4m (R R' S S' : Obj B) : Word ((R.tensor R').tensor (S.tensor S')) ((S.tensor S').tensor (R.tensor R')) :=
  (((Word.assocInv (R.tensor R') S S').comp ((Word.whiskerR (Word.braid (R.tensor R') S) S').comp ((Word.assoc S (R.tensor R') S').comp (Word.whiskerL S (Word.braid (R.tensor R') S'))))).comp (Word.assocInv S S' (R.tensor R')))
/-- `cyclicShiftMirrorHexR4`, typed on words. -/
abbrev cyclicShiftMirrorHexR4W (R R' S S' : Obj B) : (Word.braid (R.tensor R') (S.tensor S')).eval ≅ (wHexR4m R R' S S').eval :=
  cyclicShiftMirrorHexR4 R.eval R'.eval S.eval S'.eval

section Explicit
variable (R R' S S' : B)

/-- `cyclicShiftMirrorHexR4 = R₁ ; regrouping` (both are `varSrcLast (assocUnit) (varSrcFirst (assocCounit) (hexR))`, `R₁` with the target
reassociated). -/
theorem cyclicShiftMirrorHexR4_eq_hexRVar₁ :
    cyclicShiftMirrorHexR4 R R' S S' = hexRVar₁ (R ⊗ R') S S' ≪≫ (((α_ (assocInv (R ⊗ R') S S') (((braid (R ⊗ R') S) ⊗ₘ 𝟙 S') ≫ ((assoc S (R ⊗ R') S') ≫ (𝟙 S ⊗ₘ (braid (R ⊗ R') S')))) (assocInv S S' (R ⊗ R'))) ≪≫ (whiskerLeftIso (assocInv (R ⊗ R') S S') ((α_ ((braid (R ⊗ R') S) ⊗ₘ 𝟙 S') ((assoc S (R ⊗ R') S') ≫ (𝟙 S ⊗ₘ (braid (R ⊗ R') S'))) (assocInv S S' (R ⊗ R'))) ≪≫ (whiskerLeftIso ((braid (R ⊗ R') S) ⊗ₘ 𝟙 S') ((α_ (assoc S (R ⊗ R') S') (𝟙 S ⊗ₘ (braid (R ⊗ R') S')) (assocInv S S' (R ⊗ R'))) ≪≫ (whiskerLeftIso (assoc S (R ⊗ R') S') (whiskerLeftIso (𝟙 S ⊗ₘ (braid (R ⊗ R') S')) (Iso.refl (assocInv S S' (R ⊗ R'))))))))))).symm := by
  ext
  simp only [cyclicShiftMirrorHexR4, hexRVar₁, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Explicit

theorem cyclicShiftMirrorHexR4W_eq (R R' S S' : Obj B) :
    cyclicShiftMirrorHexR4W R R' S S' =
      hexRVar₁W (R.tensor R') S S' ≪≫ rebr (wR₁Tgt (R.tensor R') S S') (wHexR4m R R' S S') (id rfl) := by
  rw [rebr_eq_cell (Cell.symm (Cell.trans (Cell.compAssoc (Word.assocInv (R.tensor R') S S') ((Word.whiskerR (Word.braid (R.tensor R') S) S').comp ((Word.assoc S (R.tensor R') S').comp (Word.whiskerL S (Word.braid (R.tensor R') S')))) (Word.assocInv S S' (R.tensor R'))) (Cell.compL (Word.assocInv (R.tensor R') S S') (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid (R.tensor R') S) S') ((Word.assoc S (R.tensor R') S').comp (Word.whiskerL S (Word.braid (R.tensor R') S'))) (Word.assocInv S S' (R.tensor R'))) (Cell.compL (Word.whiskerR (Word.braid (R.tensor R') S) S') (Cell.trans (Cell.compAssoc (Word.assoc S (R.tensor R') S') (Word.whiskerL S (Word.braid (R.tensor R') S')) (Word.assocInv S S' (R.tensor R'))) (Cell.compL (Word.assoc S (R.tensor R') S') (Cell.compL (Word.whiskerL S (Word.braid (R.tensor R') S')) (Cell.refl (Word.assocInv S S' (R.tensor R'))))))))))) (id rfl)]
  exact cyclicShiftMirrorHexR4_eq_hexRVar₁ R.eval R'.eval S.eval S'.eval

/-- `cyclicShiftMirrorHexR4` is the hexagon `R_{W^m,S,S'}` under `a•_{W^m,S,S'}` and over `a•_{S,S',W^m}`, framed by bookkeeping. -/
theorem cyclicShiftMirrorHexR4W_rebrConj (R R' S S' : Obj B) :
    cyclicShiftMirrorHexR4W R R' S S' =
      rebrConj (Word.braid (R.tensor R') (S.tensor S')) (wHexR4m R R' S S')
        (ctxIso (Word.assocInv (R.tensor R') S S') (hexW (R.tensor R') S S') (Word.assocInv S S' (R.tensor R'))) := by
  rw [cyclicShiftMirrorHexR4W_eq, hexRVar₁W_rebrConj, rebrConj_trans_rebr]

/-! #### The pentagon variations `cyclicShiftMirrorPentR3`, `cyclicShiftMirrorPentR0` as bookkeeping cells -/

/-- The source and target words of `cyclicShiftMirrorPentR3`. -/
abbrev wPentR3mSrc (R R' S S' : Obj B) : Word ((S'.tensor R).tensor (R'.tensor S)) ((S'.tensor (R.tensor R')).tensor S) :=
  ((Word.assoc S' R (R'.tensor S)).comp ((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S)))
abbrev wPentR3mTgt (R R' S S' : Obj B) : Word ((S'.tensor R).tensor (R'.tensor S)) ((S'.tensor (R.tensor R')).tensor S) :=
  ((Word.assocInv (S'.tensor R) R' S).comp (Word.whiskerR (Word.assoc S' R R') S))

/-- The formal cell mirroring the definition of `cyclicShiftMirrorPentR3` (`varSrcLast`, the regrouping glue, `varTgtFirst`, `pentRev` as the
full mate of the pentagonator). -/
abbrev cPentR3m (R R' S S' : Obj B) : Cell (wPentR3mSrc R R' S S') (wPentR3mTgt R R' S S') :=
  (Cell.trans (Cell.symm (Cell.compId ((Word.assoc S' R (R'.tensor S)).comp ((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S))))) (Cell.trans (Cell.compL ((Word.assoc S' R (R'.tensor S)).comp ((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S))) (Cell.symm (Cell.trans (Cell.whiskerRComp (Word.assocInv S' R R') (Word.assoc S' R R') S) (Cell.trans (Cell.whiskerR (Cell.assocCounit S' R R') S) (Cell.whiskerRId (S'.tensor (R.tensor R')) S))))) (Cell.trans (Cell.symm (Cell.compAssoc ((Word.assoc S' R (R'.tensor S)).comp ((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S))) (Word.whiskerR (Word.assocInv S' R R') S) (Word.whiskerR (Word.assoc S' R R') S))) (Cell.compR (Cell.trans (Cell.trans (Cell.compAssoc (Word.assoc S' R (R'.tensor S)) ((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S)) (Word.whiskerR (Word.assocInv S' R R') S)) (Cell.compL (Word.assoc S' R (R'.tensor S)) (Cell.compAssoc (Word.whiskerL S' (Word.assocInv R R' S)) (Word.assocInv S' (R.tensor R') S) (Word.whiskerR (Word.assocInv S' R R') S)))) (Cell.trans (Cell.compL (Word.assoc S' R (R'.tensor S)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL S' (Word.assocInv R R' S)) (Word.assocInv S' (R.tensor R') S) (Word.whiskerR (Word.assocInv S' R R') S))) (Cell.trans (Cell.symm (Cell.compId (((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S)).comp (Word.whiskerR (Word.assocInv S' R R') S)))) (Cell.trans (Cell.compL (((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S)).comp (Word.whiskerR (Word.assocInv S' R R') S)) (Cell.trans (Cell.assocUnit (S'.tensor R) R' S) (Cell.trans (Cell.compL (Word.assoc (S'.tensor R) R' S) (Cell.trans (Cell.symm (Cell.idComp (Word.assocInv (S'.tensor R) R' S))) (Cell.trans (Cell.compR (Cell.assocUnit S' R (R'.tensor S)) (Word.assocInv (S'.tensor R) R' S)) (Cell.compAssoc (Word.assoc S' R (R'.tensor S)) (Word.assocInv S' R (R'.tensor S)) (Word.assocInv (S'.tensor R) R' S))))) (Cell.symm (Cell.compAssoc (Word.assoc (S'.tensor R) R' S) (Word.assoc S' R (R'.tensor S)) ((Word.assocInv S' R (R'.tensor S)).comp (Word.assocInv (S'.tensor R) R' S))))))) (Cell.trans (Cell.symm (Cell.compAssoc (((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S)).comp (Word.whiskerR (Word.assocInv S' R R') S)) ((Word.assoc (S'.tensor R) R' S).comp (Word.assoc S' R (R'.tensor S))) ((Word.assocInv S' R (R'.tensor S)).comp (Word.assocInv (S'.tensor R) R' S)))) (Cell.trans (Cell.compR (Cell.compL (((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S)).comp (Word.whiskerR (Word.assocInv S' R R') S)) (Cell.symm (Cell.pentagon S' R R' S))) ((Word.assocInv S' R (R'.tensor S)).comp (Word.assocInv (S'.tensor R) R' S))) (Cell.trans (Cell.compR (Cell.trans (Cell.compAssoc ((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S)) (Word.whiskerR (Word.assocInv S' R R') S) ((Word.whiskerR (Word.assoc S' R R') S).comp ((Word.assoc S' (R.tensor R') S).comp (Word.whiskerL S' (Word.assoc R R' S))))) (Cell.trans (Cell.compL ((Word.whiskerL S' (Word.assocInv R R' S)).comp (Word.assocInv S' (R.tensor R') S)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.assocInv S' R R') S) (Word.whiskerR (Word.assoc S' R R') S) ((Word.assoc S' (R.tensor R') S).comp (Word.whiskerL S' (Word.assoc R R' S))))) (Cell.trans (Cell.compR (Cell.trans (Cell.whiskerRComp (Word.assocInv S' R R') (Word.assoc S' R R') S) (Cell.trans (Cell.whiskerR (Cell.assocCounit S' R R') S) (Cell.whiskerRId (S'.tensor (R.tensor R')) S))) ((Word.assoc S' (R.tensor R') S).comp (Word.whiskerL S' (Word.assoc R R' S)))) (Cell.idComp ((Word.assoc S' (R.tensor R') S).comp (Word.whiskerL S' (Word.assoc R R' S))))))) (Cell.trans (Cell.compAssoc (Word.whiskerL S' (Word.assocInv R R' S)) (Word.assocInv S' (R.tensor R') S) ((Word.assoc S' (R.tensor R') S).comp (Word.whiskerL S' (Word.assoc R R' S)))) (Cell.trans (Cell.compL (Word.whiskerL S' (Word.assocInv R R' S)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv S' (R.tensor R') S) (Word.assoc S' (R.tensor R') S) (Word.whiskerL S' (Word.assoc R R' S)))) (Cell.trans (Cell.compR (Cell.assocCounit S' (R.tensor R') S) (Word.whiskerL S' (Word.assoc R R' S))) (Cell.idComp (Word.whiskerL S' (Word.assoc R R' S)))))) (Cell.trans (Cell.whiskerLComp S' (Word.assocInv R R' S) (Word.assoc R R' S)) (Cell.trans (Cell.whiskerL S' (Cell.assocCounit R R' S)) (Cell.whiskerLId S' (R.tensor (R'.tensor S))))))))) ((Word.assocInv S' R (R'.tensor S)).comp (Word.assocInv (S'.tensor R) R' S))) (Cell.idComp ((Word.assocInv S' R (R'.tensor S)).comp (Word.assocInv (S'.tensor R) R' S)))))))))) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc S' R (R'.tensor S)) (Word.assocInv S' R (R'.tensor S)) (Word.assocInv (S'.tensor R) R' S))) (Cell.trans (Cell.compR (Cell.symm (Cell.assocUnit S' R (R'.tensor S))) (Word.assocInv (S'.tensor R) R' S)) (Cell.idComp (Word.assocInv (S'.tensor R) R' S)))))) (Word.whiskerR (Word.assoc S' R R') S)))))

section Explicit
variable (R R' S S' : B)

/-- `cyclicShiftMirrorPentR3` with its `≪⊗≫`, `varSrcLast`/`varTgtFirst`, `pentRev` (the full mate of the pentagonator with
`compCounit₂`/`compUnit₂` and the whiskered units/counits) written out as a chain. -/
theorem cyclicShiftMirrorPentR3_eq_chain :
    cyclicShiftMirrorPentR3 R R' S S' = (((ρ_ ((assoc S' R (R' ⊗ S)) ≫ ((𝟙 S' ⊗ₘ (assocInv R R' S)) ≫ (assocInv S' (R ⊗ R') S))))).symm ≪≫ ((whiskerLeftIso ((assoc S' R (R' ⊗ S)) ≫ ((𝟙 S' ⊗ₘ (assocInv R R' S)) ≫ (assocInv S' (R ⊗ R') S))) (((tensorRightComp (assocInv S' R R') (assoc S' R R') S) ≪≫ ((trIso (assocCounit S' R R') S) ≪≫ ((tensorFun B).mapId ((S' ⊗ (R ⊗ R')), S))))).symm) ≪≫ (((α_ ((assoc S' R (R' ⊗ S)) ≫ ((𝟙 S' ⊗ₘ (assocInv R R' S)) ≫ (assocInv S' (R ⊗ R') S))) ((assocInv S' R R') ⊗ₘ 𝟙 S) ((assoc S' R R') ⊗ₘ 𝟙 S))).symm ≪≫ (whiskerRightIso (((α_ (assoc S' R (R' ⊗ S)) ((𝟙 S' ⊗ₘ (assocInv R R' S)) ≫ (assocInv S' (R ⊗ R') S)) ((assocInv S' R R') ⊗ₘ 𝟙 S)) ≪≫ (whiskerLeftIso (assoc S' R (R' ⊗ S)) (α_ (𝟙 S' ⊗ₘ (assocInv R R' S)) (assocInv S' (R ⊗ R') S) ((assocInv S' R R') ⊗ₘ 𝟙 S)))) ≪≫ ((whiskerLeftIso (assoc S' R (R' ⊗ S)) (((α_ (𝟙 S' ⊗ₘ (assocInv R R' S)) (assocInv S' (R ⊗ R') S) ((assocInv S' R R') ⊗ₘ 𝟙 S))).symm ≪≫ (((ρ_ (((𝟙 S' ⊗ₘ (assocInv R R' S)) ≫ (assocInv S' (R ⊗ R') S)) ≫ ((assocInv S' R R') ⊗ₘ 𝟙 S)))).symm ≪≫ ((whiskerLeftIso (((𝟙 S' ⊗ₘ (assocInv R R' S)) ≫ (assocInv S' (R ⊗ R') S)) ≫ ((assocInv S' R R') ⊗ₘ 𝟙 S)) ((assocUnit (S' ⊗ R) R' S) ≪≫ ((whiskerLeftIso (assoc (S' ⊗ R) R' S) (((λ_ (assocInv (S' ⊗ R) R' S))).symm ≪≫ ((whiskerRightIso (assocUnit S' R (R' ⊗ S)) (assocInv (S' ⊗ R) R' S)) ≪≫ (α_ (assoc S' R (R' ⊗ S)) (assocInv S' R (R' ⊗ S)) (assocInv (S' ⊗ R) R' S))))) ≪≫ ((α_ (assoc (S' ⊗ R) R' S) (assoc S' R (R' ⊗ S)) ((assocInv S' R (R' ⊗ S)) ≫ (assocInv (S' ⊗ R) R' S)))).symm))) ≪≫ (((α_ (((𝟙 S' ⊗ₘ (assocInv R R' S)) ≫ (assocInv S' (R ⊗ R') S)) ≫ ((assocInv S' R R') ⊗ₘ 𝟙 S)) ((assoc (S' ⊗ R) R' S) ≫ (assoc S' R (R' ⊗ S))) ((assocInv S' R (R' ⊗ S)) ≫ (assocInv (S' ⊗ R) R' S)))).symm ≪≫ ((whiskerRightIso (whiskerLeftIso (((𝟙 S' ⊗ₘ (assocInv R R' S)) ≫ (assocInv S' (R ⊗ R') S)) ≫ ((assocInv S' R R') ⊗ₘ 𝟙 S)) ((pentagonator S' R R' S)).symm) ((assocInv S' R (R' ⊗ S)) ≫ (assocInv (S' ⊗ R) R' S))) ≪≫ ((whiskerRightIso ((α_ ((𝟙 S' ⊗ₘ (assocInv R R' S)) ≫ (assocInv S' (R ⊗ R') S)) ((assocInv S' R R') ⊗ₘ 𝟙 S) (((assoc S' R R') ⊗ₘ 𝟙 S) ≫ ((assoc S' (R ⊗ R') S) ≫ (𝟙 S' ⊗ₘ (assoc R R' S))))) ≪≫ ((whiskerLeftIso ((𝟙 S' ⊗ₘ (assocInv R R' S)) ≫ (assocInv S' (R ⊗ R') S)) (((α_ ((assocInv S' R R') ⊗ₘ 𝟙 S) ((assoc S' R R') ⊗ₘ 𝟙 S) ((assoc S' (R ⊗ R') S) ≫ (𝟙 S' ⊗ₘ (assoc R R' S))))).symm ≪≫ ((whiskerRightIso ((tensorRightComp (assocInv S' R R') (assoc S' R R') S) ≪≫ ((trIso (assocCounit S' R R') S) ≪≫ ((tensorFun B).mapId ((S' ⊗ (R ⊗ R')), S)))) ((assoc S' (R ⊗ R') S) ≫ (𝟙 S' ⊗ₘ (assoc R R' S)))) ≪≫ (λ_ ((assoc S' (R ⊗ R') S) ≫ (𝟙 S' ⊗ₘ (assoc R R' S))))))) ≪≫ ((α_ (𝟙 S' ⊗ₘ (assocInv R R' S)) (assocInv S' (R ⊗ R') S) ((assoc S' (R ⊗ R') S) ≫ (𝟙 S' ⊗ₘ (assoc R R' S)))) ≪≫ ((whiskerLeftIso (𝟙 S' ⊗ₘ (assocInv R R' S)) (((α_ (assocInv S' (R ⊗ R') S) (assoc S' (R ⊗ R') S) (𝟙 S' ⊗ₘ (assoc R R' S)))).symm ≪≫ ((whiskerRightIso (assocCounit S' (R ⊗ R') S) (𝟙 S' ⊗ₘ (assoc R R' S))) ≪≫ (λ_ (𝟙 S' ⊗ₘ (assoc R R' S)))))) ≪≫ ((tensorLeftComp S' (assocInv R R' S) (assoc R R' S)) ≪≫ ((tlIso S' (assocCounit R R' S)) ≪≫ ((tensorFun B).mapId (S', (R ⊗ (R' ⊗ S)))))))))) ((assocInv S' R (R' ⊗ S)) ≫ (assocInv (S' ⊗ R) R' S))) ≪≫ (λ_ ((assocInv S' R (R' ⊗ S)) ≫ (assocInv (S' ⊗ R) R' S)))))))))) ≪≫ (((α_ (assoc S' R (R' ⊗ S)) (assocInv S' R (R' ⊗ S)) (assocInv (S' ⊗ R) R' S))).symm ≪≫ ((whiskerRightIso ((assocUnit S' R (R' ⊗ S))).symm (assocInv (S' ⊗ R) R' S)) ≪≫ (λ_ (assocInv (S' ⊗ R) R' S)))))) ((assoc S' R R') ⊗ₘ 𝟙 S))))) := by
  ext
  simp only [cyclicShiftMirrorPentR3, varSrcLast, varTgtFirst, varSrcFirst, varTgtLast, pentRev, fullMate, compCounit₂, compUnit₂,
    whiskerRightEquivCounit, whiskerLeftEquivCounit, whiskerLeftEquivUnit, trIso, tlIso, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Explicit

/-- `cyclicShiftMirrorPentR3` is a bookkeeping cell. -/
theorem cyclicShiftMirrorPentR3W_rebr (R R' S S' : Obj B) :
    (cyclicShiftMirrorPentR3 R.eval R'.eval S.eval S'.eval : (wPentR3mSrc R R' S S').eval ≅ (wPentR3mTgt R R' S S').eval) =
      rebr (wPentR3mSrc R R' S S') (wPentR3mTgt R R' S S') (id rfl) := by
  rw [cyclicShiftMirrorPentR3_eq_chain]
  exact (rebr_eq_cell (cPentR3m R R' S S') (id rfl)).symm

/-- The source and target words of `cyclicShiftMirrorPentR0`. -/
abbrev wPentR0mSrc (R R' S S' : Obj B) : Word ((R.tensor (R'.tensor S)).tensor S') ((R.tensor R').tensor (S.tensor S')) :=
  ((Word.whiskerR (Word.assocInv R R' S) S').comp (Word.assoc (R.tensor R') S S'))
abbrev wPentR0mTgt (R R' S S' : Obj B) : Word ((R.tensor (R'.tensor S)).tensor S') ((R.tensor R').tensor (S.tensor S')) :=
  ((Word.assoc R (R'.tensor S) S').comp ((Word.whiskerL R (Word.assoc R' S S')).comp (Word.assocInv R R' (S.tensor S'))))

/-- The formal cell mirroring the definition of `cyclicShiftMirrorPentR0`. -/
abbrev cPentR0m (R R' S S' : Obj B) : Cell (wPentR0mSrc R R' S S') (wPentR0mTgt R R' S S') :=
  (Cell.trans (Cell.compR (Cell.trans (Cell.trans (Cell.symm (Cell.idComp (Word.whiskerR (Word.assocInv R R' S) S'))) (Cell.trans (Cell.compR (Cell.symm (Cell.symm (Cell.assocUnit R (R'.tensor S) S'))) (Word.whiskerR (Word.assocInv R R' S) S')) (Cell.trans (Cell.compAssoc (Word.assoc R (R'.tensor S) S') (Word.assocInv R (R'.tensor S) S') (Word.whiskerR (Word.assocInv R R' S) S')) (Cell.compL (Word.assoc R (R'.tensor S) S') (Cell.trans (Cell.symm (Cell.idComp ((Word.assocInv R (R'.tensor S) S').comp (Word.whiskerR (Word.assocInv R R' S) S')))) (Cell.trans (Cell.compR (Cell.symm (Cell.symm (Cell.trans (Cell.symm (Cell.whiskerLId R ((R'.tensor S).tensor S'))) (Cell.trans (Cell.whiskerL R (Cell.assocUnit R' S S')) (Cell.symm (Cell.whiskerLComp R (Word.assoc R' S S') (Word.assocInv R' S S'))))))) ((Word.assocInv R (R'.tensor S) S').comp (Word.whiskerR (Word.assocInv R R' S) S'))) (Cell.trans (Cell.compAssoc (Word.whiskerL R (Word.assoc R' S S')) (Word.whiskerL R (Word.assocInv R' S S')) ((Word.assocInv R (R'.tensor S) S').comp (Word.whiskerR (Word.assocInv R R' S) S'))) (Cell.compL (Word.whiskerL R (Word.assoc R' S S')) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL R (Word.assocInv R' S S')) (Word.assocInv R (R'.tensor S) S') (Word.whiskerR (Word.assocInv R R' S) S'))) (Cell.trans (Cell.symm (Cell.compId (((Word.whiskerL R (Word.assocInv R' S S')).comp (Word.assocInv R (R'.tensor S) S')).comp (Word.whiskerR (Word.assocInv R R' S) S')))) (Cell.trans (Cell.compL (((Word.whiskerL R (Word.assocInv R' S S')).comp (Word.assocInv R (R'.tensor S) S')).comp (Word.whiskerR (Word.assocInv R R' S) S')) (Cell.trans (Cell.assocUnit (R.tensor R') S S') (Cell.trans (Cell.compL (Word.assoc (R.tensor R') S S') (Cell.trans (Cell.symm (Cell.idComp (Word.assocInv (R.tensor R') S S'))) (Cell.trans (Cell.compR (Cell.assocUnit R R' (S.tensor S')) (Word.assocInv (R.tensor R') S S')) (Cell.compAssoc (Word.assoc R R' (S.tensor S')) (Word.assocInv R R' (S.tensor S')) (Word.assocInv (R.tensor R') S S'))))) (Cell.symm (Cell.compAssoc (Word.assoc (R.tensor R') S S') (Word.assoc R R' (S.tensor S')) ((Word.assocInv R R' (S.tensor S')).comp (Word.assocInv (R.tensor R') S S'))))))) (Cell.trans (Cell.symm (Cell.compAssoc (((Word.whiskerL R (Word.assocInv R' S S')).comp (Word.assocInv R (R'.tensor S) S')).comp (Word.whiskerR (Word.assocInv R R' S) S')) ((Word.assoc (R.tensor R') S S').comp (Word.assoc R R' (S.tensor S'))) ((Word.assocInv R R' (S.tensor S')).comp (Word.assocInv (R.tensor R') S S')))) (Cell.trans (Cell.compR (Cell.compL (((Word.whiskerL R (Word.assocInv R' S S')).comp (Word.assocInv R (R'.tensor S) S')).comp (Word.whiskerR (Word.assocInv R R' S) S')) (Cell.symm (Cell.pentagon R R' S S'))) ((Word.assocInv R R' (S.tensor S')).comp (Word.assocInv (R.tensor R') S S'))) (Cell.trans (Cell.compR (Cell.trans (Cell.compAssoc ((Word.whiskerL R (Word.assocInv R' S S')).comp (Word.assocInv R (R'.tensor S) S')) (Word.whiskerR (Word.assocInv R R' S) S') ((Word.whiskerR (Word.assoc R R' S) S').comp ((Word.assoc R (R'.tensor S) S').comp (Word.whiskerL R (Word.assoc R' S S'))))) (Cell.trans (Cell.compL ((Word.whiskerL R (Word.assocInv R' S S')).comp (Word.assocInv R (R'.tensor S) S')) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.assocInv R R' S) S') (Word.whiskerR (Word.assoc R R' S) S') ((Word.assoc R (R'.tensor S) S').comp (Word.whiskerL R (Word.assoc R' S S'))))) (Cell.trans (Cell.compR (Cell.trans (Cell.whiskerRComp (Word.assocInv R R' S) (Word.assoc R R' S) S') (Cell.trans (Cell.whiskerR (Cell.assocCounit R R' S) S') (Cell.whiskerRId (R.tensor (R'.tensor S)) S'))) ((Word.assoc R (R'.tensor S) S').comp (Word.whiskerL R (Word.assoc R' S S')))) (Cell.idComp ((Word.assoc R (R'.tensor S) S').comp (Word.whiskerL R (Word.assoc R' S S'))))))) (Cell.trans (Cell.compAssoc (Word.whiskerL R (Word.assocInv R' S S')) (Word.assocInv R (R'.tensor S) S') ((Word.assoc R (R'.tensor S) S').comp (Word.whiskerL R (Word.assoc R' S S')))) (Cell.trans (Cell.compL (Word.whiskerL R (Word.assocInv R' S S')) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv R (R'.tensor S) S') (Word.assoc R (R'.tensor S) S') (Word.whiskerL R (Word.assoc R' S S')))) (Cell.trans (Cell.compR (Cell.assocCounit R (R'.tensor S) S') (Word.whiskerL R (Word.assoc R' S S'))) (Cell.idComp (Word.whiskerL R (Word.assoc R' S S')))))) (Cell.trans (Cell.whiskerLComp R (Word.assocInv R' S S') (Word.assoc R' S S')) (Cell.trans (Cell.whiskerL R (Cell.assocCounit R' S S')) (Cell.whiskerLId R (R'.tensor (S.tensor S'))))))))) ((Word.assocInv R R' (S.tensor S')).comp (Word.assocInv (R.tensor R') S S'))) (Cell.idComp ((Word.assocInv R R' (S.tensor S')).comp (Word.assocInv (R.tensor R') S S'))))))))))))))))) (Cell.trans (Cell.symm (Cell.compL (Word.assoc R (R'.tensor S) S') (Cell.compAssoc (Word.whiskerL R (Word.assoc R' S S')) (Word.assocInv R R' (S.tensor S')) (Word.assocInv (R.tensor R') S S')))) (Cell.symm (Cell.compAssoc (Word.assoc R (R'.tensor S) S') ((Word.whiskerL R (Word.assoc R' S S')).comp (Word.assocInv R R' (S.tensor S'))) (Word.assocInv (R.tensor R') S S'))))) (Word.assoc (R.tensor R') S S')) (Cell.trans (Cell.compAssoc ((Word.assoc R (R'.tensor S) S').comp ((Word.whiskerL R (Word.assoc R' S S')).comp (Word.assocInv R R' (S.tensor S')))) (Word.assocInv (R.tensor R') S S') (Word.assoc (R.tensor R') S S')) (Cell.trans (Cell.compL ((Word.assoc R (R'.tensor S) S').comp ((Word.whiskerL R (Word.assoc R' S S')).comp (Word.assocInv R R' (S.tensor S')))) (Cell.symm (Cell.symm (Cell.assocCounit (R.tensor R') S S')))) (Cell.compId ((Word.assoc R (R'.tensor S) S').comp ((Word.whiskerL R (Word.assoc R' S S')).comp (Word.assocInv R R' (S.tensor S'))))))))

section Explicit
variable (R R' S S' : B)

/-- `cyclicShiftMirrorPentR0` with its `≪⊗≫`, `varSrcLast`/`varTgtFirst`, `pentRev` (the full mate of the pentagonator with
`compCounit₂`/`compUnit₂` and the whiskered units/counits) written out as a chain. -/
theorem cyclicShiftMirrorPentR0_eq_chain :
    cyclicShiftMirrorPentR0 R R' S S' = ((whiskerRightIso ((((λ_ ((assocInv R R' S) ⊗ₘ 𝟙 S'))).symm ≪≫ ((whiskerRightIso (((assocUnit R (R' ⊗ S) S')).symm).symm ((assocInv R R' S) ⊗ₘ 𝟙 S')) ≪≫ ((α_ (assoc R (R' ⊗ S) S') (assocInv R (R' ⊗ S) S') ((assocInv R R' S) ⊗ₘ 𝟙 S')) ≪≫ (whiskerLeftIso (assoc R (R' ⊗ S) S') (((λ_ ((assocInv R (R' ⊗ S) S') ≫ ((assocInv R R' S) ⊗ₘ 𝟙 S')))).symm ≪≫ ((whiskerRightIso ((((((tensorFun B).mapId (R, ((R' ⊗ S) ⊗ S')))).symm ≪≫ ((tlIso R (assocUnit R' S S')) ≪≫ ((tensorLeftComp R (assoc R' S S') (assocInv R' S S'))).symm))).symm).symm ((assocInv R (R' ⊗ S) S') ≫ ((assocInv R R' S) ⊗ₘ 𝟙 S'))) ≪≫ ((α_ (𝟙 R ⊗ₘ (assoc R' S S')) (𝟙 R ⊗ₘ (assocInv R' S S')) ((assocInv R (R' ⊗ S) S') ≫ ((assocInv R R' S) ⊗ₘ 𝟙 S'))) ≪≫ (whiskerLeftIso (𝟙 R ⊗ₘ (assoc R' S S')) (((α_ (𝟙 R ⊗ₘ (assocInv R' S S')) (assocInv R (R' ⊗ S) S') ((assocInv R R' S) ⊗ₘ 𝟙 S'))).symm ≪≫ (((ρ_ (((𝟙 R ⊗ₘ (assocInv R' S S')) ≫ (assocInv R (R' ⊗ S) S')) ≫ ((assocInv R R' S) ⊗ₘ 𝟙 S')))).symm ≪≫ ((whiskerLeftIso (((𝟙 R ⊗ₘ (assocInv R' S S')) ≫ (assocInv R (R' ⊗ S) S')) ≫ ((assocInv R R' S) ⊗ₘ 𝟙 S')) ((assocUnit (R ⊗ R') S S') ≪≫ ((whiskerLeftIso (assoc (R ⊗ R') S S') (((λ_ (assocInv (R ⊗ R') S S'))).symm ≪≫ ((whiskerRightIso (assocUnit R R' (S ⊗ S')) (assocInv (R ⊗ R') S S')) ≪≫ (α_ (assoc R R' (S ⊗ S')) (assocInv R R' (S ⊗ S')) (assocInv (R ⊗ R') S S'))))) ≪≫ ((α_ (assoc (R ⊗ R') S S') (assoc R R' (S ⊗ S')) ((assocInv R R' (S ⊗ S')) ≫ (assocInv (R ⊗ R') S S')))).symm))) ≪≫ (((α_ (((𝟙 R ⊗ₘ (assocInv R' S S')) ≫ (assocInv R (R' ⊗ S) S')) ≫ ((assocInv R R' S) ⊗ₘ 𝟙 S')) ((assoc (R ⊗ R') S S') ≫ (assoc R R' (S ⊗ S'))) ((assocInv R R' (S ⊗ S')) ≫ (assocInv (R ⊗ R') S S')))).symm ≪≫ ((whiskerRightIso (whiskerLeftIso (((𝟙 R ⊗ₘ (assocInv R' S S')) ≫ (assocInv R (R' ⊗ S) S')) ≫ ((assocInv R R' S) ⊗ₘ 𝟙 S')) ((pentagonator R R' S S')).symm) ((assocInv R R' (S ⊗ S')) ≫ (assocInv (R ⊗ R') S S'))) ≪≫ ((whiskerRightIso ((α_ ((𝟙 R ⊗ₘ (assocInv R' S S')) ≫ (assocInv R (R' ⊗ S) S')) ((assocInv R R' S) ⊗ₘ 𝟙 S') (((assoc R R' S) ⊗ₘ 𝟙 S') ≫ ((assoc R (R' ⊗ S) S') ≫ (𝟙 R ⊗ₘ (assoc R' S S'))))) ≪≫ ((whiskerLeftIso ((𝟙 R ⊗ₘ (assocInv R' S S')) ≫ (assocInv R (R' ⊗ S) S')) (((α_ ((assocInv R R' S) ⊗ₘ 𝟙 S') ((assoc R R' S) ⊗ₘ 𝟙 S') ((assoc R (R' ⊗ S) S') ≫ (𝟙 R ⊗ₘ (assoc R' S S'))))).symm ≪≫ ((whiskerRightIso ((tensorRightComp (assocInv R R' S) (assoc R R' S) S') ≪≫ ((trIso (assocCounit R R' S) S') ≪≫ ((tensorFun B).mapId ((R ⊗ (R' ⊗ S)), S')))) ((assoc R (R' ⊗ S) S') ≫ (𝟙 R ⊗ₘ (assoc R' S S')))) ≪≫ (λ_ ((assoc R (R' ⊗ S) S') ≫ (𝟙 R ⊗ₘ (assoc R' S S'))))))) ≪≫ ((α_ (𝟙 R ⊗ₘ (assocInv R' S S')) (assocInv R (R' ⊗ S) S') ((assoc R (R' ⊗ S) S') ≫ (𝟙 R ⊗ₘ (assoc R' S S')))) ≪≫ ((whiskerLeftIso (𝟙 R ⊗ₘ (assocInv R' S S')) (((α_ (assocInv R (R' ⊗ S) S') (assoc R (R' ⊗ S) S') (𝟙 R ⊗ₘ (assoc R' S S')))).symm ≪≫ ((whiskerRightIso (assocCounit R (R' ⊗ S) S') (𝟙 R ⊗ₘ (assoc R' S S'))) ≪≫ (λ_ (𝟙 R ⊗ₘ (assoc R' S S')))))) ≪≫ ((tensorLeftComp R (assocInv R' S S') (assoc R' S S')) ≪≫ ((tlIso R (assocCounit R' S S')) ≪≫ ((tensorFun B).mapId (R, (R' ⊗ (S ⊗ S')))))))))) ((assocInv R R' (S ⊗ S')) ≫ (assocInv (R ⊗ R') S S'))) ≪≫ (λ_ ((assocInv R R' (S ⊗ S')) ≫ (assocInv (R ⊗ R') S S'))))))))))))))))) ≪≫ (((whiskerLeftIso (assoc R (R' ⊗ S) S') (α_ (𝟙 R ⊗ₘ (assoc R' S S')) (assocInv R R' (S ⊗ S')) (assocInv (R ⊗ R') S S')))).symm ≪≫ ((α_ (assoc R (R' ⊗ S) S') ((𝟙 R ⊗ₘ (assoc R' S S')) ≫ (assocInv R R' (S ⊗ S'))) (assocInv (R ⊗ R') S S'))).symm)) (assoc (R ⊗ R') S S')) ≪≫ ((α_ ((assoc R (R' ⊗ S) S') ≫ ((𝟙 R ⊗ₘ (assoc R' S S')) ≫ (assocInv R R' (S ⊗ S')))) (assocInv (R ⊗ R') S S') (assoc (R ⊗ R') S S')) ≪≫ ((whiskerLeftIso ((assoc R (R' ⊗ S) S') ≫ ((𝟙 R ⊗ₘ (assoc R' S S')) ≫ (assocInv R R' (S ⊗ S')))) (((assocCounit (R ⊗ R') S S')).symm).symm) ≪≫ (ρ_ ((assoc R (R' ⊗ S) S') ≫ ((𝟙 R ⊗ₘ (assoc R' S S')) ≫ (assocInv R R' (S ⊗ S')))))))) := by
  ext
  simp only [cyclicShiftMirrorPentR0, varSrcLast, varTgtFirst, varSrcFirst, varTgtLast, pentRev, fullMate, compCounit₂, compUnit₂,
    whiskerRightEquivCounit, whiskerLeftEquivCounit, whiskerLeftEquivUnit, trIso, tlIso, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Explicit

/-- `cyclicShiftMirrorPentR0` is a bookkeeping cell. -/
theorem cyclicShiftMirrorPentR0W_rebr (R R' S S' : Obj B) :
    (cyclicShiftMirrorPentR0 R.eval R'.eval S.eval S'.eval : (wPentR0mSrc R R' S S').eval ≅ (wPentR0mTgt R R' S S').eval) =
      rebr (wPentR0mSrc R R' S S') (wPentR0mTgt R R' S S') (id rfl) := by
  rw [cyclicShiftMirrorPentR0_eq_chain]
  exact (rebr_eq_cell (cPentR0m R R' S S') (id rfl)).symm

end

end BraidedMonoidalBicategory

end Cattrace
