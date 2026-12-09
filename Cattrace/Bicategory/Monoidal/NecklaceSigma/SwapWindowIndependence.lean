import Cattrace.Bicategory.Monoidal.NecklaceSigma.LayoutIndependence
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Formal
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.Bricks
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.Steps
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.StepsD7a
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.StepsD7b
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.Cancel

/-!
# Layout independence of the swap cell, II: the generic statement over the formal carrier (`lem_sigma_swap_layout_independence`, B4 + B6)

Statement skeleton (G2 worker s2core, 2026-11-12; named sorries with their proofs in words, dag/nodes/lem_sigma_swap_layout_independence.json
B0–B6). Part I, the elementary identity (Σ-b) in the kit's letters, is `Cattrace.Bicategory.Monoidal.NecklaceSigma.LayoutIndependence`
(G3 hand LB, landed 2026-11-12). The carrier: `Cattrace.Bicategory.Monoidal.NecklaceSigma.Formal` — a Σ-move at position `i` from the
spelling `sp` of `ℓ` to the spelling `sp'` of `swapPos ℓ i` is located by a `SwapWindow sp i sp'` (the rest `ρ`, the common prefix and
suffix 1-cells, the two equalities `eval = prefix ≫ standard window ≫ suffix`), and its swap cell is `swapCellSp W` (the standard swap
`(blockInterchange (cell e₁) (placed e₂ ρ)).inv` whiskered between the casts). CLAIMS: (B4) the swap cell does not depend on the window
data; (B6) windows transport along the equality of spellings of one word (S0, `Spelling.eval_eq`) and the swap cell transports to its
`eqToHom`-conjugate; (K) a kit cell read as `prefix ≫ standard window ≫ suffix` IS `swapCellSp` of the window it determines.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **B4, layout independence**: the swap cell of a Σ-move located in two spellings does not depend on the data locating it — two
`SwapWindow`s for the same `(sp, i, sp')` give the same 2-cell. PROOF (node B, B1–B4): the two prefixes (and suffixes) are 1-cells
between the same words, equal by S0; the two standard windows sit at the same `ρ`; a difference in the layouts between the
windows is a composite of casts of OTHER strands' crossings (B2, `braidNat_natural`), of the crossing of the two events' blocks
((Σ-b), `blockInterchange_inv_whiskerRight_braid`), of the kit kind (B3, the `_hom_eq_sigma` rows) and of depth/bracketing/re-nesting
(the D-i..iii casts, strict associativity), each of which moves the standard swap to its `eqToHom`-conjugate; the casts are unique
(`IsCast.ext`). -/
theorem sigma_swap_layout_independent {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W W' : SwapWindow sp i sp') : swapCellSp W = swapCellSp W' := by
  -- D4: the two windows differ by a rest word `d : rest W.ρ ⟶ rest W'.ρ` (a braid word), with inverse `d'`
  obtain ⟨w, hw, hpre⟩ := SwapWindow.prefix_eq W W'
  obtain ⟨w₂, hw₂, hsuf⟩ := SwapWindow.suffix_eq W W'
  have hρ : W.ρ.Nodup := ((IsSpelledBy.tgt_nodup W.prefix_spelled).of_append_right).of_append_right
  have hρ' : W'.ρ.Nodup := ((IsSpelledBy.tgt_nodup W'.prefix_spelled).of_append_right).of_append_right
  set d : tensorStrands I.obj W.ρ ⟶ tensorStrands I.obj W'.ρ :=
    arrWordCell I.obj W.ρ w ≫ eqToHom (congrArg (tensorStrands I.obj) hw) with hd_def
  have hd : IsBraidWord I.obj d := ⟨w, hw, rfl⟩
  have hperm : W'.ρ.Perm W.ρ := by rw [← hw]; exact applyWord_perm W.ρ w
  obtain ⟨w', hw'⟩ := exists_word_of_perm hperm hρ
  set d' : tensorStrands I.obj W'.ρ ⟶ tensorStrands I.obj W.ρ :=
    arrWordCell I.obj W'.ρ w' ≫ eqToHom (congrArg (tensorStrands I.obj) hw') with hd'_def
  have hd' : IsBraidWord I.obj d' := ⟨w', hw', rfl⟩
  have hdd : d ≫ d' = 𝟙 _ := IsBraidWord.eq_of_nodup hρ (hd.comp hd') (IsBraidWord.id _ _)
  set d₂ : tensorStrands I.obj W.ρ ⟶ tensorStrands I.obj W'.ρ :=
    arrWordCell I.obj W.ρ w₂ ≫ eqToHom (congrArg (tensorStrands I.obj) hw₂) with hd₂_def
  have hd₂ : IsBraidWord I.obj d₂ := ⟨w₂, hw₂, rfl⟩
  have hd'd₂ : d' ≫ d₂ = 𝟙 _ := IsBraidWord.eq_of_nodup hρ' (hd'.comp hd₂) (IsBraidWord.id _ _)
  -- D2: the rest words are cast partners of both events
  have h₁ : IsCastIso (blockInterchange (I.cell (ℓ i.castSucc)) (𝟙 (tensorStrands I.obj (r.inputs (ℓ i.succ))) ⊗ₘ d)) :=
    isCast_blockInterchange_id_tensorHom_snd_of _ (isCast_blockInterchange_of_isBraidWord _ hd)
  have h₂ : IsCastIso (blockInterchange (I.cell (ℓ i.castSucc)) (𝟙 (tensorStrands I.obj (r.outputs (ℓ i.succ))) ⊗ₘ d')) :=
    isCast_blockInterchange_id_tensorHom_snd_of _ (isCast_blockInterchange_of_isBraidWord _ hd')
  have h₃ : IsCastIso (blockInterchange (I.cell (ℓ i.succ)) d) := isCast_blockInterchange_of_isBraidWord _ hd
  -- D3: the standard swap at `W.ρ` is the standard swap at `W'.ρ` conjugated by the rest words, up to casts
  have hS5 := standardSwap_restWord_castConj I (ℓ i.castSucc) (ℓ i.succ) d d' hdd h₁ h₂ h₃
  -- the prefixes and suffixes of the two windows
  have hpre' : W'.prefix_ = W.prefix_ ≫ restIn I (ℓ i.castSucc) (ℓ i.succ) d := by rw [hpre, restIn_eq_nested]
  have hsuf' : W'.suffix_ = restOut I (ℓ i.castSucc) (ℓ i.succ) d' ≫ W.suffix_ := by
    rw [hsuf, ← restOut_eq_nested, ← Category.assoc, restOut_comp, hd'd₂, restOut_id, Category.id_comp]
  -- both swap cells are cast-conjugates of the same cell
  obtain ⟨p, q, e⟩ := hS5
  unfold swapCellSp
  refine CastConj.ext (W := W.prefix_ ◁ (restIn I (ℓ i.castSucc) (ℓ i.succ) d ◁
      ((standardSwap I (ℓ i.castSucc) (ℓ i.succ) W'.ρ ▷ restOut I (ℓ i.castSucc) (ℓ i.succ) d') ▷ W.suffix_))) ?_ ?_
  · rw [e, Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
    refine CastConj.comp_left (IsCast.eqToHom _) (CastConj.comp_right ?_ (IsCast.eqToHom _))
    refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.eqToHom _) _))
      (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.eqToHom _) _)))
    exact CastConj.whiskerLeft _ (castConj_whisker_assoc _ _ _)
  · refine CastConj.comp_left (IsCast.eqToHom _) (CastConj.comp_right ?_ (IsCast.eqToHom _))
    have c12 : CastConj ((standardSwap I (ℓ i.castSucc) (ℓ i.succ) W'.ρ ▷ restOut I (ℓ i.castSucc) (ℓ i.succ) d') ▷ W.suffix_)
        (standardSwap I (ℓ i.castSucc) (ℓ i.succ) W'.ρ ▷ W'.suffix_) :=
      CastConj.trans (castConj_whiskerRight_congr _ hsuf'.symm) (castConj_whiskerRight_comp _ _ _)
    have c34 : CastConj (W.prefix_ ◁ (restIn I (ℓ i.castSucc) (ℓ i.succ) d ◁
          ((standardSwap I (ℓ i.castSucc) (ℓ i.succ) W'.ρ ▷ restOut I (ℓ i.castSucc) (ℓ i.succ) d') ▷ W.suffix_)))
        (W'.prefix_ ◁ ((standardSwap I (ℓ i.castSucc) (ℓ i.succ) W'.ρ ▷ restOut I (ℓ i.castSucc) (ℓ i.succ) d') ▷ W.suffix_)) :=
      CastConj.trans (castConj_whiskerLeft_congr hpre'.symm _) (castConj_comp_whiskerLeft _ _ _)
    exact CastConj.trans (CastConj.whiskerLeft _ c12) c34

/-- **B6, transport of a window** to other spellings of the same two words: the equalities transfer through S0 (`Spelling.eval_eq`);
the rest, prefix and suffix are kept. -/
def SwapWindow.transport {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W : SwapWindow sp i sp') (sq : Spelling I ℓ) (sq' : Spelling I (swapPos ℓ i)) : SwapWindow sq i sq' where
  ρ := W.ρ
  prefix_ := W.prefix_
  suffix_ := W.suffix_
  prefix_spelled := W.prefix_spelled
  suffix_spelled := W.suffix_spelled
  disj₁ := W.disj₁
  disj₂ := W.disj₂
  eval_first := (Spelling.eval_eq sq sp).trans W.eval_first
  eval_second := (Spelling.eval_eq sq' sp').trans W.eval_second

/-- **B6, transport of a window along GIVEN equalities of the spellings' 1-cells** (the cores' `eL*`/`eR*` hypotheses are such
equalities; G3's request of 2026-11-17): no S0 needed, the rest, prefix and suffix are kept. -/
def SwapWindow.transportOfEq {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W : SwapWindow sp i sp') (sq : Spelling I ℓ) (sq' : Spelling I (swapPos ℓ i)) (h : sq.eval = sp.eval) (h' : sq'.eval = sp'.eval) :
    SwapWindow sq i sq' where
  ρ := W.ρ
  prefix_ := W.prefix_
  suffix_ := W.suffix_
  prefix_spelled := W.prefix_spelled
  suffix_spelled := W.suffix_spelled
  disj₁ := W.disj₁
  disj₂ := W.disj₂
  eval_first := h.trans W.eval_first
  eval_second := h'.trans W.eval_second

/-- **B6, the swap cell of a transport along given equalities is the `eqToHom`-conjugate** (by definition, `eqToHom_trans`). -/
theorem swapCellSp_transportOfEq {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W : SwapWindow sp i sp') (sq : Spelling I ℓ) (sq' : Spelling I (swapPos ℓ i)) (h : sq.eval = sp.eval) (h' : sq'.eval = sp'.eval) :
    swapCellSp (W.transportOfEq sq sq' h h') = eqToHom h ≫ swapCellSp W ≫ eqToHom h'.symm := by
  simp only [swapCellSp, SwapWindow.transportOfEq, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- **B6, the swap cell transports to its `eqToHom`-conjugate** (the eqToHom segments between the Σ cells of a core, re-nesting
included, are of this kind): immediate from the definitions by `eqToHom_trans`. -/
theorem swapCellSp_transport {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W : SwapWindow sp i sp') (sq : Spelling I ℓ) (sq' : Spelling I (swapPos ℓ i)) :
    swapCellSp (W.transport sq sq') = eqToHom (Spelling.eval_eq sq sp) ≫ swapCellSp W ≫ eqToHom (Spelling.eval_eq sp' sq') := by
  simp only [swapCellSp, SwapWindow.transport, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- **(K), the reading lemma**: a 2-cell between the two spellings' 1-cells that is spelled as `prefix ◁ standard swap ▷ suffix` between
the window's casts IS the swap cell of that window (by definition). The kit rows `srcBottomPast_hom_eq_sigma`, `sinkBottomPast_hom_eq_sigma`,
`srcEmptyPast_hom_eq_sigma`, `sinkTopEmptyPast_hom_eq_sigma`, `srcTopPastCore_hom_eq_sigma`, `blockInterchange_hom_eq_interchanger_inv`,
`braidNat_hom_eq_blockInterchange` (G3's module; G1's `stbs_braidNat_hom_eq` states the same fact — one is cited, none restated), and the mixed
`sink_src_swap_core` (JumpCross), `src_src_swap_core` (SrcSrcSwap, kept) put each kit swap cell in this form. -/
theorem eq_swapCellSp_of_spelled {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp' : Spelling I (swapPos ℓ i)}
    (W : SwapWindow sp i sp') {θ : sp.eval ⟶ sp'.eval}
    (h : θ = eqToHom W.eval_first ≫ (W.prefix_ ◁ (standardSwap I (ℓ i.castSucc) (ℓ i.succ) W.ρ ▷ W.suffix_)) ≫
      eqToHom W.eval_second.symm) : θ = swapCellSp W := h

/-- **B4 for the inverse spelling**: the swap cell read backwards (`Σ(b, a)` after `Σ(a, b)`) is the inverse — the cancellation of
node A's S4; `h` is the equality of the two spellings of `ℓ` (`swapPos (swapPos ℓ i) i = ℓ`, S0). -/
theorem swapCellSp_comp_swapCellSp {I : Interp r B} {ℓ : Order n} {sp : Spelling I ℓ} {i : Pos n} {sp₁ : Spelling I (swapPos ℓ i)}
    {sp₂ : Spelling I (swapPos (swapPos ℓ i) i)} (W : SwapWindow sp i sp₁) (W' : SwapWindow sp₁ i sp₂) (h : sp.eval = sp₂.eval) :
    swapCellSp W ≫ swapCellSp W' = eqToHom h := by
  -- B4 identifies `W'` with the inverse window of `W` (same rest, prefix ≫ block braid, block braid ≫ suffix)
  rw [sigma_swap_layout_independent W' (W.inv h)]
  -- the composite is a cast: the cancellation core D7d whiskered by `W`'s prefix and suffix, between casts
  refine IsCast.eq_of ?_ h
  unfold swapCellSp SwapWindow.inv
  dsimp only
  simp only [Category.assoc]
  refine IsCast.comp (IsCast.eqToHom _) ?_
  have key := swapCancel_whisker_isCast I (swapPos_castSucc ℓ i).symm (swapPos_succ ℓ i).symm W.ρ W.prefix_ W.suffix_
    (κ := eqToHom W.eval_second.symm ≫ eqToHom (W.inv h).eval_first) (IsCast.comp (IsCast.eqToHom _) (IsCast.eqToHom _))
  have hfin := IsCast.comp key (IsCast.eqToHom (W.inv h).eval_second.symm)
  dsimp only [SwapWindow.inv] at hfin
  simpa only [Category.assoc] using hfin

end Cattrace.MonoidalBicategory.NecklaceSigma
