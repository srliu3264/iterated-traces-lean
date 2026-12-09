import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter6
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink

/-! # `XiCoreL_S1Transport.Shapes_stmt`: the two generic letter shapes of the transport (T), W and Z (statements)

STATEMENT MODULE (G3 worker a450e, 2026-10-27 08:40Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt`;
no `sorry`: the two theorems `xcLS1_t_W_sq` and `xcLS1_t_Z_sq` moved to the one-sorry modules `ShapeW_stmt` and `ShapeZ_stmt`, which import this one, since the helper modules of their proofs import this one (split of 2026-10-30); every helper `xcLS1_t…`). Piece A (one hand per shape) replaces a `sorry`; piece B
instantiates a shape at a station letter (W: letters 5 and 2; Z: letters 3 and 1) and reshapes the station letter to the template. The shape
is the one of `HoleFree.xcLS1_t_holeFree_sq` and of the letter statements `Letterk_stmt`: G4's generic brick (`sinkAcrossWg F Z₁ Z₂ W T`,
BrickSlideNat; `sinkAcrossZF F Z W T E E'`, BrickNatSink) equals the transport-and-erase square of the template hole-word, inverted,
between the pair-grouping bookkeeping `rebr`, the sink forms (`xcLS1_tSinkBr`, `xcLS1_tSinkDk`, Tools) and the merge into G4's sink — with
the idle strands' unit constraints as parameters.

## Conventions (the instantiation recipe of piece B)
* The rest strands after the hole form a generic `T : Obj B` (G4 writes `T.eval`); the hole-word side carries an idle 1-cell
  `e : T.eval ⟶ T.eval` with `ι : e ≅ 𝟙 T.eval`. At a station, `e := Obj.hom F Th` and `ι := Obj.homIdIso (unitObj B) Th` for the
  station's rest `Th : Obj (Option B)` (hole-free, `xcLS1_tRhk`); `Obj.hom F (atom (some P)) = 𝟙 P`, `Obj.hom F (s ⊗ t) = s.hom F ⊗ₘ t.hom F`,
  `Obj.eraseHom Th = Obj.hom F Th` (hole-free `Th`), `Obj.homIdIso I (P ⊗ t) = xcLS1_tιCons P (Obj.homIdIso I t)`,
  `Obj.homIdIso I (s ⊗ t) = xcLS1_tιTens (homIdIso I s) (homIdIso I t)` — all by `rfl` on a concrete station.
* The hole-word side is written out: `𝕋` (the transport) and `𝔼` (the unit removal) are the `compNat` pastings of the template's
  sub-letter squares in the template's nesting, and they ARE the unfoldings of `Word.transport`/`Word.eraseNat` on the template:
  - W (`xcLS1_tWtpl Z₁ Z₂ W Th`, bundle `(u ⊗ W)`, 7 letters `Z₁ ◁ Z₂ ◁ a•(u,W,T)`, `a•(Z₁,Z₂,(u W) T)`, `a•((Z₁ Z₂),(u W),T)`,
    `b((Z₁ Z₂),(u W)) ▷ T`, `a((u W),(Z₁ Z₂),T)`, `a(u,W,(Z₁ Z₂) T)`, `u ◁ W ◁ a(Z₁,Z₂,T)`, nested `(((t₁ ⬝ t₂) ⬝ t₃) ⬝ t₄) ⬝ (t₅ ⬝ (t₆ ⬝ t₇))`):
    `Word.transport F (xcLS1_tWtpl Z₁ Z₂ W Th) = xcLS1_tW𝕋 Z₁ Z₂ W F (Obj.hom F Th)` and
    `Word.eraseNat (xcLS1_tWtpl Z₁ Z₂ W Th) _ _ = xcLS1_tW𝔼 Z₁ Z₂ W (Obj.eraseHom Th)` by `rfl` (`T := Th.fill I`). CHECKED at letter 5
    (`ProbeW2.lean`, 14 s): with `Th := A* A A* A A*` (`xcLS1_tT5h`) and `L5g := xcLS1_tWtpl A A* A Th`, these two, `L5g.src/tgt = L5.src/tgt`,
    `g1eBSinkWAcross4 d M N P = sinkAcrossWg d.coevDual A A* A T.eval`, `xcLS1_tG5 d = xcLS1_tWcross A A* A A* A T`,
    `xcLS1_tF5 d = xcLS1_tWcross' A A* A T`, `xcLS1_tAIn5w/4w d = xcLS1_tWAIn₁/₀ …`, `xcLS1_tM4 d = xcLS1_tWM₀ A A* A d.coevDual`,
    `xcLS1_tσ5 d = xcLS1_tSinkBr d.coevDual (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A* ⊗ₘ e))) (ιCons A (ιCons A (ιCons A* ι)))`,
    `xcLS1_tσ4 d = xcLS1_tSinkD2 A A* d.coevDual (𝟙 A ⊗ₘ e) (ιCons A ι)` — all `rfl`. So `xcLS1_tLet5` is `xcLS1_t_W_sq` at these
    arguments plus the reshaping of the 9-letter station word `xcLS1_tL5` to the 7-letter `L5g` (below). Letter 2 is the same under
    `tlComp₂₂ A` (`Z₁ Z₂ := A* A`, `W := A`, `Th := A* A* A* A`), with `tlComp₂₂_eq_whiskerNatLeft` and `compNat_whiskerLeft`.
  - Z (`xcLS1_tZtplh W Zh Th Znh Zn'h Ewh E'wh`, bundle `(u ⊗ Z)`, the nesting words lifted to `Option B`, 7 letters `u ◁ Ewh`,
    `a•(u,Z,W T)`, `a•((u Z),W,T)`, `b((u Z),W) ▷ T`, `a(W,(u Z),T)`, `W ◁ a(u,Z,T)`, `W ◁ u ◁ E'wh`, nested `(((t₁ ⬝ t₂) ⬝ t₃) ⬝ t₄) ⬝ (t₅ ⬝ (t₆ ⬝ t₇))`
    with `t₆ ⬝ t₇` under one `W ◁`): `Word.transport F (xcLS1_tZtplh …) = xcLS1_tZ𝕋 W Ew E'w F (Zh.hom F) (Th.hom F) (Znh.hom F) (Zn'h.hom F)
    (Word.transport F Ewh) (Word.transport F E'wh)` by `rfl` (`Z := Zh.fill I`, …, `Ew := Ewh.fill I`), likewise `Word.eraseNat … =
    xcLS1_tZ𝔼 W Ew E'w (Zh.eraseHom) … (Word.eraseNat Ewh _ _) (Word.eraseNat E'wh _ _)`; then the hole-free `Ewh`:
    `Word.transport F Ewh = Word.transport (𝟙 I) Ewh` and `Word.eraseNat Ewh _ _ = Word.transport (𝟙 I) Ewh` by `rfl` (`show`), and
    `Word.transport_id` turns both into `unitSwapIso (Obj.homIdIso I Znh) (Obj.homIdIso I _) Ew.eval`, which is how the statement writes them.
    (Not probed on letter 3 by me; a3502 has `L3g` — if its `L3g` is not G4-shaped, i.e. not `xcLS1_tZtplh` at letter 3's data, its
    endpoints still agree and the reshaping below applies between the two.) Letter 3: `W := A*`, `Z := A A* A A*`, `T := A* A`,
    `Zn := A A* A A* A* A* A`, `Zn' := A A* A A* A* A`, `Ew`, `E'w` the nestings of `g1eBSinkZAcross2` (BricksB l.499: the `E`, `E'` of its
    `sinkAcrossZ`), all under `tlComp₂₂ A`; letter 1: `W := A`, `Z := A A*`, `T := A* A* A`, under `tlComp₂₂ A (tlComp₂₂ A* ·)`.
* The ten-strand words of the statement: `xcLS1_tWcross`/`xcLS1_tZcross` (G4's letter; eval = the brick's `cross` by `rfl`), `…cross'`
  (fired; `cross'`), `…tplσ` (the template with the pair substituted for the hole, as the word `((tpl.subst pair).fill I)`), `…tplI`
  (`tpl.fill I`), `…tplE` (`tpl.erase`, with `Word.id` where a letter moved the lone hole and the `u ◁` dropped); the braid equalities
  `xcLS1_tW_br`, `xcLS1_tW_brE`, `xcLS1_tZ_br`, `xcLS1_tZ_brE` are proved here (`simp` on `Word.braidsAux`; generic `T`, `Ew`, `E'w`).
* Reshaping a station letter `L` to the template `Lg` (piece B): `xcLS1_t_squarePaste_rebr` (Letter6; `squarePaste (transport F L) (eraseNat L)
  = wl (rebr L.erase Lg.erase) ≪≫ squarePaste (transport F Lg) (eraseNat Lg) ≪≫ wr (rebr (L.fill X) (Lg.fill X)).symm`, braid equalities
  by `simp` as `Letter6.xcLS1_tL6_br_*`), the `fill`-level `rebr` carried to the ten strands by `rebr_subst` (accepted leaf), the bookkeeping
  folded into the letter statement's two `rebr`s by `rebr_trans`, `rebr_compL`/`rebr_compR`, `rebr_whiskerL` (`xcLS1_tLkσ` vs `tplσ`: a
  `rebr`, braids equal).

## Route for piece A, W (`xcLS1_t_W_sq`)
`sinkAcrossWg F Z₁ Z₂ W T = (compNat (compNat (compNat (sinkAcrossB1g F Z₁ Z₂ W T) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W) (𝟙 T)))
(whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W)) (𝟙 T))) (compNat (assocNat (sinkAtF F W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T)) (sinkAcrossB7g F Z₁ Z₂ W T))).symm`
by definition (`sinkAcrossWg_eq_core`: `srcAcrossCore` of the two ends). The right-hand side is `(α_).symm ≪≫ wr (rebr …) ≪≫ α_ ≪≫ wl AIn₀
(wl tplσ σ_tgt.symm ≪≫ (squarePaste 𝕋 𝔼).symm ≪≫ wr σ_src tplE ≪≫ wl S_src (rebr tplE cross')) ≪≫ (α_).symm ≪≫ wr M₀ cross'`, and
`(squarePaste 𝕋 𝔼).symm = compNat 𝕋.symm 𝔼.symm` (`xcLS1_t_squarePaste_symm`); 𝕋, 𝔼 are themselves `compNat` nests in the same
bracketing as G4's four factors (`compNat_assoc`/`compNat_assoc'` and `compNat_squarePaste` (SrcCarry) to move between the two nestings).
Work letter by letter, keeping the letters abstract (`compNat_conj_upper/lower/middle/first/last`, `compNat_sandwich`, `compNat_unitSwap`,
`IsModif` + `compNat_isModif`):
1. The three middle squares. `sinkAtF F W = a•_{y₁,y₂,W} ⊙ ((F ⊗ U_W) ⊙ L_W)`; split by `assocInvNat_comp` (second argument),
   `braidNat_comp` (second argument: the sink is the SECOND argument of `b_{(Z₁ Z₂),(u W)}`), `assocNat_comp` (first argument)
   (SlotRemovalSteps l.1436–1491). The `a•_{y₁,y₂,W}`-squares (`assocInvNat (U ⊗ U) (a• ⊗? …)`, `braidNat (U_{Z₁} ⊗ U_{Z₂}) a•`, `assocNat a• (U ⊗ U) U`)
   are the bookkeeping of `(y₁ ⊗ y₂) ⊗ W ↔ y₁ ⊗ (y₂ ⊗ W)`: `xcLS1_t_braidNatL_eq_rebr` (braid-free word, Tools), `xcLS1_t_assocInvNatR/M_eq_rebr`,
   `assocNat_id_id_eq_rebr`, folded with the pentagons of `srcNestInv`/`srcNest` into the statement's first `rebr` (`rebr_trans`, `rebr_compL`,
   `rebr_whiskerR`). The `(F ⊗ U_W)`-squares are 𝕋's `T₃ = assocInvNat (U ⊗ U) (F ⊗ U_W) e`, `T₄ = braidNat (U ⊗ U) (F ⊗ U_W) ▷ e`,
   `T₅ = assocNat (F ⊗ U_W) (U ⊗ U) e` at `e` instead of `U_T`: `assocInvNat_natural_third`/`assocInvNat_natural`, `braidNat_natural`
   (BraidingNaturality), `assocNat_natural` with `ι`, or `whiskerNatRight_conj_strand` (SinkWalk) for the idle `T`; the unit constraints
   cancel in pairs (`xcLS1_t_*_inv_hom(_assoc)`, HoleFree). The `L_W`-squares are 𝔼's `E₃ E₄ E₅` at `(U_I ⊗ U_W) ⊙ L_W` instead of `L_W`
   (`assocInvNat_comp`/`braidNat_comp`/`assocNat_comp` once more; the `U_I ⊗ U_W` squares are unit swaps: `compNat_unitSwap`, `braidNat_id_id`).
2. The first end. `sinkAcrossB1g = wr (tlComp₁₂ Z₁ (tlComp₁₂ Z₂ (sinkRegroup F W T))) (a•_{Z₁,Z₂,W T}) ≪≫ α_ ≪≫ wl (U ⊗ (U ⊗ srcNestInv))
   (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (sinkAtF F W ⊗ₘ 𝟙 T)) ≪≫ (α_).symm` (BrickSlideNat l.73). `sinkRegroup F W T` (NecklaceSinkMoves l.47:
   `a•_{y₁,y₂,W T} ⊙ (F ⊗ U) ⊙ L ≅ srcNestInv ⊙ (sinkAtF F W ⊗ U_T)`) is the pentagon of `srcNestInv` vs `a•_{(y₁ y₂),W,T}` (bookkeeping,
   first `rebr`), `assocInvNat F (𝟙 W) (𝟙 T)` (𝕋's `T₁` under `Z₁ ◁ Z₂ ◁`, at `U_T` vs `e`), the tensorator `tensorRightComp₃` of the three
   sink letters and `leftTwoUnitorAssocInv W T` (= 𝔼's `E₁`: `Word.eraseTriL W T` and `Word.eraseTensR (U ⊗ U) L_W e`, `ρ_`, up to `ι`).
   `assocInvNat (𝟙 Z₁) (𝟙 Z₂) (sinkAtF F W ⊗ 𝟙 T)`: `assocInvNat_comp` (third argument, after the tensorator `eraseTensR`/`tensorRightComp₃`
   splits `sinkAtF ⊗ U_T` into three) → the `a•`-bookkeeping, 𝕋's `T₂ = assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((F ⊗ U_W) ⊗ e)` and 𝔼's
   `E₂ = assocInvNat (𝟙 Z₁) (𝟙 Z₂) (((U_I ⊗ U_W) ⊙ L_W) ⊗ e)`. `σ_src = xcLS1_tSinkD2 Z₁ Z₂ F (U_W ⊗ e) (ιCons W ι)` and
   `M₀ = tensorLeftComp Z₁ ≪≫ tlIso Z₁ (tensorLeftComp Z₂)` absorb the `tlComp₁₂`s (`tlComp₂₂_eq_whiskerNatLeft`, `tlComp₂₂_eq_tlComp₁₂`).
3. The last end. `sinkAcrossB7g = wr (map₂Iso (prod (refl (sinkAtF F W)) (tensorIdLeft Z₁ Z₂ (𝟙 T) ≪≫ mapId))) _ ≪≫ (λ_).symm ≪≫
   wr (srcNestCounit y₁ y₂ W ((Z₁ Z₂) T)).symm _ ≪≫ α_ ≪≫ wl (srcNest …) ((α_).symm ≪≫ wr (sinkRegroup F W ((Z₁ Z₂) T)).symm (U_W ⊗ a_{Z₁,Z₂,T})
   ≪≫ (sinkBottomPast F (U_W ⊗ a_{Z₁,Z₂,T})).symm) ≪≫ (α_).symm ≪≫ wr (α_ ≪≫ wl (a_{y₁,(y₂ W),…}) (tensorLeftComp y₁ (a_{y₂,W,…}) (U ⊗ (U ⊗ a))))
   (sinkAtF F (W (Z₁ (Z₂ T))))` (BrickSlideNat l.85). `tensorIdLeft Z₁ Z₂ (𝟙 T) ≪≫ mapId` is the unit constraint `(U ⊗ U) ⊗ U ≅ U`
   (= `ιCons`/`ιTens` at `e := U`); `srcNestCounit` (`srcNest ⊙ srcNestInv ≅ U`, the two `assocUnit`s) is bookkeeping (first `rebr`,
   with the pentagon of `a(u,W,…) ⬝ u ◁ W ◁ a` vs `srcNest`); `sinkRegroup⁻¹` gives 𝕋's `T₆ = assocNat F (𝟙 W) ((U ⊗ U) ⊗ e)` and 𝔼's `E₆`
   (`leftTwoUnitor W ((Z₁ Z₂) T)`, `eraseTensR`); `sinkBottomPast F (U_W ⊗ a_{Z₁,Z₂,T})` is HoleFree's shape (`xcLS1_t_holeFree_sq` at
   `g := U_W ⊗ a_{Z₁,Z₂,T}`, `ι := ιCons W (ιTens (ιTens …) ι)`, `ι' := ιCons W (ιCons Z₁ (ιCons Z₂ ι))`): its `whiskerNatLeft F (unitSwapIso ι ι' g)`
   is 𝕋's `T₇ = u ◁ W ◁ assocNat (𝟙 Z₁) (𝟙 Z₂) e` up to `whiskerNatLeft_unitSwapIso`/`compNat_unitSwap` and `assocNat_id_id_eq_rebr`
   (bookkeeping: the pentagon is absorbed in the first `rebr`; what remains is the unit swap of `a_{Z₁,Z₂,T}`), and its erase part
   (`α ≪≫ wl (lunitNat g).symm ≪≫ α⁻¹ ≪≫ wr (whiskerNatLeft (𝟙 I) (unitSwapIso ι ι' g)) ≪≫ α`) is 𝔼's `E₇` likewise;
   `σ_tgt = xcLS1_tSinkBr F (U_W ⊗ (U ⊗ (U ⊗ e))) (ιCons W (ιCons Z₁ (ιCons Z₂ ι)))` is the sink form of HoleFree's statement.
4. Finish: `ext; simp only [compNat_hom, squarePaste_hom, …, Category.assoc, whiskerLeft_comp, comp_whiskerRight]`, then the
   `xcLS1_t_*_inv_hom(_assoc)` cancellations (HoleFree) and `bicategory` for the pure coherence; `bicategory` does not see
   `whisker_exchange` or the tensorator — pair those by hand (`IsModif`-level lemmas: `whiskerNatRight_conj_edges`, `whiskerNatLeft_conj_upper`).

## Route for piece A, Z (`xcLS1_t_Z_sq`)
`sinkAcrossZF F Z W T E E' = (compNat (compNat (compNat (sinkAcrossZ1F F Z W T E) (assocInvNat (sinkAtF F Z) (𝟙 W) (𝟙 T)))
(whiskerNatRight (braidNat (sinkAtF F Z) (𝟙 W)) (𝟙 T))) (compNat (assocNat (𝟙 W) (sinkAtF F Z) (𝟙 T)) (sinkAcrossZ7F F Z W T E'))).symm`
by definition (`sinkAcrossZF_eq_core`: `srcAcrossCore (sinkAcrossZ1F …) (sinkAcrossZ7F …)`, BrickNatSink l.322, ZsRenest l.224). The right-hand
side as for W (here `M` only at the end station: `wl cross (tensorLeftComp W …).symm` in front; `σ_src = xcLS1_tSinkBr F en ιn` at depth 0,
`σ_tgt = xcLS1_tSinkD1 W F en' ιn'`).
1. The three middle squares at `sinkAtF F Z = a•_{y₁,y₂,Z} ⊙ ((F ⊗ U_Z) ⊙ L_Z)`, the sink now the FIRST argument of `a•`, `b`, and the second
   of `a_{W,·,T}`: `assocInvNat_comp` (first argument), `braidNat_comp` (first argument), `assocNat_comp` (second argument). The `a•_{y₁,y₂,Z}`
   squares are bookkeeping (as in W; `(y₁ ⊗ y₂) ⊗ Z ↔ y₁ ⊗ (y₂ ⊗ Z)`, folded into the first `rebr`); the `(F ⊗ U_Z)`-squares are 𝕋's
   `assocInvNat (F ⊗ eZ) (𝟙 W) eT`, `braidNat (F ⊗ eZ) (𝟙 W) ▷ eT`, `assocNat (𝟙 W) (F ⊗ eZ) eT` at `eZ, eT` instead of `U_Z, U_T`
   (`assocInvNat_natural`, `braidNat_natural`, `assocNat_natural`, `whiskerNatRight_conj_strand` with `ιZ`, `ιT`); the `L_Z`-squares are 𝔼's
   `assocInvNat ((U_I ⊗ eZ) ⊙ L_Z) (𝟙 W) eT`, `braidNat ((U_I ⊗ eZ) ⊙ L_Z) (𝟙 W) ▷ eT`, `assocNat (𝟙 W) ((U_I ⊗ eZ) ⊙ L_Z) eT`: split once more
   (`U_I ⊗ eZ` is a unit swap: `compNat_unitSwap`, `xcLS1_tιCons`-type constraints cancel).
2. The first end. `sinkAcrossZ1F F Z W T E = (sinkBottomPast F E).symm ≪≫ wl (U ⊗ (U ⊗ E)) (sinkRegroup F Z (W T)) ≪≫ (α_).symm ≪≫
   wr ((α_).symm ≪≫ wr (tensorLeftComp y₁ (U ⊗ E) a•_{y₂,Z,W T}) a•_{y₁,(y₂ Z),W T}) (sinkAtF F Z ⊗ U_{W T}) ≪≫ wl _ (tensorIdRight (sinkAtF F Z) W T).symm`
   (BrickNatSink l.239). `sinkBottomPast F E` is exactly HoleFree's lemma `xcLS1_t_holeFree_sq F E (ι := ιn) (ι' := xcLS1_tιTens ιZ (ιCons W ιT))`:
   its `whiskerNatLeft F (unitSwapIso ιn ι' E)` is 𝕋's first square and its erase part is 𝔼's first square VERBATIM, its `slotKappaInv`
   is the `a•`-bookkeeping and its two `xcLS1_tSinkBr` are the sink forms at `Zn` (= `σ_src`) and at `Z ⊗ (W ⊗ T)` (cancels against
   `sinkRegroup`'s). `sinkRegroup F Z (W T)`: the pentagon (bookkeeping, first `rebr`: `wl (U ⊗ E) …` vs `a•_{(y₁ y₂),Z,W T}`),
   `assocInvNat F (𝟙 Z) (𝟙 (W T))` = 𝕋's `assocInvNat F eZ (U_W ⊗ eT)` at the units (conjugate by `ιZ`, `ιCons W ιT`), `tensorRightComp₃`
   and `leftTwoUnitorAssocInv Z (W T)` = 𝔼's second square (`Word.eraseTriL Z (W T)`, `eraseTensR (U ⊗ eZ) L_Z (U_W ⊗ eT)`, `ρ_`).
   `tensorIdRight (sinkAtF F Z) W T` is the unit constraint `U_W ⊗ U_T ≅ U_{W T}` (`ιCons W ιT` at `eT := U_T`).
3. The last end. `sinkAcrossZ7F F Z W T E' = tensorLeftComp W _ _ ≪≫ tlWhisk W ((λ_).symm ≪≫ wr (sinkNestCounitF y₁ y₂ Z T).symm _ ≪≫ α_ ≪≫
   wl (sinkNestF y₁ y₂ Z T) ((α_).symm ≪≫ wr (sinkRegroup F Z T).symm E' ≪≫ (sinkBottomPast F E').symm) ≪≫ (α_).symm ≪≫
   wr (α_ ≪≫ wl a_{y₁,(y₂ Z),T} (tensorLeftComp y₁ a_{y₂,Z,T} (U ⊗ E'))) (sinkAtF F Zn')) ≪≫ (tensorLeftComp W _ _).symm` (BrickNatSink l.254):
   everything under `W ◁` — 𝕋's and 𝔼's sixth square are `whiskerNatLeft (𝟙 W) (compNat …)` (`tensorLeftComp`/`tlWhisk` = `tlComp₂₂`,
   `tlComp₂₂_eq_whiskerNatLeft`, `compNat_whiskerLeft`; `σ_tgt = xcLS1_tSinkD1 W …` = `tensorLeftComp W ≪≫ tlIso W (xcLS1_tSinkBr …)`).
   Inside: `sinkNestCounitF` (`Φ ⊙ Φ• ≅ U`, two `assocUnit`s) is bookkeeping (first `rebr`, with the pentagon of `a(W,(u Z),T) ⬝ W ◁ a(u,Z,T)`
   vs `sinkNestF`); `sinkRegroup⁻¹` gives 𝕋's `assocNat F eZ eT` (at the units) and 𝔼's `leftTwoUnitor Z T`/`eraseTensR` square;
   `sinkBottomPast F E'` is again HoleFree's lemma at `g := E'`, `ι := xcLS1_tιTens ιZ ιT`, `ι' := ιn'`: 𝕋's `whiskerNatLeft F (unitSwapIso … E')`
   and 𝔼's last square verbatim, its `xcLS1_tSinkBr` at `Zn'` is `σ_tgt`'s core.
4. Finish as for W. The hole-free squares need no `Word.transport`/`Word.eraseNat` recursion in piece A: the statement already carries them as
   `unitSwapIso`s (that recursion is piece B's, by `rfl` + `Word.transport_id`).

## Footprint
Standard axioms plus the bookkeeping node (`rebr`, `threeFoldBraid_quasistrictBookkeeping`) through the `rebr`s of the statements and the
`*_eq_rebr` lemmas; `rebr_transport`/`rebr_eraseNat`/`rebr_subst` only in piece B (the reshaping). Per-module ≤ 20 s (this one 3.7 s).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

/-- The unit constraint of a tensor of idle strands: from `ιX : eX ≅ U_X`, `ιY : eY ≅ U_Y`, `eX ⊗ eY ≅ U_{X ⊗ Y}` (`Obj.homIdIso` at a
tensor, `rfl`). -/
abbrev xcLS1_tιTens {X Y : B} {eX : X ⟶ X} {eY : Y ⟶ Y} (ιX : eX ≅ 𝟙 X) (ιY : eY ≅ 𝟙 Y) : eX ⊗ₘ eY ≅ 𝟙 (X ⊗ Y) :=
  (tensorFun B).map₂Iso (Iso.prod ιX ιY) ≪≫ (tensorFun B).mapId (X, Y)

/-- The nested unit constraint under one atom strand: from `ι : e ≅ U_T`, `U_P ⊗ e ≅ U_{P ⊗ T}` (`Obj.homIdIso` at `(some P) ⊗ T`, `rfl`). -/
abbrev xcLS1_tιCons (P : B) {T : B} {e : T ⟶ T} (ι : e ≅ 𝟙 T) : 𝟙 P ⊗ₘ e ≅ 𝟙 (P ⊗ T) :=
  xcLS1_tιTens (Iso.refl (𝟙 P)) ι

/-! ### The W shape: the sink on the pair in front of the single strand `W`, carried back across `⟦(Z₁ Z₂) ▷ (u W)⟧`, rest `T` -/

section W

variable (y₁ y₂ Z₁ Z₂ W : B) (T : Obj B)

/-- The W template as a hole-word (bundle `(u ⊗ W)`), for a rest `Th` over `Option B`. -/
abbrev xcLS1_tWtpl (Th : Obj (Option B)) : Word
    ((Obj.atom (some Z₁)).tensor ((Obj.atom (some Z₂)).tensor ((Obj.atom none).tensor ((Obj.atom (some W)).tensor Th))))
    ((Obj.atom none).tensor ((Obj.atom (some W)).tensor ((Obj.atom (some Z₁)).tensor ((Obj.atom (some Z₂)).tensor Th)))) :=
  Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom (some Z₁)) (Word.whiskerL (Obj.atom (some Z₂)) (Word.assocInv (Obj.atom none) (Obj.atom (some W)) Th)))
    (Word.assocInv (Obj.atom (some Z₁)) (Obj.atom (some Z₂)) (((Obj.atom none).tensor (Obj.atom (some W))).tensor Th)))
    (Word.assocInv ((Obj.atom (some Z₁)).tensor (Obj.atom (some Z₂))) ((Obj.atom none).tensor (Obj.atom (some W))) Th))
    (Word.whiskerR (Word.braid ((Obj.atom (some Z₁)).tensor (Obj.atom (some Z₂))) ((Obj.atom none).tensor (Obj.atom (some W)))) Th))
    (Word.comp (Word.assoc ((Obj.atom none).tensor (Obj.atom (some W))) ((Obj.atom (some Z₁)).tensor (Obj.atom (some Z₂))) Th)
      (Word.comp (Word.assoc (Obj.atom none) (Obj.atom (some W)) (((Obj.atom (some Z₁)).tensor (Obj.atom (some Z₂))).tensor Th))
        (Word.whiskerL (Obj.atom none) (Word.whiskerL (Obj.atom (some W)) (Word.assoc (Obj.atom (some Z₁)) (Obj.atom (some Z₂)) Th)))))

/-- G4's letter (`sinkAcrossWg`'s `cross`) as a word: the pair's strands `y₁ y₂` nested with `W` by `srcNestInv`. -/
abbrev xcLS1_tWcross : Word
    ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor ((Obj.atom W).tensor T)))))
    ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor T))))) :=
  Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T))
      (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T))))
    (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)))
    (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) T))
    (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) T))
    (Word.comp (Word.assoc ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T)
      (Word.comp (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
        (Word.whiskerL (Obj.atom y₁) (Word.comp (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
          (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))))))

/-- G4's fired letter (`sinkAcrossWg`'s `cross'`) as a word. -/
abbrev xcLS1_tWcross' : Word
    ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor ((Obj.atom W).tensor T)))
    ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor T))) :=
  Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((Obj.atom W).tensor T))
      (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom W) T))
    (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom W)) T))
    (Word.comp (Word.assoc (Obj.atom W) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))

/-- The template with the pair's two strands substituted for the hole (`((tpl.subst pair).fill I)`, a word on all the strands). -/
abbrev xcLS1_tWtplσ : Word
    ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor ((Obj.atom W).tensor T))))
    (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor T)))) :=
  Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) T)))
    (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)).tensor T)))
    (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) T))
    (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) T))
    (Word.comp (Word.assoc (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T)
      (Word.comp (Word.assoc ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
        (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))))

/-- The erased template (`tpl.erase`): the letters that moved the lone hole become identities. -/
abbrev xcLS1_tWtplE : Word
    ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor ((Obj.atom W).tensor T)))
    ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor T))) :=
  Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.id ((Obj.atom W).tensor T))))
    (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((Obj.atom W).tensor T)))
    (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom W) T))
    (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom W)) T))
    (Word.comp (Word.assoc (Obj.atom W) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T)
      (Word.comp (Word.id ((Obj.atom W).tensor (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)))
        (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T))))

/-- The pair-grouping associator at the start station (hole at depth 2) and at the end station (depth 0). -/
abbrev xcLS1_tWAIn₀ := Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor T)))
abbrev xcLS1_tWAIn₁ := Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor T)))

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_tW_br :
    (Word.comp (xcLS1_tWcross y₁ y₂ Z₁ Z₂ W T) (xcLS1_tWAIn₁ y₁ y₂ Z₁ Z₂ W T)).braids =
      (Word.comp (xcLS1_tWAIn₀ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tWtplσ y₁ y₂ Z₁ Z₂ W T)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_tW_brE : (xcLS1_tWtplE Z₁ Z₂ W T).braids = (xcLS1_tWcross' Z₁ Z₂ W T).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- The template filled with the unit (`tpl.fill I`). -/
abbrev xcLS1_tWtplI : Word
    ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor ((Obj.atom (unitObj B)).tensor ((Obj.atom W).tensor T))))
    ((Obj.atom (unitObj B)).tensor ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor T)))) :=
  Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv (Obj.atom (unitObj B)) (Obj.atom W) T)))
    (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom (unitObj B)).tensor (Obj.atom W)).tensor T)))
    (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom (unitObj B)).tensor (Obj.atom W)) T))
    (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom (unitObj B)).tensor (Obj.atom W))) T))
    (Word.comp (Word.assoc ((Obj.atom (unitObj B)).tensor (Obj.atom W)) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T)
      (Word.comp (Word.assoc (Obj.atom (unitObj B)) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
        (Word.whiskerL (Obj.atom (unitObj B)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))))

variable {y₁ y₂} (F : y₁ ⊗ y₂ ⟶ unitObj B) {T} (e : T.eval ⟶ T.eval)

/-- `𝕋`, the transport of the W template along `F` with the idle rest `e` (`Word.transport F (xcLS1_tWtpl Z₁ Z₂ W Th) =
xcLS1_tW𝕋 F Z₁ Z₂ W (Obj.hom F Th)` by `rfl`, `Th` the station's rest over `Option B`): the seven sub-letter squares pasted
in the template's nesting. -/
def xcLS1_tW𝕋 :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (F ⊗ₘ (𝟙 W ⊗ₘ e)))) ≫ (xcLS1_tWtplI Z₁ Z₂ W T).eval ≅
      (xcLS1_tWtplσ y₁ y₂ Z₁ Z₂ W T).eval ≫ (F ⊗ₘ (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ e)))) :=
  compNat (compNat (compNat (compNat
    (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (assocInvNat F (𝟙 W) e)))
    (assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((F ⊗ₘ 𝟙 W) ⊗ₘ e)))
    (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W) e))
    (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W)) e))
    (compNat (assocNat (F ⊗ₘ 𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e)
      (compNat (assocNat F (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
        (whiskerNatLeft F (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e)))))

/-- `𝔼`, the unit removal of the W template with the idle rest `e` (`Word.eraseNat (xcLS1_tWtpl Z₁ Z₂ W Th) _ _ =
xcLS1_tW𝔼 Z₁ Z₂ W (Obj.eraseHom Th)` by `rfl`, and `Obj.eraseHom Th = Obj.hom F Th` by `rfl` for a hole-free `Th`): the seven
erase squares (`Word.glueLNat`, `Word.assocInvENat`, `Word.braidENat`, `Word.assocENat`, `Word.glueRNat` at the Booleans of the
template) pasted in its nesting. The lone hole is moved by the first letter (`a•_{(u,W,T)}`, the left 2-unitor `Word.eraseTriL`), the
sixth (`a_{(u,W,(Z₁Z₂)T)}`, `leftTwoUnitor`) and the seventh (`u ◁ −`, `lunitNat`). -/
def xcLS1_tW𝔼 :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ e)) ≫ lunit (W ⊗ T.eval)))) ≫ (xcLS1_tWtplE Z₁ Z₂ W T).eval ≅
      (xcLS1_tWtplI Z₁ Z₂ W T).eval ≫ ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ e)))) ≫ lunit (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval)))) :=
  compNat (compNat (compNat (compNat
    (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂)
      (ρ_ _ ≪≫ whiskerLeftIso _ (Word.eraseTriL W T.eval) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat (𝟙 (unitObj B)) (𝟙 W) e) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) e).symm)))
    (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) ⊗ₘ e)))
    (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) e))
    (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W)) e))
    (compNat (assocNat ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e)
      (compNat
        (ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e) ≪≫
          whiskerLeftIso _ (leftTwoUnitor W ((Z₁ ⊗ Z₂) ⊗ T.eval)) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e)) _ ≪≫ α_ _ _ _)
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e))) _ ≪≫ α_ _ _ _)))

/-- The merge of the pair-grouping associator into G4's sink at the start station (depth 2). -/
def xcLS1_tWM₀ :
    (xcLS1_tWAIn₀ y₁ y₂ Z₁ Z₂ W T).eval ≫ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((F ⊗ₘ 𝟙 (W ⊗ T.eval)) ≫ lunit (W ⊗ T.eval)))) ≅
      𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ sinkAtF F (W ⊗ T.eval)) :=
  tensorLeftComp Z₁ _ _ ≪≫ tlIso Z₁ (tensorLeftComp Z₂ _ _)

end W

/-! ### The Z shape: the sink on the pair in front of the bundle `Z`, carried back across `⟦(u Z) ▷ W⟧`, rest `T`, with the nesting
letters `Ew : Zn ⟶ Z ⊗ (W ⊗ T)` before and `E'w : Z ⊗ T ⟶ Zn'` after (G4's `sinkAcrossZF`) -/

section Z

variable (y₁ y₂ W : B) (Z T Zn Zn' : Obj B) (Ew : Word Zn (Z.tensor ((Obj.atom W).tensor T))) (E'w : Word (Z.tensor T) Zn')

/-- The Z template as a hole-word (bundle `(u ⊗ Z)`), for lifted nesting words `Ewh`, `E'wh` over `Option B`: `u ◁ Ewh`, `a•(u,Z,W⊗T)`,
`a•((u Z),W,T)`, `b((u Z),W) ▷ T`, `a(W,(u Z),T)`, `W ◁ (a(u,Z,T) ⬝ u ◁ E'wh)`, nested `(((t₁ ⬝ t₂) ⬝ t₃) ⬝ t₄) ⬝ (t₅ ⬝ t₆)` (G4's nesting). -/
abbrev xcLS1_tZtplh (Zh Th Znh Zn'h : Obj (Option B)) (Ewh : Word Znh (Zh.tensor ((Obj.atom (some W)).tensor Th)))
    (E'wh : Word (Zh.tensor Th) Zn'h) :
    Word ((Obj.atom none).tensor Znh) ((Obj.atom (some W)).tensor ((Obj.atom none).tensor Zn'h)) :=
  Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom none) Ewh)
    (Word.assocInv (Obj.atom none) Zh ((Obj.atom (some W)).tensor Th)))
    (Word.assocInv ((Obj.atom none).tensor Zh) (Obj.atom (some W)) Th))
    (Word.whiskerR (Word.braid ((Obj.atom none).tensor Zh) (Obj.atom (some W))) Th))
    (Word.comp (Word.assoc (Obj.atom (some W)) ((Obj.atom none).tensor Zh) Th)
      (Word.whiskerL (Obj.atom (some W)) (Word.comp (Word.assoc (Obj.atom none) Zh Th) (Word.whiskerL (Obj.atom none) E'wh))))

/-- G4's letter (`sinkAcrossZF`'s `cross`) as a word: the pair's strands `y₁ y₂` nested with `Z` one by one. -/
abbrev xcLS1_tZcross : Word ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor Zn)) ((Obj.atom W).tensor ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor Zn'))) :=
  Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom y₁) (Word.comp (Word.whiskerL (Obj.atom y₂) Ew) (Word.assocInv (Obj.atom y₂) Z ((Obj.atom W).tensor T))))
    (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor Z) ((Obj.atom W).tensor T)))
    (Word.assocInv ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor Z)) (Obj.atom W) T))
    (Word.whiskerR (Word.braid ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor Z)) (Obj.atom W)) T))
    (Word.comp (Word.assoc (Obj.atom W) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor Z)) T)
      (Word.whiskerL (Obj.atom W) (Word.comp (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor Z) T)
        (Word.whiskerL (Obj.atom y₁) (Word.comp (Word.assoc (Obj.atom y₂) Z T) (Word.whiskerL (Obj.atom y₂) E'w))))))

/-- G4's fired letter (`sinkAcrossZF`'s `cross'`) as a word. -/
abbrev xcLS1_tZcross' : Word Zn ((Obj.atom W).tensor Zn') :=
  Word.comp (Word.comp (Word.comp Ew (Word.assocInv Z (Obj.atom W) T)) (Word.whiskerR (Word.braid Z (Obj.atom W)) T))
    (Word.comp (Word.assoc (Obj.atom W) Z T) (Word.whiskerL (Obj.atom W) E'w))

/-- The template with the pair's two strands substituted for the hole. -/
abbrev xcLS1_tZtplσ : Word (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor Zn) ((Obj.atom W).tensor (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor Zn')) :=
  Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) Ew)
    (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) Z ((Obj.atom W).tensor T)))
    (Word.assocInv (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor Z) (Obj.atom W) T))
    (Word.whiskerR (Word.braid (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor Z) (Obj.atom W)) T))
    (Word.comp (Word.assoc (Obj.atom W) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor Z) T)
      (Word.whiskerL (Obj.atom W) (Word.comp (Word.assoc ((Obj.atom y₁).tensor (Obj.atom y₂)) Z T)
        (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) E'w))))

/-- The template filled with the unit. -/
abbrev xcLS1_tZtplI : Word ((Obj.atom (unitObj B)).tensor Zn) ((Obj.atom W).tensor ((Obj.atom (unitObj B)).tensor Zn')) :=
  Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom (unitObj B)) Ew)
    (Word.assocInv (Obj.atom (unitObj B)) Z ((Obj.atom W).tensor T)))
    (Word.assocInv ((Obj.atom (unitObj B)).tensor Z) (Obj.atom W) T))
    (Word.whiskerR (Word.braid ((Obj.atom (unitObj B)).tensor Z) (Obj.atom W)) T))
    (Word.comp (Word.assoc (Obj.atom W) ((Obj.atom (unitObj B)).tensor Z) T)
      (Word.whiskerL (Obj.atom W) (Word.comp (Word.assoc (Obj.atom (unitObj B)) Z T)
        (Word.whiskerL (Obj.atom (unitObj B)) E'w))))

/-- The erased template: the two letters that moved the lone hole (`a•(u,Z,W⊗T)`, `a(u,Z,T)`) become identities, `u ◁ −` is dropped. -/
abbrev xcLS1_tZtplE : Word Zn ((Obj.atom W).tensor Zn') :=
  Word.comp (Word.comp (Word.comp (Word.comp Ew (Word.id (Z.tensor ((Obj.atom W).tensor T)))) (Word.assocInv Z (Obj.atom W) T))
    (Word.whiskerR (Word.braid Z (Obj.atom W)) T))
    (Word.comp (Word.assoc (Obj.atom W) Z T) (Word.whiskerL (Obj.atom W) (Word.comp (Word.id (Z.tensor T)) E'w)))

/-- The pair-grouping associator at the start station (hole at depth 0) and at the end station (depth 1, under `W`). -/
abbrev xcLS1_tZAIn₀ := Word.assocInv (Obj.atom y₁) (Obj.atom y₂) Zn
abbrev xcLS1_tZAIn₁ := Word.whiskerL (Obj.atom W) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) Zn')

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_tZ_br :
    (Word.comp (xcLS1_tZcross y₁ y₂ W Z T Zn Zn' Ew E'w) (xcLS1_tZAIn₁ y₁ y₂ W Zn')).braids =
      (Word.comp (xcLS1_tZAIn₀ y₁ y₂ Zn) (xcLS1_tZtplσ y₁ y₂ W Z T Zn Zn' Ew E'w)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append,
    List.singleton_append]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_tZ_brE : (xcLS1_tZtplE W Z T Zn Zn' Ew E'w).braids = (xcLS1_tZcross' W Z T Zn Zn' Ew E'w).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil, List.cons_append,
    List.singleton_append]

variable {y₁ y₂} (F : y₁ ⊗ y₂ ⟶ unitObj B) {Z T Zn Zn'} (eZ : Z.eval ⟶ Z.eval) (eT : T.eval ⟶ T.eval) (en : Zn.eval ⟶ Zn.eval)
  (en' : Zn'.eval ⟶ Zn'.eval)

/-- `𝕋`, the transport of the Z template along `F` with the idle cells `eZ eT en en'` on the bundle, the rest and the two nested forms, and the
transports `nE`, `nE'` of the two nesting letters: `Word.transport F (xcLS1_tZtplh W Zh Th Znh Zn'h Ewh E'wh) = xcLS1_tZ𝕋 W F (Zh.hom F) (Th.hom F)
(Znh.hom F) (Zn'h.hom F) (Word.transport F Ewh) (Word.transport F E'wh)` by `rfl` (with `Z := Zh.fill I`, …, `Ew := Ewh.fill I`), and for the
hole-free `Ewh`, `Word.transport F Ewh = Word.transport (𝟙 I) Ewh` by `rfl`, `= unitSwapIso (Obj.homIdIso I Znh) (Obj.homIdIso I _) Ew.eval` by
`Word.transport_id`. -/
def xcLS1_tZ𝕋 (nE : en ≫ Ew.eval ≅ Ew.eval ≫ (eZ ⊗ₘ (𝟙 W ⊗ₘ eT))) (nE' : (eZ ⊗ₘ eT) ≫ E'w.eval ≅ E'w.eval ≫ en') :
    (F ⊗ₘ en) ≫ (xcLS1_tZtplI W Z T Zn Zn' Ew E'w).eval ≅ (xcLS1_tZtplσ y₁ y₂ W Z T Zn Zn' Ew E'w).eval ≫ (𝟙 W ⊗ₘ (F ⊗ₘ en')) :=
  compNat (compNat (compNat (compNat
    (whiskerNatLeft F nE)
    (assocInvNat F eZ (𝟙 W ⊗ₘ eT)))
    (assocInvNat (F ⊗ₘ eZ) (𝟙 W) eT))
    (whiskerNatRight (braidNat (F ⊗ₘ eZ) (𝟙 W)) eT))
    (compNat (assocNat (𝟙 W) (F ⊗ₘ eZ) eT)
      (whiskerNatLeft (𝟙 W) (compNat (assocNat F eZ eT) (whiskerNatLeft F nE'))))

/-- `𝔼`, the unit removal of the Z template with the idle cells and the erase squares `mE`, `mE'` of the two nesting letters:
`Word.eraseNat (xcLS1_tZtplh …) _ _ = xcLS1_tZ𝔼 W (Zh.eraseHom) (Th.eraseHom) (Znh.eraseHom) (Zn'h.eraseHom) (Word.eraseNat Ewh _ _)
(Word.eraseNat E'wh _ _)` by `rfl`; for the hole-free `Ewh`, `Zh.eraseHom = Zh.hom F` and `Word.eraseNat Ewh _ _ = Word.transport (𝟙 I) Ewh` by
`rfl`. The lone hole is moved by the first letter (`u ◁ −`, `lunitNat`), the second (`a•_{(u,Z,W⊗T)}`, `Word.eraseTriL`) and in the sixth
(`a_{(u,Z,T)}`, `leftTwoUnitor`; `u ◁ −`, `lunitNat`). -/
def xcLS1_tZ𝔼 (mE : en ≫ Ew.eval ≅ Ew.eval ≫ (eZ ⊗ₘ (𝟙 W ⊗ₘ eT))) (mE' : (eZ ⊗ₘ eT) ≫ E'w.eval ≅ E'w.eval ≫ en') :
    ((𝟙 (unitObj B) ⊗ₘ en) ≫ lunit Zn.eval) ≫ (xcLS1_tZtplE W Z T Zn Zn' Ew E'w).eval ≅
      (xcLS1_tZtplI W Z T Zn Zn' Ew E'w).eval ≫ (𝟙 W ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ en') ≫ lunit Zn'.eval)) :=
  compNat (compNat (compNat (compNat
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat Ew.eval).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) mE) _ ≪≫ α_ _ _ _)
    (ρ_ _ ≪≫ whiskerLeftIso _ (Word.eraseTriL Z.eval (W ⊗ T.eval)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (assocInvNat (𝟙 (unitObj B)) eZ (𝟙 W ⊗ₘ eT)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ eZ) (lunit Z.eval) (𝟙 W ⊗ₘ eT)).symm))
    (assocInvNat ((𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z.eval) (𝟙 W) eT))
    (whiskerNatRight (braidNat ((𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z.eval) (𝟙 W)) eT))
    (compNat (assocNat (𝟙 W) ((𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z.eval) eT)
      (whiskerNatLeft (𝟙 W) (compNat
        (ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ eZ) (lunit Z.eval) eT ≪≫ whiskerLeftIso _ (leftTwoUnitor Z.eval T.eval) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 (unitObj B)) eZ eT) _ ≪≫ α_ _ _ _)
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat E'w.eval).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) mE') _ ≪≫ α_ _ _ _))))

end Z

end

end TwoDualizableData

end Cattrace
