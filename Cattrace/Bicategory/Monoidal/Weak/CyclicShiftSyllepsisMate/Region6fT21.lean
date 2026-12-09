import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT21aj

/-!
# Region 6f, Θ-half, Stage 3, part 21 — (Θ-tail): `D₅ ≪≫ TailΘ₁₀⁻¹ ≪≫ Ω = Reduce₅`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (statement module, G1 hand CR, 2026-12-02; CS's DESIGN57.md §7.6.P0, the Θ-half;
`CR_cs/P0_THETA_REGIONS.md` §2–§3; `CS/REMAINING_20261202.md`, Θ BLOCK). The Θ-half of the node needs two comparisons of reductions of the same word
(`middleΘ_eq_canon_of_halves'`, Region6fT18); this module states the second one, the tail, as a named theorem. All terms of the statement are landed:
`cyclicShiftDressing₅ : Word₅ ≅ Word₅Θ` (Region5a; `blockBraidDressing R' R S' S` in the frame), `cyclicShiftMiddleTailΘ₁₀ : Mid ≅ Word₅Θ`
(Region6fT18; its elementarised forms `cyclicShiftMiddleTailΘ₁₁`, `cyclicShiftMiddleTailΘ₁₂` with `middleΘ_tail₁₁`, `middleΘ_tail₁₂`, Region6fT20d/e),
`cyclicShiftThetaOmega : Mid ≅ MinWord` (Region6fT19), `cyclicShiftReduce₅ : Word₅ ≅ MinWord` (Region6f1c). The head twin
`thetaHead_eq_reduce₀` is proved in Region6fT20a–… (same method; the templates).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Θ-tail), inverted form.** The Θ-side expansion `TailΘ : Mid_Θ ≅ Word₅Θ`, read backwards from `M`'s word `Word₅` through the dressing `D₅` and
closed by `Ω`, is the canonical reduction `Reduce₅ : Word₅ ≅ MinWord` (Campbell–Ponto, proof of Theorem 6.18, the comparison of the two block
braidings of Figure `fig:compare_3_shadows` at strand level; Stay's axioms only, no tetrahedron — CS's elementary model, DESIGN57 §7.6.P0 Θ).

Strands `R S' S R'`, `V = S' ⊗ S`, crossings `X×Y = braid X Y`. `Word₅ = S×R' · S'×R' · R×R' | R×S' · R'×S' · R×S · R'×S`
(`blockStrandWord R S' S R'` | `blockBraidWordR R' R S' S`). In the model (0-indexed positions):
`D₅ ; TailΘ⁻¹ ; Ω  =  [F@4 | F@4, YB(R;R',S')@2, YB(R;R',S)@4, F@3, K(S',R')@1, K(S,R')@0]` and
`Reduce₅ = [YBi(R;S',R')@1 (s1), K(S',R')@3 (s2), YB(R;R',S)@2 (s3), F@0 (s4), K(S,R')@1 (s5), frames (s6)]`.

**Proof (five regions; each a chain of named part theorems, as the head's H1–H8 in Region6fT20a–…).** Start: `rw [middleΘ_tail₁₁, middleΘ_tail₁₂]`
puts the tail in its I-form `cyclicShiftMiddleTailΘ₁₂` (Region6fT20e): cells, read backwards, (8)⁻¹ the merge `(tensorLeftIso₃₃ R' (hexR R S' S))⁻¹`
(`(R×S')(R×S) ↦ R×V` under `R' ⊗ −`), a unit, the frames `cyclicShiftGBThetaFrame`⁻¹ (pentVar₄, a unit) and `cyclicShiftThetaTailLeft₂F`⁻¹
(RB's PB′Θ frame), `cyclicShiftThetaTailLeft₁`⁻¹ (units and the merge `(hexR R R' V)⁻¹`: `(R×R')(R×V) ↦ R×(R'⊗V)`), then
`(cyclicShiftSlideVMidI R R' S S')⁻¹` — the block crossing `R×(R'⊗V)` slid back across the letters of `hexRTgt R' S' S`: three associator slides
`braidNat (𝟙 R) (assocInv R' S' S)`, `(assoc S' R' S)`, `(assocInv S' S R')` and the two letter slides `slideWhiskerRightFreeBreenI R R' S' S`
(`R` across `b_{R',S'} ⊗ S`: its Yang–Baxter `YB(R;R',S')` and far move) and `slideWhiskerLeftFreeBreenI R S' R' S` (`R` across `S' ⊗ b_{R',S}`:
`YB(R;R',S)` and far move), both already in the `braidInterchange` form (FM-L/FM-R, `farMoveLeft_eq`/`farMoveRight_eq`, Region6fT20c) —, the frame
`cyclicShiftKSThetaRFrame`⁻¹, the kill `cyclicShiftKillThetaRRest₂` (`syllepsisHexSStrandsW R S' S R'` under `R`: `ν_{S',R'}` then `ν_{S,R'}`), and
`braidNat (𝟙 R) (assocInv S' S R')`; then `Ω` (`hexR R S' (S⊗R')`, `tensorLeftIso₃₃ S' (hexR R S R')`, `pentRev`, units).

* **T1 (cancellation of the far move of `D₅`; frames).** `D₅`'s only strand move is R6 of `blockBraidDressing R' R S' S`, the far move
  `braidInterchange R' R S' S` (`R'×S'` past `R×S`). The first far move of `TailΘ⁻¹` is its inverse: it is the far move inside
  `(slideWhiskerRightFreeBreenI R R' S' S)⁻¹` (FM-L form). To bring the two together the block crossings between them must be opened to letters:
  the merges `(tensorLeftIso₃₃ R' (hexR R S' S))⁻¹` and `(hexR R R' V)⁻¹` cancel against the openings that the associator slides
  (LA's `braidNat_assoc_symm_eq_free`/`slideAssocFree`, `BrickSlideAssoc`, `BrickSlideAssocInv`, `BrickSlideAssocFree`: BRK-A) and the letter slides
  (`slideWhiskerLeft/RightHexRBreenI`: BRK-Y) contain — each pair "merge then split of the same `hexR`" is cancelled after the frame cells between
  them are made transparent (`demateLeft`/`demateRight`, `whiskerLeftIso_demateLeft`, `whiskerRightIso_demateRight`, `ThreeBlockCells/DemateTransparency`),
  exactly as the head's H3b–H3f do for `D₀` (Region6fT20m–v: `thetaL3Slide_eq`, `thetaHeadA'_eq_c`, `thetaHeadA'_eq_d`, …). The dressing's other
  cells (R4, R5, R7–R12: `assocNat` at crossings with `tensorIdLeft`/`tensorIdRight`, `pentVar₁`, `pentVar₂`) are frames; those that do not cancel
  here stay for T5. After T1: `[YB(R;R',S')@2, YB(R;R',S)@4, F@3, K(S',R')@1, K(S,R')@0]` from `Word₅`.
* **T2 (SQ).** The kill `K(S',R')@1` commutes past `F@3` and `YB(R;R',S)@4` (disjoint letters): `whiskerIso_exchange_left_right` (Region6f3d2).
  Now `[YB(R;R',S')@2, K(S',R')@1, YB(R;R',S)@2, F@1, K(S,R')@0]`.
* **T3 (KYB′#3 at `(X,Y,Z) = (R,R',S')`).** On the letters `S'×R' · R×R' · R×S' · R'×S'` (all of the form `ℓ ⊗ₘ 𝟙 S`): the Yang–Baxter of the slide,
  `whiskerNatRight (braidNatSndViaBreen R R' S') (𝟙 S)` read letter by letter by YB-R (`whiskerNatRight_braidNatSndViaBreen_eq R R' S' S`,
  `BrickYangBaxterTransport`: `tensorRightIso₆₆ (breenFramedIsoMirror R R' S') S` between the `hexRVar₁TensorRight` opening and closing, which cancel
  against the neighbouring merge/split as in T1), followed by the kill of `{S',R'}`, equals `tensorRightIso₆₆ (breenFramedIsoMirror R S' R').symm S`
  (= s1's cell) followed by `whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis S' R') R) S` (= s2's kill): BRK-K′ along `− ⊗ S`,
  `braid_kill_through_yangBaxter_second_eq_tensorRight R R' S' S` (`BrickKillYangBaxterTransport`). The tail's kill arrives nested as
  `R ◁ …` (`syllepsisHexSStrandsW`); the slot change to the brick's `whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis S' R')) S` is SL-mid
  (`whiskerEquivCounit_mid_eq`, Region6fT20g; SL-L `whiskerLeftEquivCounit_nested_eq`, Region6fT20f, and SL-R `whiskerRightEquivCounit_nested_eq`
  for the block forms). Now `[YBi(R;S',R')@1, K(S',R')@3, YB(R;R',S)@2, F@1, K(S,R')@0]` — the first two moves are s1, s2.
* **T4 (FN#3 = BRK-N right at `(P,Q,C,D) = (S,R',R,S')`).** On `(𝟙 ⊗ b_{S,R'}) ⊙ (b_{R,S'} ⊗ 𝟙) ⊙ (𝟙 ⊗ b_{R',S})` over `(R⊗S') ⊗ (S⊗R')`:
  `braid_kill_through_interchange_right_eq S R' R S'` (`BrickKillInterchange`): the route [far move `braidInterchange R R' S' S`-form, kill under
  `(R⊗S') ⊗ −`] (the tail's) equals the route [`(braidInterchange R S S' R').symm` (= s4's cell), kill `whiskerLeftEquivCounit (S'⊗R) (syllepsis S R')`
  (= s5's kill up to SL-L)]. The Yang–Baxter `YB(R;R',S)` in between is s3's `breenFramedIsoMirror R R' S` under `S' ⊗ −` (YB-L,
  `whiskerNatLeft_braidNatSndViaBreen_eq S' R R' S`). Now the strand moves are s1–s5.
* **T5 (frames).** What remains on both sides are frame cells between the same strand moves: `Ω`, the residue of T1, the frames D, E, F of
  `Reduce₅` and s6 (`pentagonator`, `pentRev`, `pentVar₁–₄`, `assocNat`/`assocInvNat` at crossings, units). They are compared move by move (push the
  frame difference through each move by naturality — `whiskerIso_exchange_left_right`, the `assocNat` cells — and close the pure-frame identities
  by the unit triangles `assocUnit_assocCounit_left`, the demates, and the pentagon lemmas `pentRev_associahedron`, `associahedron_*`).
  No general coherence tool for the associativity cells exists in the library (`Weak/CoherenceII` is a cited sorry): each frame identity is
  mate calculus.

Then the statement is the composite of the part theorems (`Iso` algebra). For `middleΘ_eq_canon_of_halves'` the form
`Ω⁻¹ ≪≫ TailΘ₁₀ ≪≫ D₅⁻¹ = Reduce₅⁻¹` follows by `Iso.trans_symm`, `Iso.symm_symm_eq` (Region6fT22, hand CR). -/
theorem thetaTail_eq_reduce₅ (R R' S S' : B) :
    cyclicShiftDressing₅ R R' S S' ≪≫ (cyclicShiftMiddleTailΘ₁₀ R R' S S').symm ≪≫ cyclicShiftThetaOmega R R' S S' =
      cyclicShiftReduce₅ R R' S S' := by
  rw [middleΘ_tail₁₁, middleΘ_tail₁₂]
  have hl := thetaTail_lhs_bridge R R' S S'
  have hr := thetaTail_rhs_bridge R R' S S'
  have hc : cyclicShiftThetaTailLC1 R R' S S' = cyclicShiftThetaTailRC1 R R' S S' :=
    (thetaTail_lhs_chain R R' S S').trans ((thetaTail_chain_eq R R' S S').trans (thetaTail_rhs_chain R R' S S').symm)
  rw [hc] at hl
  have key := hl.trans hr.symm
  have eΩ : (cyclicShiftThetaOmega R R' S S' ≪≫ Iso.refl ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) = cyclicShiftThetaOmega R R' S S' := Iso.trans_refl _
  have e6 : (cyclicShiftReduce₅Step6 R R' S S' ≪≫ Iso.refl ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R))) = cyclicShiftReduce₅Step6 R R' S S' := Iso.trans_refl _
  rw [eΩ, e6] at key
  unfold cyclicShiftReduce₅
  exact key

end BraidedMonoidalBicategory
end Cattrace
