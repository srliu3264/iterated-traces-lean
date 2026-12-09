import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT21cl

/-!
# Region 6f (mirror), Θᵐ-half, Stage 3, part 21 — (Θᵐ-tail): `Dᵐ₅ ≪≫ TailΘᵐ₁₀⁻¹ ≪≫ Ωᵐ = Reduceᵐ₅`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (statement module, G1 hand BB2, 2026-12-02): the mirror of the lower
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT21` (`thetaTail_eq_reduce₅`, stated by G1 hand CR, proved by G3 hand TT in
Region6fT21a–aj by its chain engine over `Cattrace.Bicategory.HeadAction`). The Θᵐ-half of the mirror node needs two comparisons of reductions of
the same word (`middleThetaMirror_eq_canon_of_halves'`, Region6fT18ᵐ); this module states the second one, the tail. All terms are landed mirror
cells: `cyclicShiftMirrorDressing₅ : Word₅ᵐ ≅ Word₅Θᵐ` (Region5aᵐ), `cyclicShiftMirrorMiddleTailΘ₁₀ : Midᵐ ≅ Word₅Θᵐ` (Region6fT18ᵐ) with its
elementarised form `cyclicShiftMirrorMiddleTailΘ₁₂` (`middleThetaMirror_tail₁₁`, `middleThetaMirror_tail₁₂`, Region6fT20dᵐ/eᵐ),
`cyclicShiftMirrorThetaOmega : Midᵐ ≅ MinWordᵐ` (Region6fT19ᵐ), `cyclicShiftMirrorReduce₅ = cyclicShiftMirrorFrame₅ ≪≫ s1ᵐ ≪≫ … ≪≫ s6ᵐ`
(Region6f1cᵐ).

The statement is NOT the letterwise image of the lower one in three places, so the lower proof cannot be transcribed and the chain engine has to
search again on this statement (the rules are the mirror twins listed in the docstring of `thetaTailMirror_eq_reduce₅_steps`):
* `Dᵐ₅` is the UNMIRRORED dressing inverted, `(blockBraidDressing S S' R R').symm` between `blockBraidFront S S' R R'` and
  `blockBraidBack S S' R R'` (Mᵐ's word is the brick's `WordL`, Θ'ᵐ's its `WordR`);
* `Reduceᵐ₅` begins with the frame change `cyclicShiftMirrorFrame₅` (`(pentVar₂Mirror S S' R R')⁻¹`, `(pentVar₁Mirror R R' S S')⁻¹`), which has no
  lower counterpart;
* the tail carries the mirror bricks' own frames `cyclicShiftMirrorThetaPBpFrame` (`pentRevShiftMirror S S' R' R`),
  `cyclicShiftMirrorGBThetaFrame` (`pentVar₃ R S S' R'`, and `cyclicShiftBackFrame S R' R S'` with `pentVar₂ R R' S S'` inside),
  `blockBraidFrontHalfRHead S R' R S'` (`pentVar₁ S S' R R'` inside) where the lower tail has `cyclicShiftThetaTailLeft₂F`,
  `cyclicShiftGBThetaFrame`, `cyclicShiftThetaTailLeft₁`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Θᵐ-tail) as an equation of two explicit chains of landed mirror cells** (the form the chain engine works on; three cells on the left, seven
on the right, every object an explicit argument). The mirror of the Θ tail of Campbell–Ponto's comparison of the two block braidings of Figure
`fig:compare_3_shadows` (proof of Theorem 6.18) at strand level; Stay's axioms only, no tetrahedron (CS's elementary model, DESIGN57 §7.6.P0 Θ;
`CR_cs/P0_THETA_REGIONS.md` §2, read in the mirror).

Strands `R' S S' R`, `Vᵐ = S ⊗ S'`, crossings `X×Y = braid X Y`; the strand `R` passes on the RIGHT. `Word₅ᵐ = R'×S · R'×S' · R'×R | S'×R ·
S'×R' · S×R · S×R'` (`strandBlockWord R' S S' R` | `blockBraidWordL S S' R R'` between `blockBraidFront S S' R R'` and `blockBraidBack S S' R R'`).
In the model (0-indexed positions; the lower lists with every crossing reversed):
`Dᵐ₅ ; TailΘᵐ⁻¹ ; Ωᵐ = [F@4 | F@4, YB(R;R',S')@2, YB(R;R',S)@4, F@3, K(S',R')@1, K(S,R')@0]`,
`Reduceᵐ₅ = [frames (Frame₅ᵐ), YBi(R;S',R')@1 (s1ᵐ), K(S',R')@3 (s2ᵐ), YB(R;R',S)@2 (s3ᵐ), F@0 (s4ᵐ), K(S,R')@1 (s5ᵐ), frames (s6ᵐ)]`.

**The cells.**
* `Dᵐ₅`: the nine cells R12⁻¹, …, R4⁻¹ of `blockBraidDressing X Y Z W` (Weak/BlockBraidingTwoOpenings) at `(X, Y, Z, W) = (S, S', R, R')`: one
  strand move, R6⁻¹ = `(braidInterchange S S' R R')⁻¹`; frames `assocNat`/`assocInvNat` at crossings with `tensorIdLeft`/`tensorIdRight`,
  `(pentVar₂ R S R' S')⁻¹`, `(pentVar₁ S R S' R')⁻¹`. TT's bridge lemmas `thetaTailHd_blockBraidDressing`, `thetaTailHd_pentVar₁`,
  `thetaTailHd_pentVar₂` (lower Region6fT21b) are generic in `X Y Z W` and apply at these letters.
* `(cyclicShiftMirrorMiddleTailΘ₁₂)⁻¹`, cells read backwards: `assocUnit R R' Vᵐ`; the merge `(tensorRightIso₃₃ (hexS S S' R) R')⁻¹`
  (`(S×R)(S'×R) ↦ Vᵐ×R` under `− ⊗ R'`); `(cyclicShiftMirrorGBThetaFrame)⁻¹`; `(cyclicShiftMirrorThetaPBpFrame)⁻¹`; a unit;
  `blockBraidFrontHalfRHead S R' R S'`; the merge `(hexS Vᵐ R' R)⁻¹` (`(Vᵐ×R)(R'×R) ↦ (Vᵐ⊗R')×R`); two units; then
  `(cyclicShiftMirrorSlideVMidI R R' S S')⁻¹` — the block crossing `(Vᵐ⊗R')×R` slid back across the letters of `hexSTgt S S' R'`: the associator
  slides `braidNat (assoc S S' R') (𝟙 R)`, `braidNat (assocInv S R' S') (𝟙 R)`, `braidNat (assoc R' S S') (𝟙 R)` and the letter slides
  `slideRWhiskerLeftFreeBreenI R R' S' S` (`R` across `S ⊗ b_{S',R'}`: `YB(R;R',S')` and its far move) and `slideRWhiskerRightFreeBreenI R S' R' S`
  (`R` across `b_{S,R'} ⊗ S'`: `YB(R;R',S)` and its far move), both in `braidInterchange` form —; `(cyclicShiftMirrorKSThetaRFrame)⁻¹`; the kill
  `cyclicShiftMirrorKillThetaRRest₂` (`syllepsisHexRStrandsWR R' S S' R`: `(S ⊗ ν_{R',S'}) ⊗ R`, then `(ν_{R',S} ⊗ S') ⊗ R`); and
  `braidNat (assoc R' S S') (𝟙 R)`.
* `Ωᵐ`: `hexS (R' ⊗ S) S' R`, `tensorRightIso₃₃ (hexS R' S R) S'`, `pentagonator R R' S S'`, units.
* `Reduceᵐ₅`: `cyclicShiftMirrorFrame₅`; s1ᵐ `tensorLeftIso₆₆ S (breenFramedIsoMirrorR R' S' R).symm` after frame Dᵐ (`(pentRev S S' R R')⁻¹`);
  s2ᵐ `whiskerLeftEquivCounit S (whiskerLeftEquivCounit R (syllepsis R' S'))`; s3ᵐ `tensorRightIso₆₆ (breenFramedIsoMirrorR S R' R) S'` after frame
  Eᵐ (`(pentRev S R R' S')⁻¹`); s4ᵐ `braidInterchange R' S' S R` after frame Fᵐ (`pentagonator S R' S' R`); s5ᵐ
  `whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S) R) S'` after `pentRev S R' R S'`; s6ᵐ `pentagonator R R' S S'`, a unit.

**Proof (TT's method of the lower tail, `lean/.sandbox/G3/theta_tail_TT/PLAN.md` §3, with the mirror twins as rules).** Write both sides as chains
in Cayley normal form over `Cattrace.Bicategory.HeadAction` (one bridge lemma per landed cell above, `headAct_kj (D …) s` as the composite of the
head actions of its cells; `pentRev`, `pentVar₁–₃`, `pentVar₁Mirror`, `pentVar₂Mirror`, `pentRevShiftMirror`, `hexSVar₁TensorLeft/Right`,
`syllepsisHexRStrandsWR`, `tensorRightComp₃` unfolded to `pentagonator`, the unit and counit cells of `a ⊣ a•`, `fullMate`, `varSrc…`/`varTgt…`),
substitute the four slide bricks, and reduce the left chain to the right one by exchanges of independent steps, inverse pairs, zigzags of
`a ⊣ a•`, the modification rule NN and the triangle swap, with the two kill bricks applied once each. In the order of the lower regions:

* **T1ᵐ (the far move of `Dᵐ₅` cancels; frames).** The far move of `(slideRWhiskerLeftFreeBreenI R R' S' S)⁻¹` is `braidInterchange S S' R R'`
  (its cell `(braidInterchange Z X₂ S X₁).symm` at `(S, X₁, X₂, Z) = (R, R', S', S)`), the inverse of `Dᵐ₅`'s R6⁻¹. To bring them together the
  block crossings between them are opened: BRK-A′ᵐ `braidNatR_assoc_eq_free R R' S' S` (`braidNat (assoc S S' R') (𝟙 R) = slideRAssocFree R R' S' S`)
  and BRK-Aᵐ `braidNatR_assocInv_symm_eq_free R S' R' S` (`(braidNat (assocInv S R' S') (𝟙 R)).symm = slideRAssocInvFree R S' R' S`)
  (`BrickSlideRAssocFree`), YB-Lᵐ `whiskerNatLeft_braidNatFstViaBreenR_eq R R' S' S` and YB-Rᵐ `whiskerNatRight_braidNatFstViaBreenR_eq S' R R' S`
  (`BrickYangBaxterTransportR`: `tensorLeftIso₆₆ S (breenFramedIsoMirrorR S' R' R).symm` between `hexSVar₁TensorLeft` cells,
  `tensorRightIso₆₆ (breenFramedIsoMirrorR S R' R).symm S'` between `hexSVar₁TensorRight` cells); then every `hexS` occurs in an inverse pair
  "merge, then split of the same hexagon" and cancels after the frame cells between the two are removed by zigzags
  (`assocUnit_assocCounit_left/right`, `whiskerLeftEquiv_…`, `whiskerRightEquiv_assocUnit_assocCounit_left/right` and their `_mirror` forms,
  ThreeBlockCells/AssocEquivTriangles, …Mirror) and by NN (`assocNat_assocInvNat_headAct` and its three siblings, lower Region6fT21a, generic in
  `[MonoidalBicategoryWeak B]`: an `assocNat` and an `assocInvNat` cell of the same letter are a cap and a cup). The third associator slide
  `braidNat (assoc R' S S') (𝟙 R)` occurs with its inverse and cancels as it is. The pentagon cells pair up as mates of the same `pentagonator`:
  `Dᵐ₅`'s `pentVar₁ S R S' R'` and `pentVar₂ R S R' S'` carry `π_{S,R,S',R'}` and `π_{R,S,R',S'}`, the instances that the letterwise image of the
  lower dressing would carry, and their partners sit in `slideRAssocFree R R' S' S` and `slideRAssocInvFree R S' R' S`; so no pentagon identity
  beyond zigzags is needed and the mirror dressing theorem BRK-Dᵐ (`blockBraidDressing_symm_eq_mirror`, Weak/BlockBraidingDressingMirror) is NOT
  used: it would only be needed to make `Dᵐ₅` the letterwise image of the lower `D₅`, which the engine does not require.
* **T2ᵐ (SQ).** The kill of `{S', R'}` commutes past the far move and the Yang–Baxter cell on disjoint letters (exchange of independent steps).
* **T3ᵐ (KYB′ at `(X, Y, Z) = (R, R', S')` along `S ⊗ −`).** `braid_killR_through_yangBaxter_second_eq_tensorLeft R R' S' S`
  (`BrickKillRYangBaxterTransport`): `tensorLeftIso₆₆ S (breenFramedIsoMirrorR S' R' R)` followed by the kill
  `whiskerLeftEquivCounit S (whiskerRightEquivCounit (syllepsis R' S') R)` equals `tensorLeftIso₆₆ S (breenFramedIsoMirrorR R' S' R).symm` (s1ᵐ's
  cell) followed by `whiskerLeftEquivCounit S (whiskerLeftEquivCounit R (syllepsis R' S'))` (s2ᵐ's kill). The tail's kill arrives in the slot
  `(S ⊗ −) ⊗ R`, as `whiskerRightEquivCounit (whiskerLeftEquivCounit S (syllepsis R' S')) R` (the first counit of `syllepsisHexRStrandsWR`); the
  change to the brick's slot `S ⊗ (− ⊗ R)` is SL-mid, `whiskerEquivCounit_mid_eq S (syllepsis R' S') R` (lower Region6fT20g — the same lemma as
  in the lower tail, read from its other side: closed form "the kill in `(S ⊗ −) ⊗ R` = a unit of `a_{S,·,R}` inserted behind the pair, the two
  `assocNat` squares, the kill in `S ⊗ (− ⊗ R)`, the unit removed").
* **T4ᵐ (FN = BRK-N LEFT at `(P, Q, C, D) = (R', S, S', R)`, sides exchanged).** `braid_kill_through_interchange_left_eq R' S S' R`
  (`BrickKillInterchange`) on `(b_{R',S} ⊗ 𝟙) ⊙ (𝟙 ⊗ b_{S',R}) ⊙ (b_{S,R'} ⊗ 𝟙)` over `(R' ⊗ S) ⊗ (S' ⊗ R)`: the tail's route is the brick's
  LEFT side (the far move `(braidInterchange S S' R' R).symm` — the one inside `(slideRWhiskerRightFreeBreenI R S' R' S)⁻¹` —, then the kill
  `whiskerRightEquivCounit (syllepsis R' S) (S' ⊗ R)`), the route of s4ᵐ, s5ᵐ its RIGHT side (`braidInterchange R' S' S R` = s4ᵐ's cell, then the
  kill `whiskerRightEquivCounit (syllepsis R' S) (R ⊗ S')`). The slot changes are SL-R (lower Region6fT20g; the mirror of the lower tail's SL-L):
  `whiskerRightEquivCounit_nested_eq (syllepsis R' S) S' R` for the tail's `whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S) S') R`
  (the last counit of `syllepsisHexRStrandsWR`) and `whiskerRightEquivCounit_nested_eq (syllepsis R' S) R S'` for s5ᵐ's kill. The Yang–Baxter
  cell between the two is s3ᵐ's (YB-Rᵐ above).
* **T5ᵐ (frames).** What remains are frame cells between the same strand moves: `Ωᵐ`, the residue of T1ᵐ, `cyclicShiftMirrorFrame₅`, the frames
  Dᵐ, Eᵐ, Fᵐ and s6ᵐ. They reduce by the same rules. Fit check of the pentagon cells (the lower one, PLAN.md §2.4, redone on this statement;
  `π_{X,Y,Z,W}` = a mate of `pentagonator X Y Z W` or of its inverse). Left: `slideRAssocFree R R' S' S` carries `π_{S,S',R',R}`, `π_{S,S',R,R'}`,
  `π_{S,R,S',R'}`, `π_{R,S,S',R'}`, which pair with `pentRevShiftMirror S S' R' R` (PB′Θᵐ frame), `pentVar₁ S S' R R'` (in
  `blockBraidFrontHalfRHead S R' R S'`), `pentVar₁ S R S' R'` (`Dᵐ₅`), `pentVar₃ R S S' R'` (GBΘᵐ frame); `slideRAssocInvFree R S' R' S` carries
  `π_{R,S,R',S'}`, which pairs with `pentVar₂ R S R' S'` (`Dᵐ₅`), and `π_{S,R,R',S'}`, `π_{S,R',S',R}`, `π_{S,R',R,S'}`, which are left over;
  `pentVar₂ R R' S S'` (in `cyclicShiftBackFrame S R' R S'`, GBΘᵐ frame) pairs with `pentagonator R R' S S'` of `Ωᵐ`. Right: Frame₅ᵐ's
  `pentVar₂Mirror S S' R R'` pairs with frame Dᵐ's `pentRev S S' R R'`, its `pentVar₁Mirror R R' S S'` with s6ᵐ's `pentagonator R R' S S'`; left
  over `pentRev S R R' S'` (Eᵐ), `pentagonator S R' S' R` (Fᵐ), `pentRev S R' R S'` (s5ᵐ) — the three instances left over on the left. So every
  instance occurs in a pair on one side or once on each side, and no pentagon identity beyond mates is expected.

No coherence theorem is used. -/
theorem thetaTailMirror_eq_reduce₅_steps (R R' S S' : B) :
    cyclicShiftMirrorDressing₅ R R' S S' ≪≫ (cyclicShiftMirrorMiddleTailΘ₁₂ R R' S S').symm ≪≫ cyclicShiftMirrorThetaOmega R R' S S' =
      cyclicShiftMirrorFrame₅ R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step1 R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step2 R R' S S' ≪≫
        cyclicShiftMirrorReduce₅Step3 R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step4 R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step5 R R' S S' ≪≫
        cyclicShiftMirrorReduce₅Step6 R R' S S' := by
  have hl := thetaTailMirror_lhs_bridge R R' S S'
  have hr := thetaTailMirror_rhs_bridge R R' S S'
  have hc : cyclicShiftMirrorThetaTailLC1 R R' S S' = cyclicShiftMirrorThetaTailRC1 R R' S S' :=
    (thetaTailMirror_lhs_chain R R' S S').trans ((thetaTailMirror_chain_eq R R' S S').trans (thetaTailMirror_rhs_chain R R' S S').symm)
  rw [hc] at hl
  have key := hl.trans hr.symm
  have eΩ : (cyclicShiftMirrorThetaOmega R R' S S' ≪≫ Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) = cyclicShiftMirrorThetaOmega R R' S S' := Iso.trans_refl _
  have e6 : (cyclicShiftMirrorReduce₅Step6 R R' S S' ≪≫ Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) = cyclicShiftMirrorReduce₅Step6 R R' S S' := Iso.trans_refl _
  rw [eΩ, e6] at key
  exact key

/-- **(Θᵐ-tail), inverted form** — the mirror of `thetaTail_eq_reduce₅`: the Θᵐ-side expansion `TailΘᵐ : Midᵐ ≅ Word₅Θᵐ`, read backwards from
`Mᵐ`'s word `Word₅ᵐ` through the dressing `Dᵐ₅` and closed by `Ωᵐ`, is the canonical reduction `Reduceᵐ₅ : Word₅ᵐ ≅ MinWordᵐ`. From
`thetaTailMirror_eq_reduce₅_steps` by the two elementarisations of the tail and the definition of `cyclicShiftMirrorReduce₅`. For
`middleThetaMirror_eq_canon_of_halves'` the form `Ωᵐ⁻¹ ≪≫ TailΘᵐ₁₀ ≪≫ Dᵐ₅⁻¹ = Reduceᵐ₅⁻¹` follows by `Iso.trans_symm`, `Iso.symm_symm_eq`
(Region6fT22ᵐ). -/
theorem thetaTailMirror_eq_reduce₅ (R R' S S' : B) :
    cyclicShiftMirrorDressing₅ R R' S S' ≪≫ (cyclicShiftMirrorMiddleTailΘ₁₀ R R' S S').symm ≪≫ cyclicShiftMirrorThetaOmega R R' S S' =
      cyclicShiftMirrorReduce₅ R R' S S' := by
  rw [middleThetaMirror_tail₁₁, middleThetaMirror_tail₁₂]
  unfold cyclicShiftMirrorReduce₅
  exact thetaTailMirror_eq_reduce₅_steps R R' S S'

end BraidedMonoidalBicategory
end Cattrace
