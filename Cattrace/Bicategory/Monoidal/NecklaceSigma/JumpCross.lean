import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSrc
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma2
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitLeafCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopEmpty

/-!
# The Σ-commutation library, part 10: the jump crossings of a bottom source's pair (`JumpCross`)
(G1 hand F, 2026-10-31; the Σ-squares of lcgRemA whose κ-runs differ by a source `S : 𝟙 ⟶ z₁ ⊗ z₂` born at the bottom and jumped under
strands.) Everything is stated for an arbitrary pair `(z₁, z₂)`, source `S`, under-strand `w` and rest `T`, in the κ engine's spellings:
the jump crossing of the pair under `w` with rest `R` is `Jc(w,R) = a• ≫ a• ≫ (b_{(z₁ z₂), w} ⊗ U_R) ≫ a ≫ (U_w ⊗ a)`
(`jumpUnderStrand`'s crossing), the bottom insertion is `L• ≫ (S ⊗ U) ≫ a`.

* `jumpCross_rest_past`, `jumpCross_rest_past_under`: `Jc(w,R)` commutes with any event `k` on the rest — the transport of `k` through
  the coherence word with the rest as its hole (`Word.transport`, a cast); the same under one more strand.
* `jumpCross_pair_box_past`, `jumpCross_pair_box_past_under`: a box on the pair's upper strand passes `Jc` (the strand is carried).
* `jumpCross_pair_box_past_fst`, `jumpCross_pair_box_past_fst_under` (v2): the same for a box on the pair's LOWER strand `z₁`
  (`jumpCrossWordPairFst`, the word with the lower strand as its hole).
* `jumpCross_two_eq_block`, `jumpCross_two_sink` (v3): the two single-strand crossings are the kit's block crossing (`hexRVar₁`, a cast); a sink on
  the two strands above the pair is the pair's two jumps followed by the sink at the bottom (`slideUnder₂T`).
* `sink_under_jump_two`, `sink_under_jump_two_rest` (v3): a sink on the two strands the pair jumps under, against the sink under the pair.
* §7 (v3), the late region of G4's Σ-squares `PentLnAStep2`/`Lcj1CStep8`: the far commutations `ov_rest_past`, `jumpCross_under_natural`,
  the kit's `slideUnderT` split (`sink_slide_under`), the hexagon identities `ov_two_eq_block`, `late_region_core`, the region
  `late_region_braid`/`late_region_eq`, the tail `top_sink_cross_eq`, the Σ-cores `sink_under_cross`, `sink_under_cross_top`,
  `sink_src_swap_core`, and the head wrappers `CastConj.under_splice_of_core`, `CastConj.of_prefix_eq`.
* §8 (v4): `ov3_split`, `ov3_split_under`, `ov3_split_under₂` — a strand over a three-block splits into the strand over the first block
  strand and, under it, over the remaining two (hexagon R), in the engine's letter spellings (lcgRemA's `b`-region castEnds).
* §9 (v5), the hex·far castEnds of lcgRemA's `PentLnAStep53`/`Lcj1CStep54` and `PentLnAStep54`/`Lcj1CStep55` (ex-W4): `hexfar54_eq` — the
  side's end word against κ(w')'s (a strand over a four-block then a three-block, two sinks and a top sink, against the six single jumps and
  the sinks at the bottom), from the braid identity `hexfar54_braid` (hexagons `hexRVar₁`, the braid's naturality) and the sink identity
  `hexfar54_sinks` (`ov_rest_past`, the carries `ov_top_sink_carry`, the slides `sink_slide_flat`, `sink_slide_under₂`); `hexfar55_eq` for the
  second step (`hexfar55_core`: the jumps of two strands over a block are natural in the block, `braid_natural_id_fst`), with the helpers
  `ov_rest_past_under₂`, `ov_top_sink_carry_under₃`, `top_of_cross_sink_under₃`, `sink_slide_under_tail`, `tl_merge₂`, `braid_congr_right`.
* §10 (v6), the heads of the hex·far squares (`PentLnAStep53`/`Lcj1CStep54`, `PentLnAStep54`/`Lcj1CStep55`): a structural letter on a sink's
  rest passes the sink's carry (`sinkBottomPast_pass_left`, `sinkBottomPast_pass_right`, from `sinkBottomPast_comp`, the carry past a braid word
  a cast), the structural letters' carries (`isCast_sinkBottomPast_ov`, `_ov3n`, `_cr2`, `_braid'`, `_eqToHom`) and 1-cell passes (`sink_past_ov`,
  `sink_past_ov3n`, `sink_past_cr2`), the hexagon glue (`two_ov_eq_jpair`, `ov4_ov3n_eq_braid`, `ov_ov3n_eq_braid`, `ov3n_sink_carry`), the
  prefix identities of the heads (`hexfar54_prefix1/2/3/5`, `hexfar55_prefix`, `hexfar55_prefix4`), the Σ-cores (`sink_under_jump_two_top`,
  `hexfar_head1_core`, `hexfar_head4_core`, `hexfar_head5_core`, `hexfar55_head1_core`) and the splice wrappers
  (`CastConj.splice_of_whiskered`, `CastConj.whiskerLeft_splice`, `CastConj.splice_of_core_left/right`, `CastConj.tlComp₂₂_whiskerRight_lift`).
* `jumpUnderStrand_two`: the insertion under two strands is the insertion at the bottom followed by the two jump crossings.
* `CastConj.whiskerRight_eq`, `CastConj.whiskerLeft_eq`, `CastConj.splice_eq_right`, `CastConj.splice_eq_left`: rewriting a whiskering
  1-cell of a conjugacy (`◁`/`▷` are dependent positions, which `simp` cannot reassociate under).
* `isCast_blockInterchange_comp_fst`: `Σ_{u ≫ v, G}` is a cast when `Σ_{u,G}` and `Σ_{v,G}` are.
* `star_top_src_two`, `star_top_src_two_rest`: `star_top_src` (part 9) past two strands, with the rest whiskered — the κ-square head of a
  braid-separated source Σ (κ(w) with the source two strands up, κ(w') with the source at the bottom and the two crossings after the swap).
* `star_top_box`, `star_top_box_two`, `star_top_box_two_rest`: the same for a BOX on the pair's upper strand (`star_core_g` with the moved
  event `N ⊗ U_w` / `N`, the crossing `a• ≫ b_{(z₁ z₂), w}` on both sides, the slide `Word.transport N`), the crossings before the Σ on the
  A side and after it on the B side.
* `jumpCross_rest_natural`, `jumpCross_rest_natural_rest`: a Σ on the rest passes the two crossings (`Word.transport_natural`, the engine's
  `tlComp₂₂` layers against `nestMap₂` by `nestComp₂₂_castConj_nestMap₂`) — the PERMUTED heads.
* `jump_region`: the `simp only` set rewriting a κ-square prefix region (the crossings travel to the insertion through the events on the rest
  and the box on the pair's strand, then fold into the insertion two strands up).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The jump crossing `⟦(z₁ z₂) ▷ w⟧` as a coherence word with the rest as its hole. -/
def jumpCrossWordRest (z₁ z₂ w : B) : Word (B := Option B)
    (.tensor (.atom (some z₁)) (.tensor (.atom (some z₂)) (.tensor (.atom (some w)) (.atom none))))
    (.tensor (.atom (some w)) (.tensor (.atom (some z₁)) (.tensor (.atom (some z₂)) (.atom none)))) :=
  .comp (.assocInv (.atom (some z₁)) (.atom (some z₂)) (.tensor (.atom (some w)) (.atom none)))
   (.comp (.assocInv (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom (some w)) (.atom none))
    (.comp (.whiskerR (.braid (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom (some w))) (.atom none))
     (.comp (.assoc (.atom (some w)) (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom none))
      (.whiskerL (.atom (some w)) (.assoc (.atom (some z₁)) (.atom (some z₂)) (.atom none))))))

/-- The jump crossing `⟦(z₁ z₂) ▷ w⟧` with rest `T` as a coherence word with the pair's upper strand `z₂` as its hole. -/
def jumpCrossWordPair (z₁ w T : B) : Word (B := Option B)
    (.tensor (.atom (some z₁)) (.tensor (.atom none) (.tensor (.atom (some w)) (.atom (some T)))))
    (.tensor (.atom (some w)) (.tensor (.atom (some z₁)) (.tensor (.atom none) (.atom (some T))))) :=
  .comp (.assocInv (.atom (some z₁)) (.atom none) (.tensor (.atom (some w)) (.atom (some T))))
   (.comp (.assocInv (.tensor (.atom (some z₁)) (.atom none)) (.atom (some w)) (.atom (some T)))
    (.comp (.whiskerR (.braid (.tensor (.atom (some z₁)) (.atom none)) (.atom (some w))) (.atom (some T)))
     (.comp (.assoc (.atom (some w)) (.tensor (.atom (some z₁)) (.atom none)) (.atom (some T)))
      (.whiskerL (.atom (some w)) (.assoc (.atom (some z₁)) (.atom none) (.atom (some T)))))))

/-- `Jc(w,R)` commutes with any event `k` on the rest `R` (the cast `Word.transport k (jumpCrossWordRest z₁ z₂ w)`). -/
@[reassoc]
theorem jumpCross_rest_past (z₁ z₂ w : B) {R R' : B} (k : R ⟶ R') :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ k))) ≫ assocInv z₁ z₂ (w ⊗ R') ≫ assocInv (z₁ ⊗ z₂) w R' ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R') ≫ assoc w (z₁ ⊗ z₂) R' ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R') =
    assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R) ≫ (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ k))) := by
  have h := (Word.transport_isCast k (jumpCrossWordRest z₁ z₂ w)).choose
  simp only [jumpCrossWordRest, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom] at h
  simpa only [Category.assoc] using h

/-- `jumpCross_rest_past` under one more strand `x`. -/
@[reassoc]
theorem jumpCross_rest_past_under (x z₁ z₂ w : B) {R R' : B} (k : R ⟶ R') :
    (𝟙 x ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ k)))) ≫ (𝟙 x ⊗ₘ (assocInv z₁ z₂ (w ⊗ R') ≫ assocInv (z₁ ⊗ z₂) w R' ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R') ≫ assoc w (z₁ ⊗ z₂) R' ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R'))) =
    (𝟙 x ⊗ₘ (assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R))) ≫ (𝟙 x ⊗ₘ (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ k)))) := by
  have h := (Word.transport_isCast k (.whiskerL (.atom (some x)) (jumpCrossWordRest z₁ z₂ w))).choose
  simpa only [jumpCrossWordRest, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom] using h

/-- A box `N` on the pair's upper strand `z₂` passes `Jc(w,R)` (the strand is carried: `Word.transport N (jumpCrossWordPair z₁ w R)`). -/
@[reassoc]
theorem jumpCross_pair_box_past (z₁ : B) {z₂ : B} (N : z₂ ⟶ z₂) (w R : B) :
    (𝟙 z₁ ⊗ₘ (N ⊗ₘ 𝟙 (w ⊗ R))) ≫ assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R) =
    assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R) ≫ (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ (N ⊗ₘ 𝟙 R))) := by
  have h := (Word.transport_isCast N (jumpCrossWordPair z₁ w R)).choose
  simp only [jumpCrossWordPair, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  simpa only [Category.assoc] using h

/-- `jumpCross_pair_box_past` under one more strand `x`. -/
@[reassoc]
theorem jumpCross_pair_box_past_under (x z₁ : B) {z₂ : B} (N : z₂ ⟶ z₂) (w R : B) :
    (𝟙 x ⊗ₘ (𝟙 z₁ ⊗ₘ (N ⊗ₘ 𝟙 (w ⊗ R)))) ≫ (𝟙 x ⊗ₘ (assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R))) =
    (𝟙 x ⊗ₘ (assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R))) ≫ (𝟙 x ⊗ₘ (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ (N ⊗ₘ 𝟙 R)))) := by
  have h := (Word.transport_isCast N (.whiskerL (.atom (some x)) (jumpCrossWordPair z₁ w R))).choose
  simpa only [jumpCrossWordPair, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] using h

/-- The source `S` inserted under the two strands `w₁, w₂` is its insertion at the bottom followed by the two jump crossings
(`jumpUnderStrand_src_eq_tgt` twice). -/
@[reassoc]
theorem jumpUnderStrand_two {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (w₁ w₂ T : B) :
    𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (lunitInv T ≫ (S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T)) =
    lunitInv (w₁ ⊗ (w₂ ⊗ T)) ≫ (S ⊗ₘ 𝟙 (w₁ ⊗ (w₂ ⊗ T))) ≫ assoc z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫
      assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T)) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) := by
  rw [CastConj.tlComp₁₂_src_eq_tgt w₁ (jumpUnderStrand_src_eq_tgt w₂ T S), jumpUnderStrand_src_eq_tgt w₁ (w₂ ⊗ T) S]
  simp only [Category.assoc]

/-- The region rewriting of the κ-square prefixes: the jump crossings travel to the source's insertion through the events on the rest
and the box on the pair's strand, then the two jumps fold into the insertion two strands up. -/
macro "jump_region" : tactic => `(tactic| simp only [Category.assoc, jumpCross_rest_past, jumpCross_rest_past_assoc, jumpCross_rest_past_under,
  jumpCross_rest_past_under_assoc, jumpCross_pair_box_past, jumpCross_pair_box_past_assoc, jumpCross_pair_box_past_under, jumpCross_pair_box_past_under_assoc,
  ← jumpUnderStrand_two, ← jumpUnderStrand_two_assoc])

/-- Rewriting the whiskering 1-cell of the side (`▷` is a dependent position: `simp` cannot reassociate under it). -/
theorem _root_.Cattrace.CastConj.whiskerRight_eq {a b c : B} {s t : a ⟶ c} {W : s ⟶ t} {f g : a ⟶ b} {θ : f ⟶ g} {v v' : b ⟶ c} (hv : v = v')
    (h : CastConj W (θ ▷ v')) : CastConj W (θ ▷ v) := by
  subst hv; exact h


/-- Rewriting the rest of the side's engine splice `(α_).inv ≫ W ▷ v ≫ (α_).hom` (dependent positions). -/
theorem _root_.Cattrace.CastConj.splice_eq_right {a b b' c d : B} {s t : a ⟶ d} {Wt : s ⟶ t} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'} {g₂ : b' ⟶ c}
    {W : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {v v' : c ⟶ d} (hv : v = v')
    (h : CastConj Wt ((α_ f₁ f₂ v').inv ≫ W ▷ v' ≫ (α_ g₁ g₂ v').hom)) :
    CastConj Wt ((α_ f₁ f₂ v).inv ≫ W ▷ v ≫ (α_ g₁ g₂ v).hom) := by
  subst hv; exact h

/-- The same for the `Σ`-word's splice. -/
theorem _root_.Cattrace.CastConj.splice_eq_left {a b b' c d : B} {s' t' : a ⟶ d} {θ : s' ⟶ t'} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'} {g₂ : b' ⟶ c}
    {W : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {v v' : c ⟶ d} (hv : v = v')
    (h : CastConj ((α_ f₁ f₂ v').inv ≫ W ▷ v' ≫ (α_ g₁ g₂ v').hom) θ) :
    CastConj ((α_ f₁ f₂ v).inv ≫ W ▷ v ≫ (α_ g₁ g₂ v).hom) θ := by
  subst hv; exact h

/-- `IsCastIso (blockInterchange (u ≫ v) G)` from the two factors (`blockInterchange_comp_left_hom`, the tensorators casts). -/
theorem isCast_blockInterchange_comp_fst {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y')
    (hu : IsCastIso (blockInterchange u G)) (hv : IsCastIso (blockInterchange v G)) : IsCastIso (blockInterchange (u ≫ v) G) := by
  show IsCast (blockInterchange (u ≫ v) G).hom
  rw [blockInterchange_comp_left_hom]
  exact IsCast.comp (IsCast.whiskerLeft _ (isCast_tensorRightComp u v Y').inv) (IsCast.comp (IsCastIso.associator _ _ _).inv
    (IsCast.comp (IsCast.whiskerRight hu _) (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.comp (IsCast.whiskerLeft _ hv)
    (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight (isCast_tensorRightComp u v Y) _))))))

/-- **The braid slide of a bottom source's Σ past two strands.** `U_{w₁} ⊗ (U_{w₂} ⊗ Σ(S, E))` is conjugate to `Σ(S, U_{w₁} ⊗ (U_{w₂} ⊗ E))`
at the bottom followed by the two jump crossings `Jc(w₁, w₂ ⊗ T')`, `U_{w₁} ⊗ Jc(w₂, T')`: `star_top_src` twice, the second under `tlComp₂₂ w₁`
(`tlComp₂₂_congr`, `tlComp₂₂_whisker`). -/
theorem star_top_src_two {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (w₁ w₂ : B) {T T' : B} (E : T ⟶ T') :
    CastConj (tlComp₂₂ w₁ (tlComp₂₂ w₂ (srcBottomPast S E))).hom
      (((srcBottomPast S (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ E))).hom ▷ (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫
        (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T')))) ▷
        (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫
          assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T')))) := by
  -- the inner slide, under `tlComp₂₂ w₁`
  have s1 := star_top_src [] S w₂ E
  simp only [nestComp₂₂, nestHom] at s1
  have s2 := CastConj.tlComp₂₂_congr w₁ (e := whiskerRightIso (srcBottomPast S (𝟙 w₂ ⊗ₘ E)) (assocInv z₁ z₂ (w₂ ⊗ T') ≫
    assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))) s1
  -- the whiskered Σ under `tlComp₂₂ w₁` is the whiskering of `tlComp₂₂ w₁ Σ`
  have h0 : CastConj (𝟙 _ ◁ (whiskerRightIso (srcBottomPast S (𝟙 w₂ ⊗ₘ E)) (assocInv z₁ z₂ (w₂ ⊗ T') ≫
      assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))).hom)
      ((srcBottomPast S (𝟙 w₂ ⊗ₘ E)).hom ▷ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫
        (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))) := by
    rw [whiskerRightIso_hom, Bicategory.id_whiskerLeft]
    exact CastConj.cast_left (IsCastIso.leftUnitor _) (CastConj.cast_right (CastConj.refl _) (IsCastIso.leftUnitor _).inv)
  have s3 := CastConj.tlComp₂₂_whisker w₁ h0
  rw [id_tensorHom_id, Bicategory.id_whiskerLeft] at s3
  have s3' := CastConj.trans s3 (CastConj.comp_left (IsCastIso.leftUnitor _)
    (CastConj.comp_right (CastConj.refl _) (IsCastIso.leftUnitor _).inv))
  -- the outer slide, whiskered by the inner crossing
  have s4₀ := star_top_src [] S w₁ (𝟙 w₂ ⊗ₘ E)
  simp only [nestComp₂₂, nestHom] at s4₀
  have s4 := CastConj.whiskerRight s4₀ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫
    (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T')))
  exact CastConj.trans s4 (CastConj.trans s3' s2)

/-- `star_top_src_two` whiskered by a rest: the κ-square head of a braid-separated source Σ (κ(w) with the source two strands up, κ(w') with the
source at the bottom and the two jump crossings right after the swap). -/
theorem star_top_src_two_rest {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (w₁ w₂ : B) {T T' U : B} (E : T ⟶ T')
    (rest : w₁ ⊗ (w₂ ⊗ (z₁ ⊗ (z₂ ⊗ T'))) ⟶ U) :
    CastConj ((tlComp₂₂ w₁ (tlComp₂₂ w₂ (srcBottomPast S E))).hom ▷ rest)
      ((srcBottomPast S (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ E))).hom ▷ (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫
        (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T')) ≫
        (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫
          assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))) ≫ rest)) := by
  have c1 := CastConj.whiskerRight (star_top_src_two S w₁ w₂ E) rest
  have w1 := CastConj.whiskerRight_whiskerRight (srcBottomPast S (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ E))).hom
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T')))
    ((𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫
      assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))) ≫ rest)
  have w2 := CastConj.whiskerRight_whiskerRight ((srcBottomPast S (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ E))).hom ▷
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T'))))
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫
      assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))) rest
  have h := CastConj.trans (CastConj.symm (CastConj.trans w2 w1)) c1
  exact CastConj.whiskerRight_eq (by simp only [Category.assoc]) h

/-- Rewriting the whiskering 1-cell of the `Σ`-word (`◁` is a dependent position). -/
theorem _root_.Cattrace.CastConj.whiskerLeft_eq {a b c : B} {u u' : a ⟶ b} {s t : b ⟶ c} {W : s ⟶ t} {s' t' : a ⟶ c} {θ : s' ⟶ t'} (hu : u = u')
    (h : CastConj (u' ◁ W) θ) : CastConj (u ◁ W) θ := by
  subst hu; exact h

/-- The jump crossing `⟦(z₁ z₂) ▷ w⟧` as a coherence word with an arbitrary rest word `r` (holes inside `r`). -/
def jumpCrossWordRestO (z₁ z₂ w : B) (r : Obj (Option B)) : Word (B := Option B)
    (.tensor (.atom (some z₁)) (.tensor (.atom (some z₂)) (.tensor (.atom (some w)) r)))
    (.tensor (.atom (some w)) (.tensor (.atom (some z₁)) (.tensor (.atom (some z₂)) r))) :=
  .comp (.assocInv (.atom (some z₁)) (.atom (some z₂)) (.tensor (.atom (some w)) r))
   (.comp (.assocInv (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom (some w)) r)
    (.comp (.whiskerR (.braid (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom (some w))) r)
     (.comp (.assoc (.atom (some w)) (.tensor (.atom (some z₁)) (.atom (some z₂))) r)
      (.whiskerL (.atom (some w)) (.assoc (.atom (some z₁)) (.atom (some z₂)) r)))))

/-- **A box on the pair's upper strand slides past one strand with its Σ.** The jump crossing `Jc(w,T)` of the pair `(z₁ z₂)` under `w`
followed by `U_w ⊗ (U_{z₁} ⊗ Σ(N, E))` (the box `N` on `z₂` passing `E` on the rest, the pair above `w`) is conjugate to
`U_{z₁} ⊗ Σ(N, U_w ⊗ E)` (the pair below `w`) followed by `Jc(w,T')`: `star_core_g` with the moved event `N ⊗ U_w` / `N`, the crossing
`a• ≫ b_{(z₁ z₂), w}` on both sides (its Σ with `E` a cast), the slide `Word.transport N`, and the cubical rows. -/
theorem star_top_box (z₁ : B) {z₂ : B} (N : z₂ ⟶ z₂) (w : B) {T T' : B} (E : T ⟶ T') :
    CastConj ((assocInv z₁ z₂ (w ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ◁ (tlComp₂₂ w (tlComp₂₂ z₁ (blockInterchange N E))).hom)
      ((tlComp₂₂ z₁ (blockInterchange N (𝟙 w ⊗ₘ E))).hom ▷ (assocInv z₁ z₂ (w ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w T' ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T') ≫ assoc w (z₁ ⊗ z₂) T' ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T'))) := by
  have hslide : (𝟙 z₁ ⊗ₘ (N ⊗ₘ 𝟙 w)) ≫ (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) =
      (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) ≫ (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ N)) := by
    have h := (Word.transport_isCast N (.comp (.assocInv (.atom (some z₁)) (.atom none) (.atom (some w)))
      (.braid (.tensor (.atom (some z₁)) (.atom none)) (.atom (some w))))).choose
    simpa only [Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom] using h
  have hc : IsCastIso (blockInterchange (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) E) :=
    isCast_blockInterchange_comp_fst _ _ E (isCast_blockInterchange_assocInv_fst z₁ z₂ w E) (isCast_blockInterchange_braid_fst E)
  have hcross : ∀ R : B, HEq (assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R)) ((assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) ⊗ₘ 𝟙 R) := by
    intro R
    rw [comp_tensorHom_id, assocInv_eqToHom, assocInv_eqToHom, assocInv_eqToHom, assoc_eqToHom, assoc_eqToHom, id_tensorHom_eqToHom,
      eqToHom_tensorHom_id]
    simp only [eqToHom_trans, eqToHom_trans_assoc]
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans (eqToHom_comp_heq _ _).symm
  have hs₁ : HEq ((N ⊗ₘ 𝟙 (w ⊗ T)) ≫ (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ E))) (((N ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 T) ≫ (𝟙 (z₂ ⊗ w) ⊗ₘ E)) :=
    heq_comp_congr (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
      (heq_tensorHom_id_id N w T).symm (heq_id_id_tensorHom z₂ w E).symm
  have ht₁ : HEq ((𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ E)) ≫ (N ⊗ₘ 𝟙 (w ⊗ T'))) ((𝟙 (z₂ ⊗ w) ⊗ₘ E) ≫ ((N ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 T')) :=
    heq_comp_congr (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
      (heq_id_id_tensorHom z₂ w E).symm (heq_tensorHom_id_id N w T').symm
  have hσ₁ : HEq (blockInterchange N (𝟙 w ⊗ₘ E)).inv (interchanger (N ⊗ₘ 𝟙 w) E).hom :=
    (heq_of_eq (blockInterchange_inv_eq_interchanger_hom N (𝟙 w ⊗ₘ E))).trans
      (interchanger_tensorHom_id_id_tensorHom_heq N w E).symm
  have star := star_core_g (B := B) [] [z₁] [w, z₁] (N ⊗ₘ 𝟙 w) N E (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w)
    (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) hslide hc hc
    (blockInterchange N (𝟙 w ⊗ₘ E)).symm (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm hs₁ ht₁ hσ₁
    (blockInterchange N E).symm rfl rfl HEq.rfl HEq.rfl (heq_of_eq (blockInterchange_inv_eq_interchanger_hom N E))
    _ (hcross T) _ (hcross T')
  simp only [nestComp₂₂, nestHom, Iso.symm_hom] at star
  have e₁ : (tlComp₂₂ z₁ (blockInterchange N (𝟙 w ⊗ₘ E)).symm).hom = (tlComp₂₂ z₁ (blockInterchange N (𝟙 w ⊗ₘ E))).inv := by
    rw [← tlComp₂₂_symm_inv, Iso.symm_symm_eq]
  have e₂ : tlComp₂₂ z₁ (blockInterchange N E).symm = (tlComp₂₂ z₁ (blockInterchange N E)).symm := by
    ext; rw [← tlComp₂₂_symm_inv, Iso.symm_symm_eq]; rfl
  have e₃ : (tlComp₂₂ w (tlComp₂₂ z₁ (blockInterchange N E).symm)).hom = (tlComp₂₂ w (tlComp₂₂ z₁ (blockInterchange N E))).inv := by
    rw [e₂, ← tlComp₂₂_symm_inv, Iso.symm_symm_eq]
  rw [e₁, e₃] at star
  have h3 : CastConj (whiskerRightIso (tlComp₂₂ z₁ (blockInterchange N (𝟙 w ⊗ₘ E))) (assocInv z₁ z₂ (w ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w T' ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T') ≫ assoc w (z₁ ⊗ z₂) T' ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T'))).symm.hom
      (whiskerLeftIso (assocInv z₁ z₂ (w ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)) (tlComp₂₂ w (tlComp₂₂ z₁ (blockInterchange N E)))).symm.hom := star
  exact CastConj.symm (CastConj.inv h3)

/-- `star_top_box` past two strands: `Jc(w₁, w₂ ⊗ T) ≫ (U_{w₁} ⊗ Jc(w₂, T))` before `U_{w₁} ⊗ (U_{w₂} ⊗ (U_{z₁} ⊗ Σ(N, E)))` against
`U_{z₁} ⊗ Σ(N, U_{w₁} ⊗ (U_{w₂} ⊗ E))` followed by the two crossings (`tlComp₂₂_whisker` lifts the inner slide under `w₁`). -/
theorem star_top_box_two (z₁ : B) {z₂ : B} (N : z₂ ⟶ z₂) (w₁ w₂ : B) {T T' : B} (E : T ⟶ T') :
    CastConj (((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T)))) ◁
        (tlComp₂₂ w₁ (tlComp₂₂ w₂ (tlComp₂₂ z₁ (blockInterchange N E)))).hom)
      (((tlComp₂₂ z₁ (blockInterchange N (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ E)))).hom ▷ (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T')))) ▷
        (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T')))) := by
  have s2 := CastConj.tlComp₂₂_whisker w₁ (star_top_box z₁ N w₂ E)
  have s3 := star_top_box z₁ N w₁ (𝟙 w₂ ⊗ₘ E)
  have t1 := CastConj.trans (CastConj.whiskerLeft_whiskerRight _ _ _) (CastConj.whiskerLeft (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) s2)
  have t2 := CastConj.trans (CastConj.whiskerRight s3 (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T')))) t1
  exact CastConj.trans t2 (CastConj.whiskerLeft_whiskerLeft _ _ _)

/-- `star_top_box_two` in the engine's splice: the κ-square head of a braid-separated box-on-the-pair Σ (κ(w) with the pair two strands up and
the crossings absorbed into its prefix, κ(w') with the pair at the bottom and the two crossings right after the swap). -/
theorem star_top_box_two_rest (z₁ : B) {z₂ : B} (N : z₂ ⟶ z₂) (w₁ w₂ : B) {T T' U : B} (E : T ⟶ T')
    (rest : w₁ ⊗ (w₂ ⊗ (z₁ ⊗ (z₂ ⊗ T'))) ⟶ U) :
    CastConj (((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T)))) ◁
        ((α_ _ _ _).inv ≫ (tlComp₂₂ w₁ (tlComp₂₂ w₂ (tlComp₂₂ z₁ (blockInterchange N E)))).hom ▷ rest ≫ (α_ _ _ _).hom))
      ((α_ _ _ _).inv ≫ (tlComp₂₂ z₁ (blockInterchange N (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ E)))).hom ▷
        ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T'))) ≫ ((𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))) ≫ rest)) ≫ (α_ _ _ _).hom) := by
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
    (CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  have c1 := CastConj.whiskerRight (star_top_box_two z₁ N w₁ w₂ E) rest
  have w1 := CastConj.whiskerRight_whiskerRight (tlComp₂₂ z₁ (blockInterchange N (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ E)))).hom
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T'))) ((𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))) ≫ rest)
  have w2 := CastConj.whiskerRight_whiskerRight ((tlComp₂₂ z₁ (blockInterchange N (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ E)))).hom ▷
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T')))) (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w₂ T' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T') ≫ assoc w₂ (z₁ ⊗ z₂) T' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'))) rest
  exact CastConj.trans (CastConj.symm (CastConj.trans w2 w1)) (CastConj.trans c1 (CastConj.whiskerLeft_whiskerRight _ _ _))

/-- **A Σ on the rest passes the pair's two jump crossings** (κ(w) with the Σ's strands above the pair's final place, κ(w') above its
birth place): `Word.transport_natural` of the Σ-atom through the two crossings (whose transports are casts), the engine's `tlComp₂₂`
layers against `nestMap₂` (`nestComp₂₂_castConj_nestMap₂`). -/
theorem jumpCross_rest_natural (z₁ z₂ w₁ w₂ : B) {T Z Z' T'' : B} {a : T ⟶ Z} {b : Z ⟶ T''} {a' : T ⟶ Z'} {b' : Z' ⟶ T''}
    (σ : a ≫ b ≅ a' ≫ b') :
    CastConj (((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T)))) ◁
        (tlComp₂₂ w₁ (tlComp₂₂ w₂ (tlComp₂₂ z₁ (tlComp₂₂ z₂ σ)))).hom)
      ((tlComp₂₂ z₁ (tlComp₂₂ z₂ (tlComp₂₂ w₁ (tlComp₂₂ w₂ σ)))).hom ▷
        ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T'')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T'') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T'')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T'') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T''))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T'') ≫ assocInv (z₁ ⊗ z₂) w₂ T'' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T'') ≫ assoc w₂ (z₁ ⊗ z₂) T'' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T''))))) := by
  have hn := Word.transport_natural σ.hom (.comp (jumpCrossWordRestO z₁ z₂ w₁ (.tensor (.atom (some w₂)) (.atom none)))
    (.whiskerL (.atom (some w₁)) (jumpCrossWordRestO z₁ z₂ w₂ (.atom none))))
  have hc := Word.transport_isCast (a ≫ b) (.comp (jumpCrossWordRestO z₁ z₂ w₁ (.tensor (.atom (some w₂)) (.atom none)))
    (.whiskerL (.atom (some w₁)) (jumpCrossWordRestO z₁ z₂ w₂ (.atom none))))
  have hc' := Word.transport_isCast (a' ≫ b') (.comp (jumpCrossWordRestO z₁ z₂ w₁ (.tensor (.atom (some w₂)) (.atom none)))
    (.whiskerL (.atom (some w₁)) (jumpCrossWordRestO z₁ z₂ w₂ (.atom none))))
  have A : CastConj (((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T)))) ◁
        nestMap₂ [w₁, w₂, z₁, z₂] σ.hom)
      (nestMap₂ [z₁, z₂, w₁, w₂] σ.hom ▷ ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T'')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T'') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T'')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T'') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T''))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T'') ≫ assocInv (z₁ ⊗ z₂) w₂ T'' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T'') ≫ assoc w₂ (z₁ ⊗ z₂) T'' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T''))))) :=
    CastConj.of_comp_cast hn hc' (CastConj.comp_left hc (CastConj.refl _))
  have hL := CastConj.whiskerLeft ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))))
    (nestComp₂₂_castConj_nestMap₂ [w₁, w₂, z₁, z₂] σ)
  have hR := CastConj.whiskerRight (nestComp₂₂_castConj_nestMap₂ [z₁, z₂, w₁, w₂] σ)
    ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T'')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T'') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T'')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T'') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T''))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T'') ≫ assocInv (z₁ ⊗ z₂) w₂ T'' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T'') ≫ assoc w₂ (z₁ ⊗ z₂) T'' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T''))))
  simp only [nestComp₂₂] at hL hR
  exact CastConj.of_both hL (CastConj.trans hR A)

/-- `jumpCross_rest_natural` in the engine's splice (the PERMUTED heads). -/
theorem jumpCross_rest_natural_rest (z₁ z₂ w₁ w₂ : B) {T Z Z' T'' U : B} {a : T ⟶ Z} {b : Z ⟶ T''} {a' : T ⟶ Z'} {b' : Z' ⟶ T''}
    (σ : a ≫ b ≅ a' ≫ b') (rest : w₁ ⊗ (w₂ ⊗ (z₁ ⊗ (z₂ ⊗ T''))) ⟶ U) :
    CastConj (((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T)))) ◁
        ((α_ _ _ _).inv ≫ (tlComp₂₂ w₁ (tlComp₂₂ w₂ (tlComp₂₂ z₁ (tlComp₂₂ z₂ σ)))).hom ▷ rest ≫ (α_ _ _ _).hom))
      ((α_ _ _ _).inv ≫ (tlComp₂₂ z₁ (tlComp₂₂ z₂ (tlComp₂₂ w₁ (tlComp₂₂ w₂ σ)))).hom ▷
        ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T'')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T'') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T'')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T'') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T''))) ≫ ((𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T'') ≫ assocInv (z₁ ⊗ z₂) w₂ T'' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T'') ≫ assoc w₂ (z₁ ⊗ z₂) T'' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T''))) ≫ rest)) ≫ (α_ _ _ _).hom) := by
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
    (CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  have c1 := CastConj.whiskerRight (jumpCross_rest_natural z₁ z₂ w₁ w₂ σ) rest
  have w1 := CastConj.whiskerRight_whiskerRight (tlComp₂₂ z₁ (tlComp₂₂ z₂ (tlComp₂₂ w₁ (tlComp₂₂ w₂ σ)))).hom
    ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T'')) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T'') ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T'')) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T'') ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T''))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T'') ≫ assocInv (z₁ ⊗ z₂) w₂ T'' ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T'') ≫ assoc w₂ (z₁ ⊗ z₂) T'' ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T'')))) rest
  refine CastConj.whiskerRight_eq ?_ (CastConj.trans (CastConj.symm w1) (CastConj.trans c1 (CastConj.whiskerLeft_whiskerRight _ _ _)))
  simp only [Category.assoc]


/-! ## The box on the pair's lower strand (v2) -/

/-- The jump crossing `⟦(z₁ z₂) ▷ w⟧` with rest `T` as a coherence word with the pair's LOWER strand `z₁` as its hole. -/
def jumpCrossWordPairFst (z₂ w T : B) : Word (B := Option B)
    (.tensor (.atom none) (.tensor (.atom (some z₂)) (.tensor (.atom (some w)) (.atom (some T)))))
    (.tensor (.atom (some w)) (.tensor (.atom none) (.tensor (.atom (some z₂)) (.atom (some T))))) :=
  .comp (.assocInv (.atom none) (.atom (some z₂)) (.tensor (.atom (some w)) (.atom (some T))))
   (.comp (.assocInv (.tensor (.atom none) (.atom (some z₂))) (.atom (some w)) (.atom (some T)))
    (.comp (.whiskerR (.braid (.tensor (.atom none) (.atom (some z₂))) (.atom (some w))) (.atom (some T)))
     (.comp (.assoc (.atom (some w)) (.tensor (.atom none) (.atom (some z₂))) (.atom (some T)))
      (.whiskerL (.atom (some w)) (.assoc (.atom none) (.atom (some z₂)) (.atom (some T)))))))

/-- A box `N` on the pair's LOWER strand `z₁` passes `Jc(w,R)` (the strand is carried: `Word.transport N (jumpCrossWordPairFst z₂ w R)`);
the twin of `jumpCross_pair_box_past` for the lower strand (J1's S2 `Lcj1w2Step29`, the box `M` under the two jump crossings). -/
@[reassoc]
theorem jumpCross_pair_box_past_fst {z₁ : B} (N : z₁ ⟶ z₁) (z₂ w R : B) :
    (N ⊗ₘ 𝟙 (z₂ ⊗ (w ⊗ R))) ≫ assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R) =
    assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R) ≫ (𝟙 w ⊗ₘ (N ⊗ₘ 𝟙 (z₂ ⊗ R))) := by
  have h := (Word.transport_isCast N (jumpCrossWordPairFst z₂ w R)).choose
  simp only [jumpCrossWordPairFst, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  simpa only [Category.assoc] using h

/-- `jumpCross_pair_box_past_fst` under one more strand `x`. -/
@[reassoc]
theorem jumpCross_pair_box_past_fst_under (x : B) {z₁ : B} (N : z₁ ⟶ z₁) (z₂ w R : B) :
    (𝟙 x ⊗ₘ (N ⊗ₘ 𝟙 (z₂ ⊗ (w ⊗ R)))) ≫ (𝟙 x ⊗ₘ (assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R))) =
    (𝟙 x ⊗ₘ (assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R))) ≫ (𝟙 x ⊗ₘ (𝟙 w ⊗ₘ (N ⊗ₘ 𝟙 (z₂ ⊗ R)))) := by
  have h := (Word.transport_isCast N (.whiskerL (.atom (some x)) (jumpCrossWordPairFst z₂ w R))).choose
  simpa only [jumpCrossWordPairFst, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] using h

/-! ## §6 (v3) The block crossing, a sink under the pair's two jumps -/

/-- The two single-strand jump crossings of the pair `(z₁ z₂)` under `w₁` then `w₂` are the kit's block crossing `braid (z₁ ⊗ z₂) (w₁ ⊗ w₂)`
with its reassociations (`slideUnder₂T`'s spelling): the hexagon `hexRVar₁` (a cast) and the Gray reassociation casts. -/
theorem jumpCross_two_eq_block (z₁ z₂ w₁ w₂ T : B) :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) =
    (((((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv w₁ w₂ T))) ≫ (assocInv z₁ z₂ ((w₁ ⊗ w₂) ⊗ T))) ≫ (assocInv (z₁ ⊗ z₂) (w₁ ⊗ w₂) T)) ≫
      ((braid (z₁ ⊗ z₂) (w₁ ⊗ w₂)) ⊗ₘ 𝟙 T)) ≫ ((assoc (w₁ ⊗ w₂) (z₁ ⊗ z₂) T) ≫ ((assoc w₁ w₂ ((z₁ ⊗ z₂) ⊗ T)) ≫
      (𝟙 w₁ ⊗ₘ (𝟙 w₂ ⊗ₘ (assoc z₁ z₂ T)))))) := by
  have hex := (isCast_hexRVar₁ (z₁ ⊗ z₂) w₁ w₂).choose
  rw [hex, comp_tensorHom_id, comp_tensorHom_id, comp_tensorHom_id, comp_tensorHom_id, tensorHom_assoc (braid (z₁ ⊗ z₂) w₁) (𝟙 w₂) (𝟙 T),
    tensorHom_assoc (𝟙 w₁) (braid (z₁ ⊗ z₂) w₂) (𝟙 T), id_tensorHom_id]
  simp only [id_tensorHom_comp, assocInv_eqToHom, assoc_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

/-- A sink `F` on the two strands `w₁ w₂` two strands above the pair `(z₁ z₂)` (κ(w')) is the pair's two jump crossings under `w₁ w₂` followed
by the sink at the bottom (κ(w)): `slideUnder₂T` (the kit's sink slide, a cast) with `jumpCross_two_eq_block`. -/
@[reassoc]
theorem jumpCross_two_sink (z₁ z₂ w₁ w₂ T : B) (F : w₁ ⊗ w₂ ⟶ unitObj B) :
    (assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T))) ≫
    (assocInv w₁ w₂ (z₁ ⊗ (z₂ ⊗ T)) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T))) ≫ lunit (z₁ ⊗ (z₂ ⊗ T))) =
    𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv w₁ w₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) := by
  rw [slideUnder₂T_src_eq_tgt F z₁ z₂ T, ← Category.assoc, jumpCross_two_eq_block]

/-! ## §6 A sink under the pair's two jump crossings -/

/-- **A sink under the jump** (`star_core_g` with the sink as the slot): the pair `z₁ z₂` jumps under the strands `w₁ w₂`, which the sink
`F` then consumes at the top, its partner `E` on the rest `T` under the pair (κ(w)); against the sink of `w₁ w₂` two strands down, under
`z₁ z₂` (κ(w')). The crossing before is `a^• ⊙ b_{z₁ ⊗ z₂, w₁ ⊗ w₂}` (its two-strand spelling `jumpCross_two_eq_block`), the crossing
after is the unit braid, a cast; rows `heq_sink_src/tgt`, `heq_sinkBottomPast_inv` and `braidSlide_rows_of_partner` (the strands `z₁ z₂`
absorbed into the partner). -/
theorem sink_under_jump_two {z₁ z₂ w₁ w₂ : B} (F : w₁ ⊗ w₂ ⟶ unitObj B) {T T' : B} (E : T ⟶ T') :
    CastConj (((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T)))) ◁
        (sinkBottomPast F (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E))).inv)
      (tlComp₂₂ z₁ (tlComp₂₂ z₂ (sinkBottomPast F E).symm)).hom := by
  obtain ⟨hb, eb⟩ := IsCastHom.braid_unit_snd (z₁ ⊗ z₂)
  have hslide : (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ F)) ≫ (assocInv z₁ z₂ (unitObj B) ≫ braid (z₁ ⊗ z₂) (unitObj B)) =
      (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ braid (z₁ ⊗ z₂) (w₁ ⊗ w₂)) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) := by
    have h := (Word.transport_isCast F (.comp (.assocInv (.atom (some z₁)) (.atom (some z₂)) (.atom none))
      (.braid (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom none)))).choose
    simpa only [Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] using h
  have hc₁ : IsCastIso (blockInterchange (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ braid (z₁ ⊗ z₂) (w₁ ⊗ w₂)) E) :=
    isCast_blockInterchange_comp_fst _ _ E (isCast_blockInterchange_assocInv_fst z₁ z₂ _ E) (isCast_blockInterchange_braid_fst E)
  have hc₂ : IsCastIso (blockInterchange (assocInv z₁ z₂ (unitObj B) ≫ braid (z₁ ⊗ z₂) (unitObj B)) E) :=
    isCast_blockInterchange_comp_fst _ _ E (isCast_blockInterchange_assocInv_fst z₁ z₂ _ E) (isCast_blockInterchange_braid_fst E)
  have rows := braidSlide_rows_of_partner F E (M := z₁ ⊗ z₂) (R := z₁ ⊗ (z₂ ⊗ T)) (R' := z₁ ⊗ (z₂ ⊗ T'))
    (tensorObj_assoc z₁ z₂ T).symm (tensorObj_assoc z₁ z₂ T').symm (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E)) (heq_id_id_tensorHom z₁ z₂ E).symm
  have hcross : HEq ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T)))) ((assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ braid (z₁ ⊗ z₂) (w₁ ⊗ w₂)) ⊗ₘ 𝟙 T) := by
    rw [jumpCross_two_eq_block, comp_tensorHom_id]
    simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans]
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans (eqToHom_comp_heq _ _).symm
  have hX : z₁ ⊗ (z₂ ⊗ T') = (z₁ ⊗ (z₂ ⊗ unitObj B)) ⊗ T' := by simp only [tensorObj_unit, tensorObj_assoc]
  have hY : z₁ ⊗ (z₂ ⊗ T') = (unitObj B ⊗ (z₁ ⊗ z₂)) ⊗ T' := by simp only [unit_tensorObj, tensorObj_assoc]
  have hc₂e : HEq (𝟙 (z₁ ⊗ (z₂ ⊗ T'))) ((assocInv z₁ z₂ (unitObj B) ≫ braid (z₁ ⊗ z₂) (unitObj B)) ⊗ₘ 𝟙 T') := by
    rw [eb, assocInv_eqToHom, eqToHom_trans, eqToHom_tensorHom_id]
    exact heq_of_eq_conj hX hY (by simp only [eqToHom_trans, Category.id_comp])
  have star := star_core_g (B := B) [] [z₁, z₂] [] F (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) E
    (assocInv z₁ z₂ (w₁ ⊗ w₂) ≫ braid (z₁ ⊗ z₂) (w₁ ⊗ w₂)) (assocInv z₁ z₂ (unitObj B) ≫ braid (z₁ ⊗ z₂) (unitObj B))
    (by simpa only [nestHom] using hslide) hc₁ hc₂
    (sinkBottomPast F E).symm (tensorObj_assoc w₁ w₂ T).symm (unit_tensorObj T').symm
    (heq_sink_src F E).symm (heq_sink_tgt F E).symm (heq_sinkBottomPast_inv F E)
    (sinkBottomPast F (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E))).symm (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj, tensorObj_assoc])
    ((heq_sink_src F _).symm.trans rows.2.1) ((heq_sink_tgt F _).symm.trans rows.2.2)
    ((heq_sinkBottomPast_inv F _).trans ((heq_of_eq (blockInterchange_inv_eq_interchanger_hom F _)).symm.trans rows.1))
    _ hcross (𝟙 _) hc₂e
  simp only [nestComp₂₂, nestHom, Iso.symm_hom] at star
  have hid : CastConj ((tlComp₂₂ z₁ (tlComp₂₂ z₂ (sinkBottomPast F E).symm)).hom ▷ 𝟙 (z₁ ⊗ (z₂ ⊗ T')))
      (tlComp₂₂ z₁ (tlComp₂₂ z₂ (sinkBottomPast F E).symm)).hom := by
    rw [Bicategory.whiskerRight_id]
    exact CastConj.symm (CastConj.comp_left (IsCastIso.rightUnitor _) ((CastConj.refl _).comp_right (IsCastIso.rightUnitor _).inv))
  exact CastConj.of_both star hid

/-- `sink_under_jump_two` in the engine's splice (the κ-square head of a sink two strands above the pair's final place: κ(w) with the two
crossings absorbed into the prefix and the sink at the top, κ(w') with the sink under the pair). -/
theorem sink_under_jump_two_rest {z₁ z₂ w₁ w₂ : B} (F : w₁ ⊗ w₂ ⟶ unitObj B) {T T' U : B} (E : T ⟶ T') (rest : z₁ ⊗ (z₂ ⊗ T') ⟶ U) :
    CastConj (((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ T) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ T)) ≫
      assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ T) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ T))) ≫
    (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w₂ T ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 T) ≫ assoc w₂ (z₁ ⊗ z₂) T ≫
      (𝟙 w₂ ⊗ₘ assoc z₁ z₂ T)))) ◁
        ((α_ _ _ _).inv ≫ (sinkBottomPast F (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E))).inv ▷ rest ≫ (α_ _ _ _).hom))
      ((α_ _ _ _).inv ≫ (tlComp₂₂ z₁ (tlComp₂₂ z₂ (sinkBottomPast F E).symm)).hom ▷ rest ≫ (α_ _ _ _).hom) := by
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
    (CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right ?_ (IsCastIso.associator _ _ _))
  exact CastConj.trans (CastConj.whiskerRight (sink_under_jump_two F E) rest) (CastConj.whiskerLeft_whiskerRight _ _ _)

/-! ## §7 The late region of the lcgRemA Σ-squares (`PentLnAStep2`, `Lcj1CStep8`) -/

/-- The letter `X ▷ (Y Z)` (a strand over a two-strand block, the rest carried) as a coherence word with the rest as its hole. -/
def ovWordRest (X Y Z : B) : Word (B := Option B)
    (.tensor (.atom (some X)) (.tensor (.atom (some Y)) (.tensor (.atom (some Z)) (.atom none))))
    (.tensor (.atom (some Y)) (.tensor (.atom (some Z)) (.tensor (.atom (some X)) (.atom none)))) :=
  .comp (.whiskerL (.atom (some X)) (.assocInv (.atom (some Y)) (.atom (some Z)) (.atom none)))
   (.comp (.assocInv (.atom (some X)) (.tensor (.atom (some Y)) (.atom (some Z))) (.atom none))
    (.comp (.whiskerR (.braid (.atom (some X)) (.tensor (.atom (some Y)) (.atom (some Z)))) (.atom none))
     (.comp (.assoc (.tensor (.atom (some Y)) (.atom (some Z))) (.atom (some X)) (.atom none))
      (.assoc (.atom (some Y)) (.atom (some Z)) (.tensor (.atom (some X)) (.atom none))))))

/-- The jump crossing `⟦(z₁ z₂) ▷ w⟧` with rest `T` as a coherence word with the jumped strand `w` as its hole. -/
def jumpCrossWordUnder (z₁ z₂ T : B) : Word (B := Option B)
    (.tensor (.atom (some z₁)) (.tensor (.atom (some z₂)) (.tensor (.atom none) (.atom (some T)))))
    (.tensor (.atom none) (.tensor (.atom (some z₁)) (.tensor (.atom (some z₂)) (.atom (some T))))) :=
  .comp (.assocInv (.atom (some z₁)) (.atom (some z₂)) (.tensor (.atom none) (.atom (some T))))
   (.comp (.assocInv (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom none) (.atom (some T)))
    (.comp (.whiskerR (.braid (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom none)) (.atom (some T)))
     (.comp (.assoc (.atom none) (.tensor (.atom (some z₁)) (.atom (some z₂))) (.atom (some T)))
      (.whiskerL (.atom none) (.assoc (.atom (some z₁)) (.atom (some z₂)) (.atom (some T)))))))

/-- `X ▷ (Y Z)` commutes with any event `k` on the rest. -/
@[reassoc]
theorem ov_rest_past (X Y Z : B) {R R' : B} (k : R ⟶ R') :
    (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ k))) ≫ (𝟙 X ⊗ₘ assocInv Y Z R') ≫ assocInv X (Y ⊗ Z) R' ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R') ≫ assoc (Y ⊗ Z) X R' ≫ assoc Y Z (X ⊗ R') = (𝟙 X ⊗ₘ assocInv Y Z R) ≫ assocInv X (Y ⊗ Z) R ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R) ≫ assoc (Y ⊗ Z) X R ≫ assoc Y Z (X ⊗ R) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ k))) := by
  have h := (Word.transport_isCast k (ovWordRest X Y Z)).choose
  simpa only [ovWordRest, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, Category.assoc] using h

/-- `ov_rest_past` under one more strand `x`. -/
@[reassoc]
theorem ov_rest_past_under (x X Y Z : B) {R R' : B} (k : R ⟶ R') :
    (𝟙 x ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ k)))) ≫ (𝟙 x ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y Z R') ≫ assocInv X (Y ⊗ Z) R' ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R') ≫ assoc (Y ⊗ Z) X R' ≫ assoc Y Z (X ⊗ R'))) = (𝟙 x ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y Z R) ≫ assocInv X (Y ⊗ Z) R ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R) ≫ assoc (Y ⊗ Z) X R ≫ assoc Y Z (X ⊗ R))) ≫ (𝟙 x ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ k)))) := by
  have h := (Word.transport_isCast k (.whiskerL (.atom (some x)) (ovWordRest X Y Z))).choose
  simpa only [ovWordRest, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, Category.assoc] using h

/-- The pair's jump is natural in the jumped strand: an event `N : w ⟶ w'` on it passes the jump. -/
@[reassoc]
theorem jumpCross_under_natural (z₁ z₂ : B) {w w' : B} (N : w ⟶ w') (T : B) :
    (assocInv z₁ z₂ (w ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ≫ (N ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T))) = (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (N ⊗ₘ 𝟙 T))) ≫ assocInv z₁ z₂ (w' ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w' T ≫ (braid (z₁ ⊗ z₂) w' ⊗ₘ 𝟙 T) ≫ assoc w' (z₁ ⊗ z₂) T ≫ (𝟙 w' ⊗ₘ assoc z₁ z₂ T) := by
  have h := (Word.transport_isCast N (jumpCrossWordUnder z₁ z₂ T)).choose
  simp only [jumpCrossWordUnder, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] at h
  simpa only [Category.assoc] using h.symm

/-- The kit's `slideUnderT` under one strand, split: a sink two strands down is the strand's crossing over the sink pair followed by the sink one strand down. -/
theorem sink_slide_under (x : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z R : B) :
    𝟙 x ⊗ₘ (𝟙 Z ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) = (𝟙 x ⊗ₘ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv Z (y₁ ⊗ y₂) R ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) Z R ≫ assoc y₁ y₂ (Z ⊗ R))) ≫ (𝟙 x ⊗ₘ (assocInv y₁ y₂ (Z ⊗ R) ≫ (F ⊗ₘ 𝟙 (Z ⊗ R)) ≫ lunit (Z ⊗ R))) := by
  rw [slideUnderT_src_eq_tgt F Z R, id_tensorHom_comp]; simp only [Category.assoc]

/-- A reassociation of the identity strands of a one-sided tensor. -/
theorem tensorHom_id_congr_eq {X X' : B} (f : X ⟶ X') {R R' : B} (h : R = R') :
    f ⊗ₘ 𝟙 R = eqToHom (by rw [h]) ≫ (f ⊗ₘ 𝟙 R') ≫ eqToHom (by rw [h]) := by
  subst h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Two identity strands as one, against a 1-cell. -/
theorem id_id_tensorHom_eq (P S : B) {Y Y' : B} (ψ : Y ⟶ Y') :
    𝟙 (P ⊗ S) ⊗ₘ ψ = eqToHom (tensorObj_assoc P S Y) ≫ (𝟙 P ⊗ₘ (𝟙 S ⊗ₘ ψ)) ≫ eqToHom (tensorObj_assoc P S Y').symm := by
  rw [← id_tensorHom_id, tensorHom_assoc]

/-- Two strand-over-the-pair letters are the pair-block over the pair (hexagon S), up to the casts. -/
theorem ov_two_eq_block (p₁ p₂ y₁ y₂ T : B) :
    (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv p₂ (y₁ ⊗ y₂) T ≫ (braid p₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) p₂ T ≫ assoc y₁ y₂ (p₂ ⊗ T))) ≫ (𝟙 p₁ ⊗ₘ assocInv y₁ y₂ (p₂ ⊗ T)) ≫ assocInv p₁ (y₁ ⊗ y₂) (p₂ ⊗ T) ≫ (braid p₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (p₂ ⊗ T)) ≫ assoc (y₁ ⊗ y₂) p₁ (p₂ ⊗ T) ≫ assoc y₁ y₂ (p₁ ⊗ (p₂ ⊗ T)) =
      eqToHom (by simp only [tensorObj_assoc]) ≫ (braid (p₁ ⊗ p₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
  rw [(isCast_hexSVar₁ p₁ p₂ (y₁ ⊗ y₂)).choose]
  simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom,
    id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- **The core of the late region**: the pair `p₁ p₂` jumps under `q₁`, under `q₂`, then (strand by strand) under the pair `y₁ y₂`, and
`q₂` crosses `y₁ y₂` last (κ(w)); against `q₂` crossing `y₁ y₂` first and the pair jumping, strand by strand, under the four-block
`q₁ y₁ y₂ q₂` (κ(w')). Both are the pair's jump under the four strands, natural in the jumped block (`jumpCross_under_natural` along the
crossing of `q₂`); the jumps split and merge by the hexagons (`isCast_hexRVar₁`, `isCast_hexSVar₁`, `jumpCross_two_eq_block`,
`ov_two_eq_block`). -/
@[reassoc]
theorem late_region_core (p₁ p₂ q₁ q₂ y₁ y₂ T : B) :
    assocInv p₁ p₂ (q₁ ⊗ (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T)))) ≫ assocInv (p₁ ⊗ p₂) q₁ (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T))) ≫ (braid (p₁ ⊗ p₂) q₁ ⊗ₘ 𝟙 (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T)))) ≫ assoc q₁ (p₁ ⊗ p₂) (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T))) ≫ (𝟙 q₁ ⊗ₘ assoc p₁ p₂ (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T)))) ≫ (𝟙 q₁ ⊗ₘ (assocInv p₁ p₂ (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T))) ≫ assocInv (p₁ ⊗ p₂) q₂ (y₁ ⊗ (y₂ ⊗ T)) ≫ (braid (p₁ ⊗ p₂) q₂ ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ T))) ≫ assoc q₂ (p₁ ⊗ p₂) (y₁ ⊗ (y₂ ⊗ T)) ≫ (𝟙 q₂ ⊗ₘ assoc p₁ p₂ (y₁ ⊗ (y₂ ⊗ T))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv p₂ (y₁ ⊗ y₂) T ≫ (braid p₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) p₂ T ≫ assoc y₁ y₂ (p₂ ⊗ T))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ assocInv y₁ y₂ (p₂ ⊗ T)) ≫ assocInv p₁ (y₁ ⊗ y₂) (p₂ ⊗ T) ≫ (braid p₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (p₂ ⊗ T)) ≫ assoc (y₁ ⊗ y₂) p₁ (p₂ ⊗ T) ≫ assoc y₁ y₂ (p₁ ⊗ (p₂ ⊗ T)))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ assocInv y₁ y₂ (p₁ ⊗ (p₂ ⊗ T))) ≫ assocInv q₂ (y₁ ⊗ y₂) (p₁ ⊗ (p₂ ⊗ T)) ≫ (braid q₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (p₁ ⊗ (p₂ ⊗ T))) ≫ assoc (y₁ ⊗ y₂) q₂ (p₁ ⊗ (p₂ ⊗ T)) ≫ assoc y₁ y₂ (q₂ ⊗ (p₁ ⊗ (p₂ ⊗ T))))) =
    (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv q₂ (y₁ ⊗ y₂) T ≫ (braid q₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) q₂ T ≫ assoc y₁ y₂ (q₂ ⊗ T))))))) ≫ (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ q₂ T) ≫ assocInv y₁ (y₂ ⊗ q₂) T)) ≫ assocInv q₁ (y₁ ⊗ (y₂ ⊗ q₂)) T)) ≫ assocInv p₂ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) T ≫ (braid p₂ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ₘ 𝟙 T) ≫ assoc (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) p₂ T ≫ assoc q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₂ ⊗ T) ≫ (𝟙 q₁ ⊗ₘ (assoc y₁ (y₂ ⊗ q₂) (p₂ ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ q₂ (p₂ ⊗ T)))))) ≫ (𝟙 p₁ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ q₂ (p₂ ⊗ T)) ≫ assocInv y₁ (y₂ ⊗ q₂) (p₂ ⊗ T))) ≫ assocInv q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₂ ⊗ T))) ≫ assocInv p₁ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) (p₂ ⊗ T) ≫ (braid p₁ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ₘ 𝟙 (p₂ ⊗ T)) ≫ assoc (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) p₁ (p₂ ⊗ T) ≫ assoc q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₁ ⊗ (p₂ ⊗ T)) ≫ (𝟙 q₁ ⊗ₘ (assoc y₁ (y₂ ⊗ q₂) (p₁ ⊗ (p₂ ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ q₂ (p₁ ⊗ (p₂ ⊗ T))))) := by
  have hβ : assocInv p₁ p₂ (q₁ ⊗ (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T)))) ≫ assocInv (p₁ ⊗ p₂) q₁ (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T))) ≫ (braid (p₁ ⊗ p₂) q₁ ⊗ₘ 𝟙 (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T)))) ≫ assoc q₁ (p₁ ⊗ p₂) (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T))) ≫ (𝟙 q₁ ⊗ₘ assoc p₁ p₂ (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T)))) ≫ (𝟙 q₁ ⊗ₘ (assocInv p₁ p₂ (q₂ ⊗ (y₁ ⊗ (y₂ ⊗ T))) ≫ assocInv (p₁ ⊗ p₂) q₂ (y₁ ⊗ (y₂ ⊗ T)) ≫ (braid (p₁ ⊗ p₂) q₂ ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ T))) ≫ assoc q₂ (p₁ ⊗ p₂) (y₁ ⊗ (y₂ ⊗ T)) ≫ (𝟙 q₂ ⊗ₘ assoc p₁ p₂ (y₁ ⊗ (y₂ ⊗ T))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv p₂ (y₁ ⊗ y₂) T ≫ (braid p₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) p₂ T ≫ assoc y₁ y₂ (p₂ ⊗ T))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ assocInv y₁ y₂ (p₂ ⊗ T)) ≫ assocInv p₁ (y₁ ⊗ y₂) (p₂ ⊗ T) ≫ (braid p₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (p₂ ⊗ T)) ≫ assoc (y₁ ⊗ y₂) p₁ (p₂ ⊗ T) ≫ assoc y₁ y₂ (p₁ ⊗ (p₂ ⊗ T)))))) =
      eqToHom (by simp only [tensorObj_assoc]) ≫ (assocInv p₁ p₂ (((q₁ ⊗ q₂) ⊗ (y₁ ⊗ y₂)) ⊗ T) ≫ assocInv (p₁ ⊗ p₂) ((q₁ ⊗ q₂) ⊗ (y₁ ⊗ y₂)) T ≫ (braid (p₁ ⊗ p₂) ((q₁ ⊗ q₂) ⊗ (y₁ ⊗ y₂)) ⊗ₘ 𝟙 T) ≫ assoc ((q₁ ⊗ q₂) ⊗ (y₁ ⊗ y₂)) (p₁ ⊗ p₂) T ≫ (𝟙 ((q₁ ⊗ q₂) ⊗ (y₁ ⊗ y₂)) ⊗ₘ assoc p₁ p₂ T)) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    have hO₂ : (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv p₂ (y₁ ⊗ y₂) T ≫ (braid p₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) p₂ T ≫ assoc y₁ y₂ (p₂ ⊗ T))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ assocInv y₁ y₂ (p₂ ⊗ T)) ≫ assocInv p₁ (y₁ ⊗ y₂) (p₂ ⊗ T) ≫ (braid p₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (p₂ ⊗ T)) ≫ assoc (y₁ ⊗ y₂) p₁ (p₂ ⊗ T) ≫ assoc y₁ y₂ (p₁ ⊗ (p₂ ⊗ T)))))) =
        eqToHom (by simp only [tensorObj_assoc]) ≫ (𝟙 q₁ ⊗ₘ (𝟙 q₂ ⊗ₘ (braid (p₁ ⊗ p₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
      rw [← id_tensorHom_comp, ← id_tensorHom_comp, ov_two_eq_block]
      simp only [id_tensorHom_comp, id_tensorHom_eqToHom]
    rw [(isCast_hexRVar₁ (p₁ ⊗ p₂) (q₁ ⊗ q₂) (y₁ ⊗ y₂)).choose, reassoc_of% (jumpCross_two_eq_block p₁ p₂ q₁ q₂ (y₁ ⊗ (y₂ ⊗ T))), hO₂]
    simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rw [tensorHom_id_congr_eq (braid (p₁ ⊗ p₂) (q₁ ⊗ q₂)) (tensorObj_assoc y₁ y₂ T), id_id_tensorHom_eq q₁ q₂]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hδ : (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ assocInv y₁ y₂ (p₁ ⊗ (p₂ ⊗ T))) ≫ assocInv q₂ (y₁ ⊗ y₂) (p₁ ⊗ (p₂ ⊗ T)) ≫ (braid q₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (p₁ ⊗ (p₂ ⊗ T))) ≫ assoc (y₁ ⊗ y₂) q₂ (p₁ ⊗ (p₂ ⊗ T)) ≫ assoc y₁ y₂ (q₂ ⊗ (p₁ ⊗ (p₂ ⊗ T))))) = eqToHom (by simp only [tensorObj_assoc]) ≫ ((assoc q₁ q₂ (y₁ ⊗ y₂) ≫ (𝟙 q₁ ⊗ₘ (braid q₂ (y₁ ⊗ y₂) ≫ assoc y₁ y₂ q₂))) ⊗ₘ 𝟙 (p₁ ⊗ (p₂ ⊗ T))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hγ : (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv q₂ (y₁ ⊗ y₂) T ≫ (braid q₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) q₂ T ≫ assoc y₁ y₂ (q₂ ⊗ T))))))) = eqToHom (by simp only [tensorObj_assoc]) ≫ (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ ((assoc q₁ q₂ (y₁ ⊗ y₂) ≫ (𝟙 q₁ ⊗ₘ (braid q₂ (y₁ ⊗ y₂) ≫ assoc y₁ y₂ q₂))) ⊗ₘ 𝟙 T))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hα : (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ q₂ T) ≫ assocInv y₁ (y₂ ⊗ q₂) T)) ≫ assocInv q₁ (y₁ ⊗ (y₂ ⊗ q₂)) T)) ≫ assocInv p₂ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) T ≫ (braid p₂ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ₘ 𝟙 T) ≫ assoc (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) p₂ T ≫ assoc q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₂ ⊗ T) ≫ (𝟙 q₁ ⊗ₘ (assoc y₁ (y₂ ⊗ q₂) (p₂ ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ q₂ (p₂ ⊗ T)))))) ≫ (𝟙 p₁ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ q₂ (p₂ ⊗ T)) ≫ assocInv y₁ (y₂ ⊗ q₂) (p₂ ⊗ T))) ≫ assocInv q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₂ ⊗ T))) ≫ assocInv p₁ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) (p₂ ⊗ T) ≫ (braid p₁ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ₘ 𝟙 (p₂ ⊗ T)) ≫ assoc (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) p₁ (p₂ ⊗ T) ≫ assoc q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₁ ⊗ (p₂ ⊗ T)) ≫ (𝟙 q₁ ⊗ₘ (assoc y₁ (y₂ ⊗ q₂) (p₁ ⊗ (p₂ ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ q₂ (p₁ ⊗ (p₂ ⊗ T))))) = eqToHom (by simp only [tensorObj_assoc]) ≫ (assocInv p₁ p₂ ((q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ T) ≫ assocInv (p₁ ⊗ p₂) (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) T ≫ (braid (p₁ ⊗ p₂) (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ₘ 𝟙 T) ≫ assoc (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) (p₁ ⊗ p₂) T ≫ (𝟙 (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ₘ assoc p₁ p₂ T)) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    rw [(isCast_hexSVar₁ p₁ p₂ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂)))).choose]
    simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [reassoc_of% hβ, hδ, hγ, hα]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% (jumpCross_under_natural p₁ p₂ ((assoc q₁ q₂ (y₁ ⊗ y₂) ≫ (𝟙 q₁ ⊗ₘ (braid q₂ (y₁ ⊗ y₂) ≫ assoc y₁ y₂ q₂)))) T)]

/-- **The braid part of the late region**: the L braid word followed by the crossing of `q₂` over the sink pair is the R braid word
(`late_region_core` after the far commutations: `a` past the two jumps, the crossing past `e`). -/
@[reassoc]
theorem late_region_braid (p₁ p₂ q₁ q₂ x y₁ y₂ t : B) :
    assocInv p₁ p₂ (q₁ ⊗ (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t))))) ≫ assocInv (p₁ ⊗ p₂) q₁ (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t)))) ≫ (braid (p₁ ⊗ p₂) q₁ ⊗ₘ 𝟙 (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t))))) ≫ assoc q₁ (p₁ ⊗ p₂) (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t)))) ≫ (𝟙 q₁ ⊗ₘ assoc p₁ p₂ (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t))))) ≫ (𝟙 q₁ ⊗ₘ (assocInv p₁ p₂ (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t)))) ≫ assocInv (p₁ ⊗ p₂) q₂ (x ⊗ (y₁ ⊗ (y₂ ⊗ t))) ≫ (braid (p₁ ⊗ p₂) q₂ ⊗ₘ 𝟙 (x ⊗ (y₁ ⊗ (y₂ ⊗ t)))) ≫ assoc q₂ (p₁ ⊗ p₂) (x ⊗ (y₁ ⊗ (y₂ ⊗ t))) ≫ (𝟙 q₂ ⊗ₘ assoc p₁ p₂ (x ⊗ (y₁ ⊗ (y₂ ⊗ t)))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 x ⊗ₘ assocInv y₁ y₂ t) ≫ assocInv x (y₁ ⊗ y₂) t ≫ (braid x (y₁ ⊗ y₂) ⊗ₘ 𝟙 t) ≫ assoc (y₁ ⊗ y₂) x t ≫ assoc y₁ y₂ (x ⊗ t))))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ assocInv y₁ y₂ (x ⊗ t)) ≫ assocInv p₂ (y₁ ⊗ y₂) (x ⊗ t) ≫ (braid p₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (x ⊗ t)) ≫ assoc (y₁ ⊗ y₂) p₂ (x ⊗ t) ≫ assoc y₁ y₂ (p₂ ⊗ (x ⊗ t)))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ assocInv y₁ y₂ (p₂ ⊗ (x ⊗ t))) ≫ assocInv p₁ (y₁ ⊗ y₂) (p₂ ⊗ (x ⊗ t)) ≫ (braid p₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (p₂ ⊗ (x ⊗ t))) ≫ assoc (y₁ ⊗ y₂) p₁ (p₂ ⊗ (x ⊗ t)) ≫ assoc y₁ y₂ (p₁ ⊗ (p₂ ⊗ (x ⊗ t))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (braid p₁ (p₂ ⊗ (x ⊗ t)) ≫ assoc p₂ (x ⊗ t) p₁ ≫ (𝟙 p₂ ⊗ₘ assoc x t p₁))))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ assocInv y₁ y₂ (p₂ ⊗ (x ⊗ (t ⊗ p₁)))) ≫ assocInv q₂ (y₁ ⊗ y₂) (p₂ ⊗ (x ⊗ (t ⊗ p₁))) ≫ (braid q₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (p₂ ⊗ (x ⊗ (t ⊗ p₁)))) ≫ assoc (y₁ ⊗ y₂) q₂ (p₂ ⊗ (x ⊗ (t ⊗ p₁))) ≫ assoc y₁ y₂ (q₂ ⊗ (p₂ ⊗ (x ⊗ (t ⊗ p₁)))))) =
    (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 x ⊗ₘ assocInv y₁ y₂ t) ≫ assocInv x (y₁ ⊗ y₂) t ≫ (braid x (y₁ ⊗ y₂) ⊗ₘ 𝟙 t) ≫ assoc (y₁ ⊗ y₂) x t ≫ assoc y₁ y₂ (x ⊗ t))))))))) ≫ (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ assocInv y₁ y₂ (x ⊗ t)) ≫ assocInv q₂ (y₁ ⊗ y₂) (x ⊗ t) ≫ (braid q₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (x ⊗ t)) ≫ assoc (y₁ ⊗ y₂) q₂ (x ⊗ t) ≫ assoc y₁ y₂ (q₂ ⊗ (x ⊗ t)))))))) ≫ (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ q₂ (x ⊗ t)) ≫ assocInv y₁ (y₂ ⊗ q₂) (x ⊗ t))) ≫ assocInv q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (x ⊗ t))) ≫ assocInv p₂ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) (x ⊗ t) ≫ (braid p₂ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ₘ 𝟙 (x ⊗ t)) ≫ assoc (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) p₂ (x ⊗ t) ≫ assoc q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₂ ⊗ (x ⊗ t)) ≫ (𝟙 q₁ ⊗ₘ (assoc y₁ (y₂ ⊗ q₂) (p₂ ⊗ (x ⊗ t)) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ q₂ (p₂ ⊗ (x ⊗ t))))))) ≫ (𝟙 p₁ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ q₂ (p₂ ⊗ (x ⊗ t))) ≫ assocInv y₁ (y₂ ⊗ q₂) (p₂ ⊗ (x ⊗ t)))) ≫ assocInv q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₂ ⊗ (x ⊗ t)))) ≫ assocInv p₁ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) (p₂ ⊗ (x ⊗ t)) ≫ (braid p₁ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ₘ 𝟙 (p₂ ⊗ (x ⊗ t))) ≫ assoc (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) p₁ (p₂ ⊗ (x ⊗ t)) ≫ assoc q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₁ ⊗ (p₂ ⊗ (x ⊗ t))) ≫ (𝟙 q₁ ⊗ₘ (assoc y₁ (y₂ ⊗ q₂) (p₁ ⊗ (p₂ ⊗ (x ⊗ t))) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ q₂ (p₁ ⊗ (p₂ ⊗ (x ⊗ t)))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid p₁ (p₂ ⊗ (x ⊗ t)) ≫ assoc p₂ (x ⊗ t) p₁ ≫ (𝟙 p₂ ⊗ₘ assoc x t p₁))))))))) := by
  rw [← jumpCross_rest_past_under_assoc q₁ p₁ p₂ q₂, ← jumpCross_rest_past_assoc p₁ p₂ q₁, ov_rest_past_under q₁ q₂ y₁ y₂,
    late_region_core_assoc]

/-- **The late region** of the κ-square (G4's `lcgRemA` Σ-squares `PentLnAStep2`, `Lcj1CStep8`, factors `[12..18]` of κ(w) against
`[12..17]` of κ(w')): the braid words differ by the crossing of `q₂` over the sink pair, which the sink absorbs (`slideUnderT`). -/
@[reassoc]
theorem late_region_eq (p₁ p₂ q₁ q₂ x y₁ y₂ t : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    assocInv p₁ p₂ (q₁ ⊗ (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t))))) ≫ assocInv (p₁ ⊗ p₂) q₁ (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t)))) ≫ (braid (p₁ ⊗ p₂) q₁ ⊗ₘ 𝟙 (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t))))) ≫ assoc q₁ (p₁ ⊗ p₂) (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t)))) ≫ (𝟙 q₁ ⊗ₘ assoc p₁ p₂ (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t))))) ≫ (𝟙 q₁ ⊗ₘ (assocInv p₁ p₂ (q₂ ⊗ (x ⊗ (y₁ ⊗ (y₂ ⊗ t)))) ≫ assocInv (p₁ ⊗ p₂) q₂ (x ⊗ (y₁ ⊗ (y₂ ⊗ t))) ≫ (braid (p₁ ⊗ p₂) q₂ ⊗ₘ 𝟙 (x ⊗ (y₁ ⊗ (y₂ ⊗ t)))) ≫ assoc q₂ (p₁ ⊗ p₂) (x ⊗ (y₁ ⊗ (y₂ ⊗ t))) ≫ (𝟙 q₂ ⊗ₘ assoc p₁ p₂ (x ⊗ (y₁ ⊗ (y₂ ⊗ t)))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 x ⊗ₘ assocInv y₁ y₂ t) ≫ assocInv x (y₁ ⊗ y₂) t ≫ (braid x (y₁ ⊗ y₂) ⊗ₘ 𝟙 t) ≫ assoc (y₁ ⊗ y₂) x t ≫ assoc y₁ y₂ (x ⊗ t))))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ assocInv y₁ y₂ (x ⊗ t)) ≫ assocInv p₂ (y₁ ⊗ y₂) (x ⊗ t) ≫ (braid p₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (x ⊗ t)) ≫ assoc (y₁ ⊗ y₂) p₂ (x ⊗ t) ≫ assoc y₁ y₂ (p₂ ⊗ (x ⊗ t)))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p₁ ⊗ₘ assocInv y₁ y₂ (p₂ ⊗ (x ⊗ t))) ≫ assocInv p₁ (y₁ ⊗ y₂) (p₂ ⊗ (x ⊗ t)) ≫ (braid p₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (p₂ ⊗ (x ⊗ t))) ≫ assoc (y₁ ⊗ y₂) p₁ (p₂ ⊗ (x ⊗ t)) ≫ assoc y₁ y₂ (p₁ ⊗ (p₂ ⊗ (x ⊗ t))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (braid p₁ (p₂ ⊗ (x ⊗ t)) ≫ assoc p₂ (x ⊗ t) p₁ ≫ (𝟙 p₂ ⊗ₘ assoc x t p₁))))))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ (assocInv y₁ y₂ (p₂ ⊗ (x ⊗ (t ⊗ p₁))) ≫ (F ⊗ₘ 𝟙 (p₂ ⊗ (x ⊗ (t ⊗ p₁)))) ≫ lunit (p₂ ⊗ (x ⊗ (t ⊗ p₁))))))) =
    (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 x ⊗ₘ assocInv y₁ y₂ t) ≫ assocInv x (y₁ ⊗ y₂) t ≫ (braid x (y₁ ⊗ y₂) ⊗ₘ 𝟙 t) ≫ assoc (y₁ ⊗ y₂) x t ≫ assoc y₁ y₂ (x ⊗ t))))))))) ≫ (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ assocInv y₁ y₂ (x ⊗ t)) ≫ assocInv q₂ (y₁ ⊗ y₂) (x ⊗ t) ≫ (braid q₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (x ⊗ t)) ≫ assoc (y₁ ⊗ y₂) q₂ (x ⊗ t) ≫ assoc y₁ y₂ (q₂ ⊗ (x ⊗ t)))))))) ≫ (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ q₂ (x ⊗ t)) ≫ assocInv y₁ (y₂ ⊗ q₂) (x ⊗ t))) ≫ assocInv q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (x ⊗ t))) ≫ assocInv p₂ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) (x ⊗ t) ≫ (braid p₂ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ₘ 𝟙 (x ⊗ t)) ≫ assoc (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) p₂ (x ⊗ t) ≫ assoc q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₂ ⊗ (x ⊗ t)) ≫ (𝟙 q₁ ⊗ₘ (assoc y₁ (y₂ ⊗ q₂) (p₂ ⊗ (x ⊗ t)) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ q₂ (p₂ ⊗ (x ⊗ t))))))) ≫ (𝟙 p₁ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ q₂ (p₂ ⊗ (x ⊗ t))) ≫ assocInv y₁ (y₂ ⊗ q₂) (p₂ ⊗ (x ⊗ t)))) ≫ assocInv q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₂ ⊗ (x ⊗ t)))) ≫ assocInv p₁ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) (p₂ ⊗ (x ⊗ t)) ≫ (braid p₁ (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) ⊗ₘ 𝟙 (p₂ ⊗ (x ⊗ t))) ≫ assoc (q₁ ⊗ (y₁ ⊗ (y₂ ⊗ q₂))) p₁ (p₂ ⊗ (x ⊗ t)) ≫ assoc q₁ (y₁ ⊗ (y₂ ⊗ q₂)) (p₁ ⊗ (p₂ ⊗ (x ⊗ t))) ≫ (𝟙 q₁ ⊗ₘ (assoc y₁ (y₂ ⊗ q₂) (p₁ ⊗ (p₂ ⊗ (x ⊗ t))) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ q₂ (p₁ ⊗ (p₂ ⊗ (x ⊗ t)))))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid p₁ (p₂ ⊗ (x ⊗ t)) ≫ assoc p₂ (x ⊗ t) p₁ ≫ (𝟙 p₂ ⊗ₘ assoc x t p₁))))))))) ≫ (𝟙 q₁ ⊗ₘ (assocInv y₁ y₂ (q₂ ⊗ (p₂ ⊗ (x ⊗ (t ⊗ p₁)))) ≫ (F ⊗ₘ 𝟙 (q₂ ⊗ (p₂ ⊗ (x ⊗ (t ⊗ p₁))))) ≫ lunit (q₂ ⊗ (p₂ ⊗ (x ⊗ (t ⊗ p₁)))))) := by
  rw [sink_slide_under q₁ F q₂, ← late_region_braid_assoc]

/-- A one-sided tensor with the unit strand is the 1-cell between the unit casts. -/
theorem tensorHom_id_unit_eq {X X' : B} (f : X ⟶ X') :
    f ⊗ₘ 𝟙 (unitObj B) = eqToHom (tensorObj_unit X) ≫ f ≫ eqToHom (tensorObj_unit X').symm :=
  (conj_eqToHom_iff_heq _ _ (tensorObj_unit X) (tensorObj_unit X')).2 (heq_tensorHom_id_unit f)

/-- **The crossing of `Z` over the sink pair, then the top-empty sink of `G` under `Z` and the sink of the pair with the rest `Z`, is the
top-empty sink of `G` under the pair's upper strand and the top-empty sink of the pair under `Z`** (the end of the late region). -/
@[reassoc]
theorem top_sink_cross_eq {Z y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : R ⟶ unitObj B) :
    ((𝟙 Z ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv Z (y₁ ⊗ y₂) R ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) Z R ≫ assoc y₁ y₂ (Z ⊗ R)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 Z ⊗ₘ G) ≫ runit Z))) ≫ (assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) =
      (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ G) ≫ runit y₂))) ≫ ((𝟙 Z ⊗ₘ F) ≫ runit Z) := by
  rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_comp]
  simp only [Category.assoc]
  rw [← ov_rest_past_assoc Z y₁ y₂ G, slideUnderTop_src_eq_tgt F Z]
  simp only [Category.assoc]
  congr 1
  rw [tensorHom_id_unit_eq (braid Z (y₁ ⊗ y₂))]
  simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, runit_eqToHom, lunit_eqToHom]

/-- `top_sink_cross_eq` under one more strand `x`. -/
@[reassoc]
theorem top_sink_cross_eq_under (x : B) {Z y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : R ⟶ unitObj B) :
    (𝟙 x ⊗ₘ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv Z (y₁ ⊗ y₂) R ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) Z R ≫ assoc y₁ y₂ (Z ⊗ R))) ≫ (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 Z ⊗ₘ G) ≫ runit Z)))) ≫ (𝟙 x ⊗ₘ (assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z)) =
      (𝟙 x ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ G) ≫ runit y₂)))) ≫ (𝟙 x ⊗ₘ ((𝟙 Z ⊗ₘ F) ≫ runit Z)) := by
  rw [← id_tensorHom_comp, ← id_tensorHom_comp, ← id_tensorHom_comp, top_sink_cross_eq]

/-! ## The sink under one crossing strand (the Σ-cores of the late heads) -/

/-- **A sink under one crossing strand** (`star_core_g` with the sink as the slot, `pre₁ = [Z]`): the strand `Z` crosses over the pair
`y₁ y₂`, which the sink `F` then consumes at the top, its partner `E` under `Z` (κ(w)); against the sink one strand down (κ(w')). -/
theorem sink_under_cross {Z y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {T T' : B} (E : T ⟶ T') :
    CastConj (((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ assoc y₁ y₂ (Z ⊗ T)) ◁ (sinkBottomPast F (𝟙 Z ⊗ₘ E)).inv) (tlComp₂₂ Z (sinkBottomPast F E).symm).hom := by
  obtain ⟨hb, eb⟩ := IsCastHom.braid_unit_snd Z
  have hc₁ : IsCastIso (blockInterchange (braid Z (y₁ ⊗ y₂)) E) := isCast_blockInterchange_braid_fst E
  have hc₂ : IsCastIso (blockInterchange (braid Z (unitObj B)) E) := isCast_blockInterchange_braid_fst E
  have rows := braidSlide_rows_of_partner F E (M := Z) (R := Z ⊗ T) (R' := Z ⊗ T') rfl rfl (𝟙 Z ⊗ₘ E) HEq.rfl
  have hcross : HEq ((𝟙 Z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv Z (y₁ ⊗ y₂) T ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) Z T ≫ assoc y₁ y₂ (Z ⊗ T)) (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) := by
    simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  have hX : Z ⊗ T' = (Z ⊗ unitObj B) ⊗ T' := by simp only [tensorObj_unit]
  have hY : Z ⊗ T' = (unitObj B ⊗ Z) ⊗ T' := by simp only [unit_tensorObj]
  have hc₂e : HEq (𝟙 (Z ⊗ T')) (braid Z (unitObj B) ⊗ₘ 𝟙 T') := by
    rw [eb, eqToHom_tensorHom_id]
    exact heq_of_eq_conj hX hY (by simp only [eqToHom_trans, Category.id_comp])
  have star := star_core_g (B := B) [] [Z] [] F (F ⊗ₘ 𝟙 Z) E (braid Z (y₁ ⊗ y₂)) (braid Z (unitObj B))
    (by simpa only [nestHom] using braid_natural_id_fst F) hc₁ hc₂
    (sinkBottomPast F E).symm (tensorObj_assoc y₁ y₂ T).symm (unit_tensorObj T').symm
    (heq_sink_src F E).symm (heq_sink_tgt F E).symm (heq_sinkBottomPast_inv F E)
    (sinkBottomPast F (𝟙 Z ⊗ₘ E)).symm (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj])
    ((heq_sink_src F _).symm.trans rows.2.1) ((heq_sink_tgt F _).symm.trans rows.2.2)
    ((heq_sinkBottomPast_inv F _).trans ((heq_of_eq (blockInterchange_inv_eq_interchanger_hom F _)).symm.trans rows.1))
    _ hcross (𝟙 _) hc₂e
  simp only [nestComp₂₂, nestHom, Iso.symm_hom] at star
  have hid : CastConj ((tlComp₂₂ Z (sinkBottomPast F E).symm).hom ▷ 𝟙 (Z ⊗ T')) (tlComp₂₂ Z (sinkBottomPast F E).symm).hom := by
    rw [Bicategory.whiskerRight_id]
    exact CastConj.symm (CastConj.comp_left (IsCastIso.rightUnitor _) ((CastConj.refl _).comp_right (IsCastIso.rightUnitor _).inv))
  exact CastConj.of_both star hid

/-- `sink_under_cross` in the top-empty spelling: the swap of the pair's sink with a sink `G` under `Z` (`tlComp₂₂Top Z`, `sinkTopEmptyPast`,
κ(w)) against the crossing of `Z` over the pair followed by the swap with the unit-tailed event `(𝟙 Z ⊗ G) ≫ runit Z` (κ(w')). -/
theorem sink_under_cross_top {Z y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : R ⟶ unitObj B) :
    CastConj (tlComp₂₂Top Z (sinkTopEmptyPast F G).symm).hom
      (((𝟙 Z ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv Z (y₁ ⊗ y₂) R ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) Z R ≫ assoc y₁ y₂ (Z ⊗ R)) ◁ (sinkBottomPast F ((𝟙 Z ⊗ₘ G) ≫ runit Z)).inv) := by
  have h₁ : CastConj (tlComp₂₂ Z (sinkTopEmptyPast F G).symm).hom (tlComp₂₂ Z (sinkBottomPast F G).symm).hom :=
    CastConj.tlComp₂₂_congr Z (CastConj.sinkTopEmptyPast_vs_bottom F G).inv.symm
  have h₃ : CastConj ((sinkBottomPast F (𝟙 Z ⊗ₘ G)).inv ▷ runit Z) (sinkBottomPast F ((𝟙 Z ⊗ₘ G) ≫ runit Z)).inv := by
    have := CastConj.inv (W := whiskerRightIso (sinkBottomPast F (𝟙 Z ⊗ₘ G)) (runit Z))
      (e := sinkBottomPast F ((𝟙 Z ⊗ₘ G) ≫ runit Z)) (sinkBottomPast_whiskerRight_runit F (𝟙 Z ⊗ₘ G))
    simpa only [whiskerRightIso_inv] using this
  simp only [tlComp₂₂Top, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  exact CastConj.trans (h₃.whiskerLeft _) (CastConj.trans (CastConj.whiskerLeft_whiskerRight _ _ _).symm
    (CastConj.trans ((sink_under_cross F G).symm.whiskerRight (runit Z)) (h₁.whiskerRight (runit Z))))

/-- From the core `CastConj (bb ◁ τ.hom) σ.hom` of a Σ-square head to the head itself: under one more strand `x`, in the engine's splice,
the κ(w') prefix carrying the extra letter `bb`. -/
theorem _root_.Cattrace.CastConj.under_splice_of_core (x : B) {Y Z₁ Z₂ W U : B} {a : Y ⟶ Z₁} {b : Z₁ ⟶ W} {a' : Y ⟶ Z₂} {b' : Z₂ ⟶ W}
    (σ : a ≫ b ≅ a' ≫ b') {Y₁ Z₃ Z₄ : B} (bb : Y ⟶ Y₁) {c : Y₁ ⟶ Z₃} {d : Z₃ ⟶ W} {c' : Y₁ ⟶ Z₄} {d' : Z₄ ⟶ W} (τ : c ≫ d ≅ c' ≫ d')
    (rest : x ⊗ W ⟶ U) (h : CastConj (bb ◁ τ.hom) σ.hom) :
    CastConj ((α_ _ _ _).inv ≫ (tlComp₂₂ x σ).hom ▷ rest ≫ (α_ _ _ _).hom)
      ((𝟙 x ⊗ₘ bb) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ x τ).hom ▷ rest ≫ (α_ _ _ _).hom)) := by
  have h' : CastConj (bb ◁ τ.hom) (σ.hom ▷ 𝟙 W) := by
    rw [Bicategory.whiskerRight_id]
    exact CastConj.comp_left (IsCastIso.rightUnitor _) (CastConj.comp_right h (IsCastIso.rightUnitor _).inv)
  have C := CastConj.tlComp₂₂_whisker x h'
  rw [id_tensorHom_id, Bicategory.whiskerRight_id] at C
  have C' : CastConj ((𝟙 x ⊗ₘ bb) ◁ (tlComp₂₂ x τ).hom) (tlComp₂₂ x σ).hom :=
    CastConj.of_comp_cast rfl (IsCastIso.rightUnitor _).inv (CastConj.of_cast_comp rfl (IsCastIso.rightUnitor _) C)
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right ?_ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv)
    (CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))
  exact CastConj.trans (CastConj.whiskerLeft_whiskerRight _ _ _).symm (CastConj.whiskerRight C'.symm rest)

/-- A κ-square head whose κ(w') prefix is the κ(w) prefix followed by one more letter `f`. -/
theorem _root_.Cattrace.CastConj.of_prefix_eq {Z X X' Y : B} {u : Z ⟶ X} {f : X ⟶ X'} {v : Z ⟶ X'} (hv : v = u ≫ f)
    {s t : X ⟶ Y} {W : s ⟶ t} {s' t' : X' ⟶ Y} {θ : s' ⟶ t'} (h : CastConj W (f ◁ θ)) : CastConj (u ◁ W) (v ◁ θ) := by
  subst hv; exact CastConj.trans (CastConj.whiskerLeft_whiskerLeft u f θ).symm (CastConj.whiskerLeft u h)

/-! ## A sink past a source on disjoint strands: the two spellings of the swap -/

/-- `tensor_map₂_heq_fst` over equal 0-cells. -/
theorem tensor_map₂_heq_fst' {X X' X₀ X₀' Y Y' : B} (hX : X = X₀) (hX' : X' = X₀') {a b : X ⟶ X'} {a' b' : X₀ ⟶ X₀'}
    {θ : a ⟶ b} {θ' : a' ⟶ b'} {c d : Y ⟶ Y'} (x : c ⟶ d) (ha : HEq a a') (hb : HEq b b') (h : HEq θ θ') :
    HEq ((tensorFun B).map₂ (θ ×ₘ x) : (a ⊗ₘ c) ⟶ (b ⊗ₘ d)) ((tensorFun B).map₂ (θ' ×ₘ x) : (a' ⊗ₘ c) ⟶ (b' ⊗ₘ d)) := by
  subst hX hX'; cases eq_of_heq ha; cases eq_of_heq hb; cases eq_of_heq h; rfl

/-- **The swap of a sink with a source on disjoint strands, in its two spellings**: the sink `F` of the top pair moved past the source
`S` born on the rest (`sinkBottomPast F (src S R)`, read backwards: the source first, under the pair) against the source `S` moved past
the sink letter (`srcBottomPast S (sink F R)`: the source first, at the top). Both are `Σ_{F,S}` with the rest `R` carried
(`interchanger_tensorHom_id_heq`); `Σ_{F,S}` against `Σ_{S,F}⁻¹` is `sigma_past_cross_bundles`, its unit braids casts. -/
theorem sink_src_swap_core {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) (R : B) :
    CastConj (sinkBottomPast F (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)).inv
      (srcBottomPast S (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)).hom := by
  obtain ⟨hb₁, eb₁⟩ := IsCastHom.braid_unit_snd (y₁ ⊗ y₂)
  obtain ⟨hb₂, eb₂⟩ := IsCastHom.braid_unit_fst (z₁ ⊗ z₂)
  have hYR : y₁ ⊗ (y₂ ⊗ R) = (y₁ ⊗ y₂) ⊗ R := (tensorObj_assoc _ _ _).symm
  have hR0 : R = unitObj B ⊗ R := (unit_tensorObj R).symm
  -- the flat core, inverted: Σ_{S,F} against Σ_{F,S}⁻¹ between the unit braids
  have core := CastConj.inv (W := whiskerRightIso (blockInterchange F S) (braid (unitObj B) (z₁ ⊗ z₂)))
    (e := whiskerLeftIso (braid (y₁ ⊗ y₂) (unitObj B)) (blockInterchange S F).symm) (CastConj.sigma_past_cross_bundles F S)
  simp only [whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv] at core
  have hcore : HEq (blockInterchange S F).hom (blockInterchange F S).inv := by
    have h := heq_of_castConj core
    rw [eb₁, eb₂] at h
    exact ((heq_eqToHom_whiskerLeft _ _).symm.trans h).trans (heq_whiskerRight_eqToHom _ _)
  obtain ⟨p, q, -⟩ := core
  rw [eb₁, eb₂] at p q
  have ha : HEq ((𝟙 (unitObj B) ⊗ₘ F) ≫ (S ⊗ₘ 𝟙 (unitObj B))) ((F ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ S)) := by
    refine (conj_eqToHom_iff_heq _ _ hb₁.symm hb₂.symm).1 ?_
    rw [← p, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hb : HEq ((S ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ F)) ((𝟙 (y₁ ⊗ y₂) ⊗ₘ S) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂))) := by
    refine (conj_eqToHom_iff_heq _ _ hb₁.symm hb₂.symm).1 ?_
    rw [q, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have eSF : (blockInterchange S F).hom = (interchanger S F).inv := by rw [← blockInterchange_symm_eq_interchanger]; rfl
  rw [eSF, blockInterchange_inv_eq_interchanger_hom] at hcore
  have hrest := tensor_map₂_heq_fst' (B := B) (by simp only [unit_tensorObj, tensorObj_unit])
    (by simp only [unit_tensorObj, tensorObj_unit]) (𝟙 (𝟙 R)) ha hb hcore
  -- the W side: `sinkBottomPast F (src S R)⁻¹` is `Σ_{F, S ⊗ 𝟙 R}`
  have hW : HEq (sinkBottomPast F (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)).inv (interchanger F (S ⊗ₘ 𝟙 R)).hom :=
    (heq_sinkBottomPast_inv F _).trans
      (interchanger_hom_congr_heq rfl rfl hR0 (tensorObj_assoc z₁ z₂ R).symm HEq.rfl (heq_srcLetter S R))
  -- the θ side: `srcBottomPast S (sink F R)` is `Σ_{S, F ⊗ 𝟙 R}⁻¹`
  have hθ : HEq (srcBottomPast S (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)).hom (interchanger S (F ⊗ₘ 𝟙 R)).inv := by
    refine (heq_srcBottomPast_hom S _).trans ?_
    have e₁ : (blockInterchange S (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)).hom =
        (interchanger S (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)).inv := by
      rw [← blockInterchange_symm_eq_interchanger]; rfl
    rw [e₁]
    refine Iso.heq_inv_of_heq_hom (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj]) ?_ ?_
      (interchanger_hom_congr_heq rfl rfl hYR hR0 HEq.rfl (heq_sinkLetter F R))
    · exact heq_comp_congr (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj]) (heq_tensorHom_congr S hYR hYR (heq_id' hYR))
        (heq_id_tensorHom_congr (z₁ ⊗ z₂) hYR hR0 (heq_sinkLetter F R))
    · exact heq_comp_congr (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj]) (by simp only [unit_tensorObj]) (heq_id_tensorHom_congr (unitObj B) hYR hR0 (heq_sinkLetter F R))
        (heq_tensorHom_congr S hR0 hR0 (heq_id' hR0))
  -- the rest law on the θ side (the inverse of `interchanger_tensorHom_id_heq`)
  have hθrest : HEq (interchanger S (F ⊗ₘ 𝟙 R)).inv
      ((tensorFun B).map₂Iso (show (((S ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ F)) ×ₘ 𝟙 R) ≅
        (((𝟙 (unitObj B) ⊗ₘ F) ≫ (S ⊗ₘ 𝟙 (unitObj B))) ×ₘ 𝟙 R) from
        Iso.prod (D := (R ⟶ R)) (interchanger S F) (Iso.refl (𝟙 R)))).inv := by
    refine Iso.heq_inv_of_heq_hom (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc, tensorObj_unit, unit_tensorObj]) ?_ ?_
      (interchanger_tensorHom_id_heq S F R).symm
    · show HEq ((S ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ R)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ (F ⊗ₘ 𝟙 R))) (((S ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ F)) ⊗ₘ 𝟙 R)
      rw [comp_tensorHom_id]
      exact heq_comp_congr (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc, tensorObj_unit, unit_tensorObj])
        (heq_tensorHom_id_id S (y₁ ⊗ y₂) R).symm (heq_tensorHom_assoc (𝟙 (z₁ ⊗ z₂)) F (𝟙 R)).symm
    · show HEq ((𝟙 (unitObj B) ⊗ₘ (F ⊗ₘ 𝟙 R)) ≫ (S ⊗ₘ 𝟙 (unitObj B ⊗ R))) (((𝟙 (unitObj B) ⊗ₘ F) ≫ (S ⊗ₘ 𝟙 (unitObj B))) ⊗ₘ 𝟙 R)
      rw [comp_tensorHom_id]
      exact heq_comp_congr (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc, tensorObj_unit, unit_tensorObj])
        (heq_tensorHom_assoc (𝟙 (unitObj B)) F (𝟙 R)).symm (heq_tensorHom_id_id S (unitObj B) R).symm
  refine CastConj.of_heq_same rfl ?_ (hθ.trans (hθrest.trans (hrest.trans ((interchanger_tensorHom_id_heq F S R).trans hW.symm))))
  rw [jumpUnderStrand_two S y₁ y₂ R]
  have hj := jumpCross_two_sink z₁ z₂ y₁ y₂ R F
  simp only [Category.assoc] at hj ⊢
  rw [hj]

/-! ## §8 (v4) A strand over a three-block splits (the lcgRemA `b`-region castEnds) -/

/-- **A strand over a three-block splits** (hexagon R): the letter `X ▷ (Y₁ Y₂ Y₃)` with the rest `T` is `X ▷ Y₁` (rest `Y₂ ⊗ (Y₃ ⊗ T)`)
followed, under `Y₁`, by `X ▷ (Y₂ Y₃)` (rest `T`), in the engine's letter spellings. -/
theorem ov3_split (X Y₁ Y₂ Y₃ T : B) :
    (𝟙 X ⊗ₘ ((𝟙 Y₁ ⊗ₘ assocInv Y₂ Y₃ T) ≫ assocInv Y₁ (Y₂ ⊗ Y₃) T)) ≫ assocInv X (Y₁ ⊗ (Y₂ ⊗ Y₃)) T ≫
      (braid X (Y₁ ⊗ (Y₂ ⊗ Y₃)) ⊗ₘ 𝟙 T) ≫ assoc (Y₁ ⊗ (Y₂ ⊗ Y₃)) X T ≫ assoc Y₁ (Y₂ ⊗ Y₃) (X ⊗ T) ≫
      (𝟙 Y₁ ⊗ₘ assoc Y₂ Y₃ (X ⊗ T)) =
    (assocInv X Y₁ (Y₂ ⊗ (Y₃ ⊗ T)) ≫ (braid X Y₁ ⊗ₘ 𝟙 (Y₂ ⊗ (Y₃ ⊗ T))) ≫ assoc Y₁ X (Y₂ ⊗ (Y₃ ⊗ T))) ≫
      (𝟙 Y₁ ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y₂ Y₃ T) ≫ assocInv X (Y₂ ⊗ Y₃) T ≫ (braid X (Y₂ ⊗ Y₃) ⊗ₘ 𝟙 T) ≫ assoc (Y₂ ⊗ Y₃) X T ≫
        assoc Y₂ Y₃ (X ⊗ T))) := by
  rw [(isCast_hexRVar₁ X Y₁ (Y₂ ⊗ Y₃)).choose]
  simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom,
    id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [tensorHom_id_congr_eq (braid X Y₁) (tensorObj_assoc Y₂ Y₃ T)]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- `ov3_split` under one strand. -/
theorem ov3_split_under (x X Y₁ Y₂ Y₃ T : B) :
    𝟙 x ⊗ₘ ((𝟙 X ⊗ₘ ((𝟙 Y₁ ⊗ₘ assocInv Y₂ Y₃ T) ≫ assocInv Y₁ (Y₂ ⊗ Y₃) T)) ≫ assocInv X (Y₁ ⊗ (Y₂ ⊗ Y₃)) T ≫
      (braid X (Y₁ ⊗ (Y₂ ⊗ Y₃)) ⊗ₘ 𝟙 T) ≫ assoc (Y₁ ⊗ (Y₂ ⊗ Y₃)) X T ≫ assoc Y₁ (Y₂ ⊗ Y₃) (X ⊗ T) ≫
      (𝟙 Y₁ ⊗ₘ assoc Y₂ Y₃ (X ⊗ T))) =
    (𝟙 x ⊗ₘ (assocInv X Y₁ (Y₂ ⊗ (Y₃ ⊗ T)) ≫ (braid X Y₁ ⊗ₘ 𝟙 (Y₂ ⊗ (Y₃ ⊗ T))) ≫ assoc Y₁ X (Y₂ ⊗ (Y₃ ⊗ T)))) ≫
      (𝟙 x ⊗ₘ (𝟙 Y₁ ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y₂ Y₃ T) ≫ assocInv X (Y₂ ⊗ Y₃) T ≫ (braid X (Y₂ ⊗ Y₃) ⊗ₘ 𝟙 T) ≫ assoc (Y₂ ⊗ Y₃) X T ≫
        assoc Y₂ Y₃ (X ⊗ T)))) := by
  rw [← id_tensorHom_comp, ov3_split]

/-- `ov3_split` under two strands. -/
theorem ov3_split_under₂ (x y X Y₁ Y₂ Y₃ T : B) :
    𝟙 x ⊗ₘ (𝟙 y ⊗ₘ ((𝟙 X ⊗ₘ ((𝟙 Y₁ ⊗ₘ assocInv Y₂ Y₃ T) ≫ assocInv Y₁ (Y₂ ⊗ Y₃) T)) ≫ assocInv X (Y₁ ⊗ (Y₂ ⊗ Y₃)) T ≫
      (braid X (Y₁ ⊗ (Y₂ ⊗ Y₃)) ⊗ₘ 𝟙 T) ≫ assoc (Y₁ ⊗ (Y₂ ⊗ Y₃)) X T ≫ assoc Y₁ (Y₂ ⊗ Y₃) (X ⊗ T) ≫
      (𝟙 Y₁ ⊗ₘ assoc Y₂ Y₃ (X ⊗ T)))) =
    (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (assocInv X Y₁ (Y₂ ⊗ (Y₃ ⊗ T)) ≫ (braid X Y₁ ⊗ₘ 𝟙 (Y₂ ⊗ (Y₃ ⊗ T))) ≫ assoc Y₁ X (Y₂ ⊗ (Y₃ ⊗ T))))) ≫
      (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 Y₁ ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y₂ Y₃ T) ≫ assocInv X (Y₂ ⊗ Y₃) T ≫ (braid X (Y₂ ⊗ Y₃) ⊗ₘ 𝟙 T) ≫
        assoc (Y₂ ⊗ Y₃) X T ≫ assoc Y₂ Y₃ (X ⊗ T))))) := by
  rw [← id_tensorHom_comp, ← id_tensorHom_comp, ov3_split]

/-! ## §9 (v5) The hex·far castEnds: a strand over a four-block and a three-block against the six single jumps -/

/-- `ov_rest_past` under two strands. -/
@[reassoc]
theorem ov_rest_past_under₂ (x y X Y Z : B) {R R' : B} (k : R ⟶ R') :
    (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ k))))) ≫ (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y Z R') ≫ assocInv X (Y ⊗ Z) R' ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R') ≫ assoc (Y ⊗ Z) X R' ≫ assoc Y Z (X ⊗ R')))) =
      (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y Z R) ≫ assocInv X (Y ⊗ Z) R ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R) ≫ assoc (Y ⊗ Z) X R ≫ assoc Y Z (X ⊗ R)))) ≫ (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ k))))) := by
  have h := (Word.transport_isCast k (.whiskerL (.atom (some x)) (.whiskerL (.atom (some y)) (ovWordRest X Y Z)))).choose
  simpa only [ovWordRest, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, Category.assoc] using h

/-- **The crossing strand carries a top-empty sink**: `X ▷ (y₁ y₂)` with the rest `R`, then the sink `G` of the rest under `X`, is the sink of
the rest under the pair's upper strand followed by the restless crossing `X ▷ (y₁ y₂)`. -/
@[reassoc]
theorem ov_top_sink_carry (X y₁ y₂ : B) {R : B} (G : R ⟶ unitObj B) :
    ((𝟙 X ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv X (y₁ ⊗ y₂) R ≫ (braid X (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) X R ≫ assoc y₁ y₂ (X ⊗ R)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 X ⊗ₘ G) ≫ runit X))) =
      (𝟙 X ⊗ₘ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ G) ≫ runit y₂))) ≫ (braid X (y₁ ⊗ y₂) ≫ assoc y₁ y₂ X) := by
  rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_comp]
  simp only [Category.assoc]
  rw [← ov_rest_past_assoc X y₁ y₂ G]
  congr 1
  rw [tensorHom_id_unit_eq (braid X (y₁ ⊗ y₂))]
  simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, runit_eqToHom]

/-- `ov_top_sink_carry` under three strands. -/
@[reassoc]
theorem ov_top_sink_carry_under₃ (x y z X y₁ y₂ : B) {R : B} (G : R ⟶ unitObj B) :
    (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ ((𝟙 X ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv X (y₁ ⊗ y₂) R ≫ (braid X (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) X R ≫ assoc y₁ y₂ (X ⊗ R))))) ≫ (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 X ⊗ₘ G) ≫ runit X)))))) =
      (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (𝟙 X ⊗ₘ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ G) ≫ runit y₂)))))) ≫ (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (braid X (y₁ ⊗ y₂) ≫ assoc y₁ y₂ X)))) := by
  have h := congrArg (fun w => 𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ w))) (ov_top_sink_carry X y₁ y₂ G)
  simp only [id_tensorHom_comp, Category.assoc] at h ⊢
  exact h

/-- The kit's `slideUnderT` split, flat (the crossing's letters at the top level of the chain). -/
@[reassoc]
theorem sink_slide_flat {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z R : B) :
    𝟙 Z ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) = (𝟙 Z ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv Z (y₁ ⊗ y₂) R ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) Z R ≫ assoc y₁ y₂ (Z ⊗ R) ≫ assocInv y₁ y₂ (Z ⊗ R) ≫ (F ⊗ₘ 𝟙 (Z ⊗ R)) ≫ lunit (Z ⊗ R) := by
  rw [slideUnderT_src_eq_tgt F Z R]; simp only [Category.assoc]

/-- `sink_slide_under` under two strands. -/
@[reassoc]
theorem sink_slide_under₂ (x y : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z R : B) :
    𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 Z ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R))) =
      (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv Z (y₁ ⊗ y₂) R ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) Z R ≫ assoc y₁ y₂ (Z ⊗ R)))) ≫ (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (assocInv y₁ y₂ (Z ⊗ R) ≫ (F ⊗ₘ 𝟙 (Z ⊗ R)) ≫ lunit (Z ⊗ R)))) := by
  rw [slideUnderT_src_eq_tgt F Z R, id_tensorHom_comp, id_tensorHom_comp]; simp only [Category.assoc]

/-- The kit's `slideUnderTop` read backwards under three strands: the restless crossing `Z ▷ (y₁ y₂)` followed by the sink of the pair with
the rest `Z` is the top-empty sink of the pair under `Z`. -/
@[reassoc]
theorem top_of_cross_sink_under₃ (x y z : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) :
    (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (braid Z (y₁ ⊗ y₂) ≫ assoc y₁ y₂ Z)))) ≫ (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ (assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z)))) =
      𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ ((𝟙 Z ⊗ₘ F) ≫ runit Z))) := by
  have h := congrArg (fun w => 𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (𝟙 z ⊗ₘ w))) (slideUnderTop_src_eq_tgt F Z)
  simp only [id_tensorHom_comp, Category.assoc] at h ⊢
  exact h.symm

/-- **The sinks of the hex·far square** (`lcgRemA` `Lcj1CStep54`/`PentLnAStep53`): after the strand `p₀`'s jumps, κ(w′) carries the
crossings `u₄ ▷ (u₅ u₆)`, `u₁ ▷ (u₂ u₃)`, `u₁ ▷ (u₅ u₆)` into its sinks (`F₂` of `u₅ u₆` with the rest `u₁ u₄`, `F₃` of `u₂ u₃`), which κ(w)
sinks in place (`F₂` top-empty under `u₄`, `F₃` under `u₁`). -/
@[reassoc]
theorem hexfar54_sinks (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) (F₁ : u₇ ⊗ p₀ ⟶ unitObj B) (F₂ : u₅ ⊗ u₆ ⟶ unitObj B) (F₃ : u₂ ⊗ u₃ ⟶ unitObj B) :
    (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ assocInv u₅ u₆ (u₇ ⊗ p₀)) ≫ assocInv u₄ (u₅ ⊗ u₆) (u₇ ⊗ p₀) ≫ (braid u₄ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₇ ⊗ p₀)) ≫ assoc (u₅ ⊗ u₆) u₄ (u₇ ⊗ p₀) ≫ assoc u₅ u₆ (u₄ ⊗ (u₇ ⊗ p₀)))))))) ≫ (𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ (u₇ ⊗ p₀))) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ (u₇ ⊗ p₀)) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ (u₇ ⊗ p₀))) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ (u₇ ⊗ p₀)) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₄ ⊗ₘ F₁) ≫ runit u₄)))))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ (assocInv u₅ u₆ (u₁ ⊗ u₄) ≫ (F₂ ⊗ₘ 𝟙 (u₁ ⊗ u₄)) ≫ lunit (u₁ ⊗ u₄))))) ≫ assocInv u₂ u₃ (u₁ ⊗ u₄) ≫ (F₃ ⊗ₘ 𝟙 (u₁ ⊗ u₄)) ≫ lunit (u₁ ⊗ u₄) =
      (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ F₁) ≫ runit u₆)))))))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ F₂) ≫ runit u₄)))))) ≫ (𝟙 u₁ ⊗ₘ (assocInv u₂ u₃ u₄ ≫ (F₃ ⊗ₘ 𝟙 u₄) ≫ lunit u₄)) := by
  rw [← ov_rest_past_under₂_assoc u₂ u₃ u₁ u₅ u₆, ← ov_rest_past_assoc u₁ u₂ u₃, ov_top_sink_carry_under₃_assoc u₁ u₂ u₃ u₄ u₅ u₆ F₁,
    ov_rest_past_assoc u₁ u₂ u₃, ← sink_slide_under₂_assoc u₂ u₃ F₂ u₁ u₄, top_of_cross_sink_under₃_assoc u₂ u₃ u₁ F₂ u₄,
    ← ov_rest_past_assoc u₁ u₂ u₃, ← sink_slide_flat F₃ u₁ u₄]

/-- Two letters under the same strand merge (the reassociated form of `id_tensorHom_comp`). -/
theorem tl_merge₂ (x : B) {P Q S T : B} (g : P ⟶ Q) (g' : Q ⟶ S) (h : x ⊗ S ⟶ T) :
    (𝟙 x ⊗ₘ g) ≫ (𝟙 x ⊗ₘ g') ≫ h = (𝟙 x ⊗ₘ (g ≫ g')) ≫ h := by
  rw [id_tensorHom_comp, Category.assoc]

/-- The braiding on a rebracketed block is the braiding between the casts. -/
theorem braid_congr_right (X : B) {Y Y' : B} (h : Y = Y') :
    braid X Y' = eqToHom (by rw [h]) ≫ braid X Y ≫ eqToHom (by rw [h]) := by
  subst h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **The braid part of the hex·far square** (`lcgRemA` `Lcj1CStep54`/`PentLnAStep53`): κ(w) jumps `p₀` over the four-block `u₁ u₂ u₃ u₄` and
then over `u₅ u₆ u₇`; κ(w′) first crosses `u₄ ▷ (u₅ u₆)`, `u₁ ▷ (u₂ u₃)`, `u₁ ▷ (u₅ u₆)` and jumps `p₀` over `u₂ u₃`, `u₅ u₆`, `u₁ u₄ u₇`.
Both are the jump of `p₀` over the seven-block (hexagon merges, `isCast_hexRVar₁`), natural in the block (`braid_natural_id_fst` along the
three crossings), which therefore pass to the other side of the jump with `p₀` added to their rests. -/
@[reassoc]
theorem hexfar54_braid (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ assocInv u₃ u₄ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assocInv u₂ (u₃ ⊗ u₄) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) (u₅ ⊗ (u₆ ⊗ u₇)) ≫ (braid p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assoc (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₁ ⊗ₘ (assoc u₂ (u₃ ⊗ u₄) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ assoc u₃ u₄ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ (braid p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₅ (u₆ ⊗ u₇) p₀ ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₇ p₀))))))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ assocInv u₅ u₆ (u₇ ⊗ p₀)) ≫ assocInv u₄ (u₅ ⊗ u₆) (u₇ ⊗ p₀) ≫ (braid u₄ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₇ ⊗ p₀)) ≫ assoc (u₅ ⊗ u₆) u₄ (u₇ ⊗ p₀) ≫ assoc u₅ u₆ (u₄ ⊗ (u₇ ⊗ p₀)))))))) ≫ (𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ (u₇ ⊗ p₀))) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ (u₇ ⊗ p₀)) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ (u₇ ⊗ p₀))) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ (u₇ ⊗ p₀)) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))))) = (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ assocInv u₅ u₆ u₇) ≫ assocInv u₄ (u₅ ⊗ u₆) u₇ ≫ (braid u₄ (u₅ ⊗ u₆) ⊗ₘ 𝟙 u₇) ≫ assoc (u₅ ⊗ u₆) u₄ u₇ ≫ assoc u₅ u₆ (u₄ ⊗ u₇))))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) := by
  have hB : ((u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) = (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) := by simp only [tensorObj_assoc]
  have hB'' : ((u₂ ⊗ u₃) ⊗ ((u₅ ⊗ u₆) ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) = (u₂ ⊗ (u₃ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))))) := by simp only [tensorObj_assoc]
  have hL : (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ assocInv u₃ u₄ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assocInv u₂ (u₃ ⊗ u₄) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) (u₅ ⊗ (u₆ ⊗ u₇)) ≫ (braid p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assoc (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₁ ⊗ₘ (assoc u₂ (u₃ ⊗ u₄) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ assoc u₃ u₄ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ (braid p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₅ (u₆ ⊗ u₇) p₀ ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₇ p₀))))))))) = braid p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    rw [braid_congr_right p₀ hB, (isCast_hexRVar₁ p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) (u₅ ⊗ (u₆ ⊗ u₇))).choose]
    simp only [id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, id_id_tensorHom_eq]
  have hR : (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) = braid p₀ (u₂ ⊗ (u₃ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    rw [braid_congr_right p₀ hB'', (isCast_hexRVar₁ p₀ (u₂ ⊗ u₃) ((u₅ ⊗ u₆) ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))).choose,
      (isCast_hexRVar₁ p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇))).choose]
    simp only [id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, id_id_tensorHom_eq]
    rw [tensorHom_id_congr_eq (braid p₀ (u₂ ⊗ u₃)) (tensorObj_assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))]
    simp only [Category.assoc, eqToHom_trans_assoc]
  have hext : (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ assocInv u₅ u₆ (u₇ ⊗ p₀)) ≫ assocInv u₄ (u₅ ⊗ u₆) (u₇ ⊗ p₀) ≫ (braid u₄ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₇ ⊗ p₀)) ≫ assoc (u₅ ⊗ u₆) u₄ (u₇ ⊗ p₀) ≫ assoc u₅ u₆ (u₄ ⊗ (u₇ ⊗ p₀)))))))) ≫ (𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ (u₇ ⊗ p₀))) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ (u₇ ⊗ p₀)) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ (u₇ ⊗ p₀))) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ (u₇ ⊗ p₀)) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))))) =
      eqToHom (by simp only [tensorObj_assoc]) ≫ (((((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ assocInv u₅ u₆ u₇) ≫ assocInv u₄ (u₅ ⊗ u₆) u₇ ≫ (braid u₄ (u₅ ⊗ u₆) ⊗ₘ 𝟙 u₇) ≫ assoc (u₅ ⊗ u₆) u₄ u₇ ≫ assoc u₅ u₆ (u₄ ⊗ u₇)))))))) ≫ (𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))))))) ⊗ₘ 𝟙 p₀) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rw [tensorHom_id_congr_eq (braid u₁ (u₂ ⊗ u₃)) (show (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ⊗ p₀ = u₅ ⊗ (u₆ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))) by simp only [tensorObj_assoc]),
      tensorHom_id_congr_eq (braid u₁ (u₅ ⊗ u₆)) (tensorObj_assoc u₄ u₇ p₀)]
    simp only [id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hnat := braid_natural_id_fst (X := p₀) ((((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ assocInv u₅ u₆ u₇) ≫ assocInv u₄ (u₅ ⊗ u₆) u₇ ≫ (braid u₄ (u₅ ⊗ u₆) ⊗ₘ 𝟙 u₇) ≫ assoc (u₅ ⊗ u₆) u₄ u₇ ≫ assoc u₅ u₆ (u₄ ⊗ u₇)))))))) ≫ (𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))
  rw [tl_merge₂ p₀, tl_merge₂ p₀, hR, reassoc_of% hL, hext]
  simp only [Category.assoc]
  rw [reassoc_of% hnat]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **The end bridge of the hex·far square** (`lcgRemA` `Lcj1CStep54`/`PentLnAStep53`, the words after the common prefix): κ(w)'s two jumps
of `p₀`, its top-empty sinks under `u₆` and `u₄` and the sink of `u₂ u₃` under `u₁`, against κ(w′)'s three crossings, three jumps, and its
sinks with `u₁ u₄` as rest (`hexfar54_braid`, `hexfar54_sinks`). -/
@[reassoc]
theorem hexfar54_eq (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) (F₁ : u₇ ⊗ p₀ ⟶ unitObj B) (F₂ : u₅ ⊗ u₆ ⟶ unitObj B) (F₃ : u₂ ⊗ u₃ ⟶ unitObj B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ assocInv u₃ u₄ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assocInv u₂ (u₃ ⊗ u₄) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) (u₅ ⊗ (u₆ ⊗ u₇)) ≫ (braid p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assoc (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₁ ⊗ₘ (assoc u₂ (u₃ ⊗ u₄) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ assoc u₃ u₄ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ (braid p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₅ (u₆ ⊗ u₇) p₀ ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₇ p₀))))))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ F₁) ≫ runit u₆)))))))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ F₂) ≫ runit u₄)))))) ≫ (𝟙 u₁ ⊗ₘ (assocInv u₂ u₃ u₄ ≫ (F₃ ⊗ₘ 𝟙 u₄) ≫ lunit u₄)) =
      (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ assocInv u₅ u₆ u₇) ≫ assocInv u₄ (u₅ ⊗ u₆) u₇ ≫ (braid u₄ (u₅ ⊗ u₆) ⊗ₘ 𝟙 u₇) ≫ assoc (u₅ ⊗ u₆) u₄ u₇ ≫ assoc u₅ u₆ (u₄ ⊗ u₇))))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₄ ⊗ₘ F₁) ≫ runit u₄)))))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ (assocInv u₅ u₆ (u₁ ⊗ u₄) ≫ (F₂ ⊗ₘ 𝟙 (u₁ ⊗ u₄)) ≫ lunit (u₁ ⊗ u₄))))) ≫ assocInv u₂ u₃ (u₁ ⊗ u₄) ≫ (F₃ ⊗ₘ 𝟙 (u₁ ⊗ u₄)) ≫ lunit (u₁ ⊗ u₄) := by
  rw [← hexfar54_braid_assoc, hexfar54_sinks]

/-- `sink_slide_under` read backwards with a tail. -/
theorem sink_slide_under_tail (x : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z R : B) {U : B} (h : x ⊗ (Z ⊗ R) ⟶ U) :
    (𝟙 x ⊗ₘ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ R) ≫ assocInv Z (y₁ ⊗ y₂) R ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc (y₁ ⊗ y₂) Z R ≫ assoc y₁ y₂ (Z ⊗ R))) ≫ (𝟙 x ⊗ₘ (assocInv y₁ y₂ (Z ⊗ R) ≫ (F ⊗ₘ 𝟙 (Z ⊗ R)) ≫ lunit (Z ⊗ R))) ≫ h = (𝟙 x ⊗ₘ (𝟙 Z ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R))) ≫ h := by
  rw [sink_slide_under x F Z R, Category.assoc]

/-- **The core of the hex·far square's second step** (`lcgRemA` `Lcj1CStep55`/`PentLnAStep54`): `u₁` and then `p₀` jump over the two-blocks
`u₂ u₃`, `u₅ u₆` and `u₃` crosses `u₅ u₆` last (κ(w)); against `u₃` crossing first and `u₁`, `p₀` jumping over the four-block
`u₂ u₅ u₆ u₃` (κ(w′)). The jumps are natural in the block (`braid_natural_id_fst`), the two-block jumps merge by the hexagon. -/
@[reassoc]
theorem hexfar55_core (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ assocInv u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₃ (u₅ ⊗ u₆) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₃ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₅ ⊗ u₆) u₃ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₅ u₆ (u₃ ⊗ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))))) = (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₃ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₃ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₃ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₃ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ assocInv u₆ u₃ (u₄ ⊗ u₇)) ≫ assocInv u₅ (u₆ ⊗ u₃) (u₄ ⊗ u₇))) ≫ assocInv u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₄ ⊗ u₇))) ≫ assocInv u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) (u₄ ⊗ u₇) ≫ (braid u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) u₁ (u₄ ⊗ u₇) ≫ assoc u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (𝟙 u₂ ⊗ₘ (assoc u₅ (u₆ ⊗ u₃) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₃ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ assocInv u₆ u₃ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv u₅ (u₆ ⊗ u₃) (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ (assoc u₅ (u₆ ⊗ u₃) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₃ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))))) := by
  have hβ₁ : (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))) =
      eqToHom (by simp only [tensorObj_assoc]) ≫ (𝟙 p₀ ⊗ₘ (braid u₁ ((u₂ ⊗ u₃) ⊗ (u₅ ⊗ u₆)) ⊗ₘ 𝟙 (u₄ ⊗ u₇))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    rw [(isCast_hexRVar₁ u₁ (u₂ ⊗ u₃) (u₅ ⊗ u₆)).choose]
    simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, id_id_tensorHom_eq]
    rw [tensorHom_id_congr_eq (braid u₁ (u₂ ⊗ u₃)) (tensorObj_assoc u₅ u₆ (u₄ ⊗ u₇))]
    simp only [id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans_assoc]
  have hβ₂ : (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) =
      eqToHom (by simp only [tensorObj_assoc]) ≫ (braid p₀ ((u₂ ⊗ u₃) ⊗ (u₅ ⊗ u₆)) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    rw [(isCast_hexRVar₁ p₀ (u₂ ⊗ u₃) (u₅ ⊗ u₆)).choose]
    simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, id_id_tensorHom_eq]
    rw [tensorHom_id_congr_eq (braid p₀ (u₂ ⊗ u₃)) (tensorObj_assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))]
    simp only [Category.assoc, eqToHom_trans_assoc]
  have hγ : (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₃ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₃ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₃ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₃ ⊗ (u₄ ⊗ u₇)))))))) = eqToHom (by simp only [tensorObj_assoc]) ≫ (𝟙 p₀ ⊗ₘ (𝟙 u₁ ⊗ₘ ((assoc u₂ u₃ (u₅ ⊗ u₆) ≫ (𝟙 u₂ ⊗ₘ (braid u₃ (u₅ ⊗ u₆) ≫ assoc u₅ u₆ u₃))) ⊗ₘ 𝟙 (u₄ ⊗ u₇)))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hδ : (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ assocInv u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₃ (u₅ ⊗ u₆) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₃ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₅ ⊗ u₆) u₃ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₅ u₆ (u₃ ⊗ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))))) = eqToHom (by simp only [tensorObj_assoc]) ≫ (((assoc u₂ u₃ (u₅ ⊗ u₆) ≫ (𝟙 u₂ ⊗ₘ (braid u₃ (u₅ ⊗ u₆) ≫ assoc u₅ u₆ u₃))) ⊗ₘ 𝟙 p₀) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hC₁ : (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ assocInv u₆ u₃ (u₄ ⊗ u₇)) ≫ assocInv u₅ (u₆ ⊗ u₃) (u₄ ⊗ u₇))) ≫ assocInv u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₄ ⊗ u₇))) ≫ assocInv u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) (u₄ ⊗ u₇) ≫ (braid u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) u₁ (u₄ ⊗ u₇) ≫ assoc u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (𝟙 u₂ ⊗ₘ (assoc u₅ (u₆ ⊗ u₃) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₃ (u₁ ⊗ (u₄ ⊗ u₇))))))) = eqToHom (by simp only [tensorObj_assoc]) ≫ (𝟙 p₀ ⊗ₘ (braid u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₄ ⊗ u₇))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc]
  have hC₂ : (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ assocInv u₆ u₃ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv u₅ (u₆ ⊗ u₃) (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ (assoc u₅ (u₆ ⊗ u₃) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₃ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))))) = eqToHom (by simp only [tensorObj_assoc]) ≫ (braid p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc]
  rw [hγ, hC₁, hC₂, reassoc_of% hβ₁, reassoc_of% hβ₂, hδ]
  generalize hN : (assoc u₂ u₃ (u₅ ⊗ u₆) ≫ (𝟙 u₂ ⊗ₘ (braid u₃ (u₅ ⊗ u₆) ≫ assoc u₅ u₆ u₃))) = N at *
  have hn₁ := congrArg (fun z => 𝟙 p₀ ⊗ₘ (z ⊗ₘ 𝟙 (u₄ ⊗ u₇))) (braid_natural_id_fst (X := u₁) N)
  have hn₂ := congrArg (fun z => z ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) (braid_natural_id_fst (X := p₀) N)
  simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at hn₁ hn₂ ⊢
  rw [eqToHom_comp_iff] at hn₁ hn₂
  rw [reassoc_of% hn₁]
  simp only [eqToHom_trans_assoc]
  rw [reassoc_of% hn₂]
  simp only [eqToHom_trans, eqToHom_trans_assoc]

/-- **The end bridge of the hex·far square's second step** (after the common crossing `u₄ ▷ (u₅ u₆)`). -/
@[reassoc]
theorem hexfar55_eq (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) (F₁ : u₇ ⊗ p₀ ⟶ unitObj B) (F₂ : u₅ ⊗ u₆ ⟶ unitObj B) (F₃ : u₂ ⊗ u₃ ⟶ unitObj B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₄ ⊗ₘ F₁) ≫ runit u₄)))))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ (assocInv u₅ u₆ (u₁ ⊗ u₄) ≫ (F₂ ⊗ₘ 𝟙 (u₁ ⊗ u₄)) ≫ lunit (u₁ ⊗ u₄))))) ≫ assocInv u₂ u₃ (u₁ ⊗ u₄) ≫ (F₃ ⊗ₘ 𝟙 (u₁ ⊗ u₄)) ≫ lunit (u₁ ⊗ u₄) =
      (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₃ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₃ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₃ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₃ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ assocInv u₆ u₃ (u₄ ⊗ u₇)) ≫ assocInv u₅ (u₆ ⊗ u₃) (u₄ ⊗ u₇))) ≫ assocInv u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₄ ⊗ u₇))) ≫ assocInv u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) (u₄ ⊗ u₇) ≫ (braid u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) u₁ (u₄ ⊗ u₇) ≫ assoc u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (𝟙 u₂ ⊗ₘ (assoc u₅ (u₆ ⊗ u₃) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₃ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ assocInv u₆ u₃ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv u₅ (u₆ ⊗ u₃) (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ (assoc u₅ (u₆ ⊗ u₃) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₃ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ ((𝟙 u₃ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₄ ⊗ₘ F₁) ≫ runit u₄)))))))))) ≫ (𝟙 u₂ ⊗ₘ (assocInv u₅ u₆ (u₃ ⊗ (u₁ ⊗ u₄)) ≫ (F₂ ⊗ₘ 𝟙 (u₃ ⊗ (u₁ ⊗ u₄))) ≫ lunit (u₃ ⊗ (u₁ ⊗ u₄)))) ≫ assocInv u₂ u₃ (u₁ ⊗ u₄) ≫ (F₃ ⊗ₘ 𝟙 (u₁ ⊗ u₄)) ≫ lunit (u₁ ⊗ u₄) := by
  rw [← hexfar55_core_assoc p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇, ← ov_rest_past_under_assoc u₂ u₃ u₅ u₆, ← ov_rest_past_under_assoc u₂ u₃ u₅ u₆, sink_slide_under_tail]


/-! ## §10 (v6) The heads of the hex·far squares: a sink carry past a structural letter on its rest -/

/-- The carry of a sink past a cast is a cast (`isCast_sinkBottomPast_braid` at the empty word). -/
theorem isCast_sinkBottomPast_eqToHom {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R' : B} (p : R = R') :
    IsCastIso (sinkBottomPast F (eqToHom p)) := by
  subst p
  exact isCast_sinkBottomPast_braid F (Word.id (Obj.atom R))

/-- The carries of one sink past equal events. -/
theorem sinkBottomPast_congr_inv {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R' : B} {E E' : R ⟶ R'} (h : E = E') :
    CastConj (sinkBottomPast F E).inv (sinkBottomPast F E').inv := by
  subst h; exact CastConj.refl _

/-- **A structural letter before the event passes the sink carry**: the letter `J` on the rest (its own carry a cast) whiskered before the
carry past `E` is conjugate to the carry past `J ≫ E` (`sinkBottomPast_comp`, the tensorator and the associators casts). -/
theorem sinkBottomPast_pass_left {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R₀ R R' : B} (J : R₀ ⟶ R) (E : R ⟶ R')
    (hJ : IsCastIso (sinkBottomPast F J)) :
    CastConj ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ J)) ◁ (sinkBottomPast F E).inv) (sinkBottomPast F (J ≫ E)).inv := by
  have h : CastConj (whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ J)) (sinkBottomPast F E)).hom (sinkBottomPast F (J ≫ E)).hom := by
    rw [sinkBottomPast_comp]
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, squarePaste_hom, whiskerLeftIso_hom]
    refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tlComp₂₁_of y₁ _ (isCast_tensorLeftComp y₂ J E))) _)
      (CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.comp_right (CastConj.refl _) ?_))
    exact IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight hJ _) (IsCastIso.associator _ _ _))
  simpa only [whiskerLeftIso_inv] using CastConj.inv h

/-- **A structural letter after the event passes the sink carry** (the mirror of `sinkBottomPast_pass_left`). -/
theorem sinkBottomPast_pass_right {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R' R'' : B} (E : R ⟶ R') (J : R' ⟶ R'')
    (hJ : IsCastIso (sinkBottomPast F J)) :
    CastConj ((sinkBottomPast F E).inv ▷ J) (sinkBottomPast F (E ≫ J)).inv := by
  have h : CastConj (whiskerRightIso (sinkBottomPast F E) J).hom (sinkBottomPast F (E ≫ J)).hom := by
    rw [sinkBottomPast_comp]
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, squarePaste_hom]
    refine CastConj.comp_left (IsCast.whiskerRight (IsCastIso.inv (isCast_tlComp₂₁_of y₁ _ (isCast_tensorLeftComp y₂ E J))) _)
      (CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.comp_left (IsCast.whiskerLeft _ hJ)
        (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _)))))
  simpa only [whiskerRightIso_inv] using CastConj.inv h

/-- The engine's splice of two swaps whose whiskered forms are conjugate (the rests may differ). -/
theorem _root_.Cattrace.CastConj.splice_of_whiskered {X Y Y' Z Z' Y₁ Y₁' T : B} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {g₁ : X ⟶ Y'} {g₂ : Y' ⟶ Z}
    {W : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {f₁' : X ⟶ Y₁} {f₂' : Y₁ ⟶ Z'} {g₁' : X ⟶ Y₁'} {g₂' : Y₁' ⟶ Z'} {θ : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'}
    {S : Z ⟶ T} {S' : Z' ⟶ T} (h : CastConj (W ▷ S) (θ ▷ S')) :
    CastConj ((α_ f₁ f₂ S).inv ≫ W ▷ S ≫ (α_ g₁ g₂ S).hom) ((α_ f₁' f₂' S').inv ≫ θ ▷ S' ≫ (α_ g₁' g₂' S').hom) :=
  CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.cast_right
    (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right h (IsCastIso.associator _ _ _))) (IsCastIso.associator _ _ _))

/-- The engine's splice with one more letter `bb` before one swap, from the whiskered cores. -/
theorem _root_.Cattrace.CastConj.whiskerLeft_splice {a b Y Y' Z Z' Y₁ Y₁' T : B} (bb : a ⟶ b) {c₁ : b ⟶ Y} {d₁ : Y ⟶ Z} {c₁' : b ⟶ Y'}
    {d₁' : Y' ⟶ Z} {τ : c₁ ≫ d₁ ⟶ c₁' ≫ d₁'} {a₁ : a ⟶ Y₁} {b₁ : Y₁ ⟶ Z'} {a₁' : a ⟶ Y₁'} {b₁' : Y₁' ⟶ Z'} {σ : a₁ ≫ b₁ ⟶ a₁' ≫ b₁'}
    {S : Z ⟶ T} {S' : Z' ⟶ T} (h : CastConj (bb ◁ (τ ▷ S)) (σ ▷ S')) :
    CastConj (bb ◁ ((α_ c₁ d₁ S).inv ≫ τ ▷ S ≫ (α_ c₁' d₁' S).hom)) ((α_ a₁ b₁ S').inv ≫ σ ▷ S' ≫ (α_ a₁' b₁' S').hom) := by
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  refine CastConj.cast_left (IsCast.whiskerLeft bb (IsCastIso.associator _ _ _).inv)
    (CastConj.cast_right ?_ (IsCast.whiskerLeft bb (IsCastIso.associator _ _ _)))
  exact CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right h (IsCastIso.associator _ _ _))

/-- From a core `CastConj σ (bb ◁ τ)` (the extra letter `bb` on the Σ side) to the engine's splices with a common rest `S`. -/
theorem _root_.Cattrace.CastConj.splice_of_core_left {a b Y Y' Z Y₁ Y₁' T : B} (bb : a ⟶ b) {c₁ : b ⟶ Y} {d₁ : Y ⟶ Z} {c₁' : b ⟶ Y'}
    {d₁' : Y' ⟶ Z} {τ : c₁ ≫ d₁ ⟶ c₁' ≫ d₁'} {a₁ : a ⟶ Y₁} {b₁ : Y₁ ⟶ Z} {a₁' : a ⟶ Y₁'} {b₁' : Y₁' ⟶ Z} {σ : a₁ ≫ b₁ ⟶ a₁' ≫ b₁'}
    (h : CastConj σ (bb ◁ τ)) (S : Z ⟶ T) :
    CastConj ((α_ a₁ b₁ S).inv ≫ σ ▷ S ≫ (α_ a₁' b₁' S).hom) (bb ◁ ((α_ c₁ d₁ S).inv ≫ τ ▷ S ≫ (α_ c₁' d₁' S).hom)) :=
  (CastConj.whiskerLeft_splice bb ((h.whiskerRight S).symm.trans (CastConj.whiskerLeft_whiskerRight bb τ S))).symm

/-- From a core `CastConj (bb ◁ τ) σ` (the extra letter `bb` on the κ(w) side) to the engine's splices with a common rest `S`. -/
theorem _root_.Cattrace.CastConj.splice_of_core_right {a b Y Y' Z Y₁ Y₁' T : B} (bb : a ⟶ b) {c₁ : b ⟶ Y} {d₁ : Y ⟶ Z} {c₁' : b ⟶ Y'}
    {d₁' : Y' ⟶ Z} {τ : c₁ ≫ d₁ ⟶ c₁' ≫ d₁'} {a₁ : a ⟶ Y₁} {b₁ : Y₁ ⟶ Z} {a₁' : a ⟶ Y₁'} {b₁' : Y₁' ⟶ Z} {σ : a₁ ≫ b₁ ⟶ a₁' ≫ b₁'}
    (h : CastConj (bb ◁ τ) σ) (S : Z ⟶ T) :
    CastConj (bb ◁ ((α_ c₁ d₁ S).inv ≫ τ ▷ S ≫ (α_ c₁' d₁' S).hom)) ((α_ a₁ b₁ S).inv ≫ σ ▷ S ≫ (α_ a₁' b₁' S).hom) :=
  CastConj.whiskerLeft_splice bb ((h.whiskerRight S).trans (CastConj.whiskerLeft_whiskerRight bb τ S))

/-! ### Structural letters on a sink's rest pass the sink (1-cells) and their carries are casts -/

/-- The jump `X ▷ (Y Z)` as a word of `Word`. -/
def ov3nWord (X Y Z W : B) : Word (B := B) (.tensor (.atom X) (.tensor (.atom Y) (.tensor (.atom Z) (.atom W))))
    (.tensor (.atom Y) (.tensor (.atom Z) (.tensor (.atom W) (.atom X)))) :=
  .comp (.braid (.atom X) (.tensor (.atom Y) (.tensor (.atom Z) (.atom W))))
    (.comp (.assoc (.atom Y) (.tensor (.atom Z) (.atom W)) (.atom X)) (.whiskerL (.atom Y) (.assoc (.atom Z) (.atom W) (.atom X))))

/-- The restless crossing `X ▷ (Y Z)` as a word. -/
def cr2Word (X Y Z : B) : Word (B := B) (.tensor (.atom X) (.tensor (.atom Y) (.atom Z))) (.tensor (.atom Y) (.tensor (.atom Z) (.atom X))) :=
  .comp (.braid (.atom X) (.tensor (.atom Y) (.atom Z))) (.assoc (.atom Y) (.atom Z) (.atom X))

theorem isCast_sinkBottomPast_ov {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X Y Z R : B) :
    IsCastIso (sinkBottomPast F ((𝟙 X ⊗ₘ assocInv Y Z R) ≫ assocInv X (Y ⊗ Z) R ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R) ≫ assoc (Y ⊗ Z) X R ≫ assoc Y Z (X ⊗ R))) :=
  isCast_sinkBottomPast_braid F ((ovWordRest X Y Z).fill R)

theorem isCast_sinkBottomPast_ov_under (x : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X Y Z R : B) :
    IsCastIso (sinkBottomPast F (𝟙 x ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y Z R) ≫ assocInv X (Y ⊗ Z) R ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R) ≫ assoc (Y ⊗ Z) X R ≫ assoc Y Z (X ⊗ R)))) :=
  isCast_sinkBottomPast_braid F (.whiskerL (.atom x) ((ovWordRest X Y Z).fill R))

theorem isCast_sinkBottomPast_ov3n {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X Y Z W : B) :
    IsCastIso (sinkBottomPast F (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) :=
  isCast_sinkBottomPast_braid F (ov3nWord X Y Z W)

theorem isCast_sinkBottomPast_ov3n_under₂ (x y : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X Y Z W : B) :
    IsCastIso (sinkBottomPast F (𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))))) :=
  isCast_sinkBottomPast_braid F (.whiskerL (.atom x) (.whiskerL (.atom y) (ov3nWord X Y Z W)))

theorem isCast_sinkBottomPast_cr2 {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X Y Z : B) :
    IsCastIso (sinkBottomPast F (braid X (Y ⊗ Z) ≫ assoc Y Z X)) :=
  isCast_sinkBottomPast_braid F (cr2Word X Y Z)

theorem isCast_sinkBottomPast_braid' {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X Y : B) :
    IsCastIso (sinkBottomPast F (braid X Y)) :=
  isCast_sinkBottomPast_braid F (.braid (.atom X) (.atom Y))

/-- The sink of the top pair passes the jump `X ▷ (Y Z)` on its rest (the carry is a cast). -/
@[reassoc]
theorem sink_past_ov {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X Y Z R : B) :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y Z R) ≫ assocInv X (Y ⊗ Z) R ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R) ≫ assoc (Y ⊗ Z) X R ≫ assoc Y Z (X ⊗ R)))) ≫ assocInv y₁ y₂ (Y ⊗ (Z ⊗ (X ⊗ R))) ≫ (F ⊗ₘ 𝟙 (Y ⊗ (Z ⊗ (X ⊗ R)))) ≫ lunit (Y ⊗ (Z ⊗ (X ⊗ R))) =
      assocInv y₁ y₂ (X ⊗ (Y ⊗ (Z ⊗ R))) ≫ (F ⊗ₘ 𝟙 (X ⊗ (Y ⊗ (Z ⊗ R)))) ≫ lunit (X ⊗ (Y ⊗ (Z ⊗ R))) ≫ (𝟙 X ⊗ₘ assocInv Y Z R) ≫ assocInv X (Y ⊗ Z) R ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R) ≫ assoc (Y ⊗ Z) X R ≫ assoc Y Z (X ⊗ R) := by
  simpa only [Category.assoc] using (isCast_sinkBottomPast_ov F X Y Z R).choose

@[reassoc]
theorem sink_past_ov_under (x : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X Y Z R : B) :
    (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y Z R) ≫ assocInv X (Y ⊗ Z) R ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R) ≫ assoc (Y ⊗ Z) X R ≫ assoc Y Z (X ⊗ R))))) ≫ (𝟙 x ⊗ₘ (assocInv y₁ y₂ (Y ⊗ (Z ⊗ (X ⊗ R))) ≫ (F ⊗ₘ 𝟙 (Y ⊗ (Z ⊗ (X ⊗ R)))) ≫ lunit (Y ⊗ (Z ⊗ (X ⊗ R))))) =
      (𝟙 x ⊗ₘ (assocInv y₁ y₂ (X ⊗ (Y ⊗ (Z ⊗ R))) ≫ (F ⊗ₘ 𝟙 (X ⊗ (Y ⊗ (Z ⊗ R)))) ≫ lunit (X ⊗ (Y ⊗ (Z ⊗ R))))) ≫ (𝟙 x ⊗ₘ ((𝟙 X ⊗ₘ assocInv Y Z R) ≫ assocInv X (Y ⊗ Z) R ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 R) ≫ assoc (Y ⊗ Z) X R ≫ assoc Y Z (X ⊗ R))) := by
  have h := congrArg (fun k => 𝟙 x ⊗ₘ k) (sink_past_ov F X Y Z R)
  simp only [id_tensorHom_comp, Category.assoc] at h
  simpa only [id_tensorHom_comp, Category.assoc] using h

/-- The sink of the top pair passes the jump `X ▷ (Y Z W)` on its rest. -/
@[reassoc]
theorem sink_past_ov3n {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X Y Z W : B) :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)))) ≫ assocInv y₁ y₂ (Y ⊗ (Z ⊗ (W ⊗ X))) ≫ (F ⊗ₘ 𝟙 (Y ⊗ (Z ⊗ (W ⊗ X)))) ≫ lunit (Y ⊗ (Z ⊗ (W ⊗ X))) =
      assocInv y₁ y₂ (X ⊗ (Y ⊗ (Z ⊗ W))) ≫ (F ⊗ₘ 𝟙 (X ⊗ (Y ⊗ (Z ⊗ W)))) ≫ lunit (X ⊗ (Y ⊗ (Z ⊗ W))) ≫ braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X) := by
  simpa only [Category.assoc] using (isCast_sinkBottomPast_ov3n F X Y Z W).choose

@[reassoc]
theorem sink_past_cr2 {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X Y Z : B) :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (braid X (Y ⊗ Z) ≫ assoc Y Z X))) ≫ assocInv y₁ y₂ (Y ⊗ (Z ⊗ X)) ≫ (F ⊗ₘ 𝟙 (Y ⊗ (Z ⊗ X))) ≫ lunit (Y ⊗ (Z ⊗ X)) = assocInv y₁ y₂ (X ⊗ (Y ⊗ Z)) ≫ (F ⊗ₘ 𝟙 (X ⊗ (Y ⊗ Z))) ≫ lunit (X ⊗ (Y ⊗ Z)) ≫ braid X (Y ⊗ Z) ≫ assoc Y Z X := by
  simpa only [Category.assoc] using (isCast_sinkBottomPast_cr2 F X Y Z).choose

/-! ### The hexagon glue and the prefix identities of the hex·far heads -/

/-- Two single jumps over a pair, `(𝟙 p₁ ⊗ (p₂ ▷ (y₁ y₂))) ≫ (p₁ ▷ (y₁ y₂))`, are the pair's two jump crossings `Jc(y₁) ≫ (𝟙 y₁ ⊗ Jc(y₂))`
(both the block crossing: `ov_two_eq_block`, `jumpCross_two_eq_block`). -/
theorem two_ov_eq_jpair (p₁ p₂ y₁ y₂ T : B) :
    (𝟙 p₁ ⊗ₘ ((𝟙 p₂ ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv p₂ (y₁ ⊗ y₂) T ≫ (braid p₂ (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ assoc (y₁ ⊗ y₂) p₂ T ≫ assoc y₁ y₂ (p₂ ⊗ T))) ≫ (𝟙 p₁ ⊗ₘ assocInv y₁ y₂ (p₂ ⊗ T)) ≫ assocInv p₁ (y₁ ⊗ y₂) (p₂ ⊗ T) ≫ (braid p₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (p₂ ⊗ T)) ≫ assoc (y₁ ⊗ y₂) p₁ (p₂ ⊗ T) ≫ assoc y₁ y₂ (p₁ ⊗ (p₂ ⊗ T)) = (assocInv p₁ p₂ (y₁ ⊗ (y₂ ⊗ T)) ≫ assocInv (p₁ ⊗ p₂) y₁ (y₂ ⊗ T) ≫ (braid (p₁ ⊗ p₂) y₁ ⊗ₘ 𝟙 (y₂ ⊗ T)) ≫ assoc y₁ (p₁ ⊗ p₂) (y₂ ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc p₁ p₂ (y₂ ⊗ T))) ≫ (𝟙 y₁ ⊗ₘ (assocInv p₁ p₂ (y₂ ⊗ T) ≫ assocInv (p₁ ⊗ p₂) y₂ T ≫ (braid (p₁ ⊗ p₂) y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ (p₁ ⊗ p₂) T ≫ (𝟙 y₂ ⊗ₘ assoc p₁ p₂ T))) := by
  rw [ov_two_eq_block, jumpCross_two_eq_block]
  simp only [assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans]

/-- **The crossing strand carries a bottom sink**: `X ▷ (y₃ y₄ R)` then the sink `G` of `y₃ y₄` with the rest `R ⊗ X` is the sink under `X`
then the braid of `X` past `R` (the braid's naturality at the sink letter). -/
@[reassoc]
theorem ov3n_sink_carry (X y₃ y₄ R : B) (G : y₃ ⊗ y₄ ⟶ unitObj B) :
    braid X (y₃ ⊗ (y₄ ⊗ R)) ≫ assoc y₃ (y₄ ⊗ R) X ≫ (𝟙 y₃ ⊗ₘ assoc y₄ R X) ≫ assocInv y₃ y₄ (R ⊗ X) ≫ (G ⊗ₘ 𝟙 (R ⊗ X)) ≫ lunit (R ⊗ X) = (𝟙 X ⊗ₘ (assocInv y₃ y₄ R ≫ (G ⊗ₘ 𝟙 R) ≫ lunit R)) ≫ braid X R := by
  rw [braid_natural_id_fst]
  simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- A strand over a four-block then over the three-block under it is its braid over the seven-block (`hexRVar₁`). -/
@[reassoc]
theorem ov4_ov3n_eq_braid (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ assocInv u₃ u₄ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assocInv u₂ (u₃ ⊗ u₄) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) (u₅ ⊗ (u₆ ⊗ u₇)) ≫ (braid p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assoc (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₁ ⊗ₘ (assoc u₂ (u₃ ⊗ u₄) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ assoc u₃ u₄ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ (braid p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₅ (u₆ ⊗ u₇) p₀ ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₇ p₀))))))))) =
      eqToHom (by simp only []) ≫ braid p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
  rw [braid_congr_right p₀ (show (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) ⊗ (u₅ ⊗ (u₆ ⊗ u₇)) = u₁ ⊗ (u₂ ⊗ (u₃ ⊗ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))))) by simp only [tensorObj_assoc]),
    (isCast_hexRVar₁ p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) (u₅ ⊗ (u₆ ⊗ u₇))).choose]
  simp only [id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, id_id_tensorHom_eq]

/-- A strand over a pair then over the three-block under it is its braid over the five-block (`hexRVar₁`). -/
theorem ov_ov3n_eq_braid (X y₁ y₂ Z W V : B) :
    (𝟙 X ⊗ₘ assocInv y₁ y₂ (Z ⊗ (W ⊗ V))) ≫ assocInv X (y₁ ⊗ y₂) (Z ⊗ (W ⊗ V)) ≫ (braid X (y₁ ⊗ y₂) ⊗ₘ 𝟙 (Z ⊗ (W ⊗ V))) ≫ assoc (y₁ ⊗ y₂) X (Z ⊗ (W ⊗ V)) ≫ assoc y₁ y₂ (X ⊗ (Z ⊗ (W ⊗ V))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (braid X (Z ⊗ (W ⊗ V)) ≫ assoc Z (W ⊗ V) X ≫ (𝟙 Z ⊗ₘ assoc W V X))))) =
      eqToHom (by simp only []) ≫ braid X (y₁ ⊗ (y₂ ⊗ (Z ⊗ (W ⊗ V)))) ≫ eqToHom (by simp only [tensorObj_assoc]) := by
  rw [braid_congr_right X (show (y₁ ⊗ y₂) ⊗ (Z ⊗ (W ⊗ V)) = y₁ ⊗ (y₂ ⊗ (Z ⊗ (W ⊗ V))) by simp only [tensorObj_assoc]),
    (isCast_hexRVar₁ X (y₁ ⊗ y₂) (Z ⊗ (W ⊗ V))).choose]
  simp only [id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, id_id_tensorHom_eq]

/-- **Prefix of the first hex·far head** (`Lcj1CStep54`/`PentLnAStep53`, head 1): κ(w)'s two jumps of `p₀` then the sink of `u₂ u₃` under `u₁`
are the side's sink under `p₀ u₁` followed by the jump of `p₀` over `u₁ u₄` and over `u₅ u₆ u₇` (the braid's naturality at the sink). -/
theorem hexfar54_prefix1 (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) (F₆ : u₂ ⊗ u₃ ⟶ unitObj B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ assocInv u₃ u₄ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assocInv u₂ (u₃ ⊗ u₄) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) (u₅ ⊗ (u₆ ⊗ u₇)) ≫ (braid p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assoc (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₁ ⊗ₘ (assoc u₂ (u₃ ⊗ u₄) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ assoc u₃ u₄ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ (braid p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₅ (u₆ ⊗ u₇) p₀ ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₇ p₀))))))))) ≫ (𝟙 u₁ ⊗ₘ (assocInv u₂ u₃ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀)))) ≫ (F₆ ⊗ₘ 𝟙 (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀))))) ≫ lunit (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀)))))) = (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ (assocInv u₂ u₃ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (F₆ ⊗ₘ 𝟙 (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ lunit (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))))))) ≫ (𝟙 p₀ ⊗ₘ assocInv u₁ u₄ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assocInv p₀ (u₁ ⊗ u₄) (u₅ ⊗ (u₆ ⊗ u₇)) ≫ (braid p₀ (u₁ ⊗ u₄) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assoc (u₁ ⊗ u₄) p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₁ u₄ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₄ ⊗ₘ (braid p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₅ (u₆ ⊗ u₇) p₀ ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₇ p₀))))) := by
  rw [ov4_ov3n_eq_braid_assoc, ov_ov3n_eq_braid]
  have hnat := braid_natural_id_fst (X := p₀) (𝟙 u₁ ⊗ₘ (F₆ ⊗ₘ 𝟙 (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))
  rw [braid_congr_right p₀ (show u₁ ⊗ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) = u₁ ⊗ (unitObj B ⊗ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))) by simp only [unit_tensorObj]),
    braid_congr_right p₀ (show u₁ ⊗ (u₂ ⊗ (u₃ ⊗ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))))) = u₁ ⊗ ((u₂ ⊗ u₃) ⊗ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))) by simp only [tensorObj_assoc])] at hnat
  simp only [tensorHom_assoc, id_tensorHom_id, id_tensorHom_comp, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hnat ⊢
  rw [tensorHom_id_congr_eq F₆ (show (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ⊗ p₀ = (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀)))) by simp only [tensorObj_assoc])] at hnat
  simp only [id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at hnat
  simp only [← Category.assoc] at hnat
  rw [comp_eqToHom_iff] at hnat
  simp only [Category.assoc, eqToHom_trans] at hnat
  rw [reassoc_of% hnat]
  simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **Prefix of the second hex·far head** (EQUAL head): κ(w)'s jumps, the sink of `u₂ u₃` under `u₁` and the sink of `u₅ u₆` under `u₁ u₄`
against κ(w′)'s six jumps and the two sinks at the bottom (`hexfar54_braid`, the sinks slid back through the three crossings). -/
theorem hexfar54_prefix2 (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) (F₆ : u₂ ⊗ u₃ ⟶ unitObj B) (F_d : u₅ ⊗ u₆ ⟶ unitObj B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ assocInv u₃ u₄ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assocInv u₂ (u₃ ⊗ u₄) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) (u₅ ⊗ (u₆ ⊗ u₇)) ≫ (braid p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assoc (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₁ ⊗ₘ (assoc u₂ (u₃ ⊗ u₄) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ assoc u₃ u₄ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ (braid p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₅ (u₆ ⊗ u₇) p₀ ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₇ p₀))))))))) ≫ (𝟙 u₁ ⊗ₘ (assocInv u₂ u₃ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀)))) ≫ (F₆ ⊗ₘ 𝟙 (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀))))) ≫ lunit (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀)))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₄ ⊗ₘ (assocInv u₅ u₆ (u₇ ⊗ p₀) ≫ (F_d ⊗ₘ 𝟙 (u₇ ⊗ p₀)) ≫ lunit (u₇ ⊗ p₀))))) = (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ assocInv u₅ u₆ u₇) ≫ assocInv u₄ (u₅ ⊗ u₆) u₇ ≫ (braid u₄ (u₅ ⊗ u₆) ⊗ₘ 𝟙 u₇) ≫ assoc (u₅ ⊗ u₆) u₄ u₇ ≫ assoc u₅ u₆ (u₄ ⊗ u₇))))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) ≫ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ (F₆ ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))))) ≫ lunit (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))) ≫ (F_d ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ lunit (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))) := by
  rw [← hexfar54_braid_assoc, sink_past_ov_assoc F₆ u₁ u₅ u₆, ← sink_slide_flat_assoc F₆ u₁, sink_past_ov_under_assoc u₁ F₆ u₄ u₅ u₆,
    ← sink_slide_flat F_d u₁, ← sink_slide_under u₁ F_d u₄]

/-- **Prefix of the third hex·far head**: κ(w′)'s six jumps and the bottom sink of `u₂ u₃` are κ(w)'s two jumps, the sink under `u₁`, and the
pair `u₁ u₄`'s two jump crossings under `u₅ u₆` (`two_ov_eq_jpair`). -/
theorem hexfar54_prefix3 (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) (F₆ : u₂ ⊗ u₃ ⟶ unitObj B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ assocInv u₅ u₆ u₇) ≫ assocInv u₄ (u₅ ⊗ u₆) u₇ ≫ (braid u₄ (u₅ ⊗ u₆) ⊗ₘ 𝟙 u₇) ≫ assoc (u₅ ⊗ u₆) u₄ u₇ ≫ assoc u₅ u₆ (u₄ ⊗ u₇))))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) ≫ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ (F₆ ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))))) ≫ lunit (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) = (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ assocInv u₃ u₄ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assocInv u₂ (u₃ ⊗ u₄) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) (u₅ ⊗ (u₆ ⊗ u₇)) ≫ (braid p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assoc (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₁ ⊗ₘ (assoc u₂ (u₃ ⊗ u₄) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ assoc u₃ u₄ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ (braid p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₅ (u₆ ⊗ u₇) p₀ ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₇ p₀))))))))) ≫ (𝟙 u₁ ⊗ₘ (assocInv u₂ u₃ (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀)))) ≫ (F₆ ⊗ₘ 𝟙 (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀))))) ≫ lunit (u₄ ⊗ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀)))))) ≫ (assocInv u₁ u₄ (u₅ ⊗ (u₆ ⊗ (u₇ ⊗ p₀))) ≫ assocInv (u₁ ⊗ u₄) u₅ (u₆ ⊗ (u₇ ⊗ p₀)) ≫ (braid (u₁ ⊗ u₄) u₅ ⊗ₘ 𝟙 (u₆ ⊗ (u₇ ⊗ p₀))) ≫ assoc u₅ (u₁ ⊗ u₄) (u₆ ⊗ (u₇ ⊗ p₀)) ≫ (𝟙 u₅ ⊗ₘ assoc u₁ u₄ (u₆ ⊗ (u₇ ⊗ p₀)))) ≫ (𝟙 u₅ ⊗ₘ (assocInv u₁ u₄ (u₆ ⊗ (u₇ ⊗ p₀)) ≫ assocInv (u₁ ⊗ u₄) u₆ (u₇ ⊗ p₀) ≫ (braid (u₁ ⊗ u₄) u₆ ⊗ₘ 𝟙 (u₇ ⊗ p₀)) ≫ assoc u₆ (u₁ ⊗ u₄) (u₇ ⊗ p₀) ≫ (𝟙 u₆ ⊗ₘ assoc u₁ u₄ (u₇ ⊗ p₀)))) := by
  rw [← hexfar54_braid_assoc, sink_past_ov F₆ u₁ u₅ u₆, ← sink_slide_flat_assoc F₆ u₁, sink_past_ov_under_assoc u₁ F₆ u₄ u₅ u₆, two_ov_eq_jpair]

/-- **Prefix of the fifth hex·far head**: κ(w′)'s six jumps and the top sink of `u₇ p₀` under `u₄` are κ(w)'s two jumps, the top sink under `u₆`,
and the three crossings without their rests (`ov_rest_past`, `ov_top_sink_carry_under₃`). -/
theorem hexfar54_prefix5 (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) (F_x : u₇ ⊗ p₀ ⟶ unitObj B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ assocInv u₅ u₆ u₇) ≫ assocInv u₄ (u₅ ⊗ u₆) u₇ ≫ (braid u₄ (u₅ ⊗ u₆) ⊗ₘ 𝟙 u₇) ≫ assoc (u₅ ⊗ u₆) u₄ u₇ ≫ assoc u₅ u₆ (u₄ ⊗ u₇))))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₄ ⊗ₘ F_x) ≫ runit u₄)))))))))) = (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ assocInv u₃ u₄ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assocInv u₂ (u₃ ⊗ u₄) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (u₅ ⊗ (u₆ ⊗ u₇)))) ≫ assocInv p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) (u₅ ⊗ (u₆ ⊗ u₇)) ≫ (braid p₀ (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ u₇))) ≫ assoc (u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))) p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₁ (u₂ ⊗ (u₃ ⊗ u₄)) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₁ ⊗ₘ (assoc u₂ (u₃ ⊗ u₄) (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ assoc u₃ u₄ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ u₇)))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ (braid p₀ (u₅ ⊗ (u₆ ⊗ u₇)) ≫ assoc u₅ (u₆ ⊗ u₇) p₀ ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₇ p₀))))))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₄ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ F_x) ≫ runit u₆)))))))))) ≫ (𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ (braid u₄ (u₅ ⊗ u₆) ≫ assoc u₅ u₆ u₄)))))) ≫ (𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ u₄))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ u₄)) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ u₄))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ u₄)) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ u₄))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ u₄) ≫ assocInv u₁ (u₅ ⊗ u₆) u₄ ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 u₄) ≫ assoc (u₅ ⊗ u₆) u₁ u₄ ≫ assoc u₅ u₆ (u₁ ⊗ u₄))))) := by
  rw [← hexfar54_braid_assoc, ← ov_rest_past_under₂ u₂ u₃ u₁ u₅ u₆, ← ov_rest_past_assoc u₁ u₂ u₃, ov_top_sink_carry_under₃_assoc u₁ u₂ u₃ u₄ u₅ u₆ F_x]

/-- **Prefix of the EQUAL heads of the second hex·far step** (`Lcj1CStep55`/`PentLnAStep54`, heads 2 and 3): κ(w)'s five jumps and the sink of
`u₅ u₆` under `u₂ u₃` against κ(w′)'s four jumps and the sink under `u₂` (`hexfar55_core`, `ov_rest_past_under`, `sink_slide_under`). -/
@[reassoc]
theorem hexfar55_prefix (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) (F_d : u₅ ⊗ u₆ ⟶ unitObj B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ (assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))) ≫ (F_d ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ lunit (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))))) = (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₃ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₃ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₃ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₃ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ assocInv u₆ u₃ (u₄ ⊗ u₇)) ≫ assocInv u₅ (u₆ ⊗ u₃) (u₄ ⊗ u₇))) ≫ assocInv u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₄ ⊗ u₇))) ≫ assocInv u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) (u₄ ⊗ u₇) ≫ (braid u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) u₁ (u₄ ⊗ u₇) ≫ assoc u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (𝟙 u₂ ⊗ₘ (assoc u₅ (u₆ ⊗ u₃) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₃ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ assocInv u₆ u₃ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv u₅ (u₆ ⊗ u₃) (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ (assoc u₅ (u₆ ⊗ u₃) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₃ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ ((𝟙 u₃ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) ≫ (𝟙 u₂ ⊗ₘ (assocInv u₅ u₆ (u₃ ⊗ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ (F_d ⊗ₘ 𝟙 (u₃ ⊗ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))))) ≫ lunit (u₃ ⊗ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))))) := by
  rw [← hexfar55_core_assoc, ← ov_rest_past_under_assoc u₂ u₃ u₅ u₆, ← sink_slide_under u₂ F_d u₃]

/-- **Prefix of the fourth head of the second hex·far step**: κ(w′)'s four jumps are κ(w)'s five followed by the crossing of `u₃` over `u₅ u₆` under
`u₂` (`hexfar55_core`, `ov_rest_past_under`). -/
theorem hexfar55_prefix4 (p₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : B) :
    (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₃ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₃ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₃ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₃ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ assocInv u₆ u₃ (u₄ ⊗ u₇)) ≫ assocInv u₅ (u₆ ⊗ u₃) (u₄ ⊗ u₇))) ≫ assocInv u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₄ ⊗ u₇))) ≫ assocInv u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) (u₄ ⊗ u₇) ≫ (braid u₁ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) u₁ (u₄ ⊗ u₇) ≫ assoc u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (𝟙 u₂ ⊗ₘ (assoc u₅ (u₆ ⊗ u₃) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₃ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ assocInv u₆ u₃ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv u₅ (u₆ ⊗ u₃) (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₂ ⊗ (u₅ ⊗ (u₆ ⊗ u₃))) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₂ (u₅ ⊗ (u₆ ⊗ u₃)) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (𝟙 u₂ ⊗ₘ (assoc u₅ (u₆ ⊗ u₃) (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ (𝟙 u₅ ⊗ₘ assoc u₆ u₃ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ ((𝟙 u₃ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) = (𝟙 p₀ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assocInv u₁ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ (braid u₁ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))) ≫ assoc (u₂ ⊗ u₃) u₁ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇))) ≫ assoc u₂ u₃ (u₁ ⊗ (u₅ ⊗ (u₆ ⊗ (u₄ ⊗ u₇)))))) ≫ (𝟙 p₀ ⊗ₘ ((𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₁ ⊗ₘ assocInv u₅ u₆ (u₄ ⊗ u₇)) ≫ assocInv u₁ (u₅ ⊗ u₆) (u₄ ⊗ u₇) ≫ (braid u₁ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₄ ⊗ u₇)) ≫ assoc (u₅ ⊗ u₆) u₁ (u₄ ⊗ u₇) ≫ assoc u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇)))))))) ≫ (𝟙 p₀ ⊗ₘ assocInv u₂ u₃ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assocInv p₀ (u₂ ⊗ u₃) (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ (braid p₀ (u₂ ⊗ u₃) ⊗ₘ 𝟙 (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ assoc (u₂ ⊗ u₃) p₀ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇)))) ≫ assoc u₂ u₃ (p₀ ⊗ (u₅ ⊗ (u₆ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 p₀ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assocInv p₀ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ u₇)) ≫ (braid p₀ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ u₇))) ≫ assoc (u₅ ⊗ u₆) p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₅ u₆ (p₀ ⊗ (u₁ ⊗ (u₄ ⊗ u₇))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ ((𝟙 u₅ ⊗ₘ ((𝟙 u₆ ⊗ₘ (braid p₀ (u₁ ⊗ (u₄ ⊗ u₇)) ≫ assoc u₁ (u₄ ⊗ u₇) p₀ ≫ (𝟙 u₁ ⊗ₘ assoc u₄ u₇ p₀))))))))) ≫ (𝟙 u₂ ⊗ₘ ((𝟙 u₃ ⊗ₘ assocInv u₅ u₆ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ assocInv u₃ (u₅ ⊗ u₆) (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))) ≫ (braid u₃ (u₅ ⊗ u₆) ⊗ₘ 𝟙 (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))) ≫ assoc (u₅ ⊗ u₆) u₃ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀))) ≫ assoc u₅ u₆ (u₃ ⊗ (u₁ ⊗ (u₄ ⊗ (u₇ ⊗ p₀)))))) := by
  rw [← hexfar55_core_assoc, ← ov_rest_past_under u₂ u₃ u₅ u₆]

/-! ### The cores of the hex·far heads -/

/-- `tlComp₂₂ x` of a swap whiskered on the right by `v` (the layering of `tlComp₂₂Top`) is the `tlComp₂₂` of the swap whiskered by `𝟙 x ⊗ v`
(`tlComp₂₂_whisker_lift` at the identity letter). -/
theorem _root_.Cattrace.CastConj.tlComp₂₂_whiskerRight_lift (x : B) {Y Z Z' W V : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (τ : a ≫ b ≅ a' ≫ b') (v : W ⟶ V) :
    CastConj ((tlComp₂₂ x τ).hom ▷ (𝟙 x ⊗ₘ v)) (tlComp₂₂ x ((α_ a b v).symm ≪≫ whiskerRightIso τ v ≪≫ α_ a' b' v)).hom := by
  have h := tlComp₂₂_whisker_lift x τ v (𝟙 Y) ((α_ a b v).symm ≪≫ whiskerRightIso τ v ≪≫ α_ a' b' v) ?_
  · rw [id_tensorHom_id, Bicategory.id_whiskerLeft] at h
    exact CastConj.of_comp_cast rfl (IsCastIso.leftUnitor _).inv (CastConj.of_cast_comp rfl (IsCastIso.leftUnitor _) h)
  · simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Bicategory.id_whiskerLeft]
    exact CastConj.comp_left (IsCastIso.leftUnitor _) (CastConj.comp_right (CastConj.comp_left (IsCastIso.associator _ _ _).inv
      (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))) (IsCastIso.leftUnitor _).inv)

/-- **A sink under the pair's jump, top spelling** (the third hex·far head): the swap of the sink `F` of `w₁ w₂` with the top sink `G` of the rest
under the pair's upper strand `z₂`, under `z₁` (`tlComp₂₂ z₁ (tlComp₂₂Top z₂ _)`, κ(w)), against the pair's two jump crossings followed by the
swap with the event `𝟙 z₁ ⊗ ((𝟙 z₂ ⊗ G) ≫ runit z₂)` (κ(w′)): `sink_under_jump_two`, the unit split off and passed as a cast. -/
theorem sink_under_jump_two_top {z₁ z₂ w₁ w₂ R : B} (F : w₁ ⊗ w₂ ⟶ unitObj B) (G : R ⟶ unitObj B) :
    CastConj (tlComp₂₂ z₁ (tlComp₂₂Top z₂ (sinkTopEmptyPast F G).symm)).hom
      (((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ R)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ R) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ R)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ R) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ R))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w₂ R ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 R) ≫ assoc w₂ (z₁ ⊗ z₂) R ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ R)))) ◁ (sinkBottomPast F (𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ G) ≫ runit z₂))).inv) := by
  have hκ : IsCastIso (sinkBottomPast F (𝟙 z₁ ⊗ₘ runit z₂)) := by
    rw [runit_eqToHom, id_tensorHom_eqToHom]; exact isCast_sinkBottomPast_eqToHom F _
  have S2 := (sink_under_jump_two (z₁ := z₁) (z₂ := z₂) F G).whiskerRight (𝟙 z₁ ⊗ₘ runit z₂)
  have S3 := CastConj.whiskerLeft_whiskerRight ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ R)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ R) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ R)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ R) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ R))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w₂ R ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 R) ≫ assoc w₂ (z₁ ⊗ z₂) R ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ R)))) (sinkBottomPast F (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ G))).inv (𝟙 z₁ ⊗ₘ runit z₂)
  have S5 := (sinkBottomPast_pass_right F (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ G)) (𝟙 z₁ ⊗ₘ runit z₂) hκ).whiskerLeft ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ R)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ R) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ R)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ R) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ R))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w₂ R ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 R) ≫ assoc w₂ (z₁ ⊗ z₂) R ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ R))))
  have S6 := (sinkBottomPast_congr_inv F (E := (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ G)) ≫ (𝟙 z₁ ⊗ₘ runit z₂)) (E' := 𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ G) ≫ runit z₂))
    (by rw [id_tensorHom_comp])).whiskerLeft ((assocInv z₁ z₂ (w₁ ⊗ (w₂ ⊗ R)) ≫ assocInv (z₁ ⊗ z₂) w₁ (w₂ ⊗ R) ≫ (braid (z₁ ⊗ z₂) w₁ ⊗ₘ 𝟙 (w₂ ⊗ R)) ≫ assoc w₁ (z₁ ⊗ z₂) (w₂ ⊗ R) ≫ (𝟙 w₁ ⊗ₘ assoc z₁ z₂ (w₂ ⊗ R))) ≫ (𝟙 w₁ ⊗ₘ (assocInv z₁ z₂ (w₂ ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w₂ R ≫ (braid (z₁ ⊗ z₂) w₂ ⊗ₘ 𝟙 R) ≫ assoc w₂ (z₁ ⊗ z₂) R ≫ (𝟙 w₂ ⊗ₘ assoc z₁ z₂ R))))
  have T1 := CastConj.tlComp₂₂_whiskerRight_lift z₁ (tlComp₂₂ z₂ (sinkBottomPast F G).symm) (runit z₂)
  have T2 : CastConj (tlComp₂₂ z₁ (tlComp₂₂Top z₂ (sinkBottomPast F G).symm)).hom (tlComp₂₂ z₁ (tlComp₂₂Top z₂ (sinkTopEmptyPast F G).symm)).hom := by
    refine CastConj.tlComp₂₂_congr z₁ ?_
    simp only [tlComp₂₂Top, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    exact CastConj.assoc_spelling₂' (CastConj.tlComp₂₂_congr z₂ (CastConj.inv (CastConj.sinkTopEmptyPast_vs_bottom F G))) rfl
  exact ((((S6.trans S5).trans S3.symm).trans S2.symm).trans T1.symm).trans T2.symm

/-- **The core of the first hex·far head** (`Lcj1CStep54`/`PentLnAStep53`): the swap of the sink `F` of `y₁ y₂` with the sink `G` of `y₃ y₄`
after the jumps of `Z` over `y₁ y₂` and over `y₃ y₄ R` (the rest `R ⊗ Z`, the sink `H` of `R Z` after; κ(w)), against the swap under `Z`
followed by the braid of `Z` past `R` and `H` (κ(w′)): `sink_under_cross`, the carry `ov3n_sink_carry` passed through the sink carries
(`sinkBottomPast_pass_left/right`). -/
theorem hexfar_head1_core {Z y₁ y₂ y₃ y₄ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : y₃ ⊗ y₄ ⟶ unitObj B) (H : R ⊗ Z ⟶ unitObj B) :
    CastConj ((tlComp₂₂ Z (sinkBottomPast F (assocInv y₃ y₄ R ≫ (G ⊗ₘ 𝟙 R) ≫ lunit R)).symm).hom ▷ (braid Z R ≫ H))
      ((((𝟙 Z ⊗ₘ assocInv y₁ y₂ (y₃ ⊗ (y₄ ⊗ R))) ≫ assocInv Z (y₁ ⊗ y₂) (y₃ ⊗ (y₄ ⊗ R)) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (y₃ ⊗ (y₄ ⊗ R))) ≫ assoc (y₁ ⊗ y₂) Z (y₃ ⊗ (y₄ ⊗ R)) ≫ assoc y₁ y₂ (Z ⊗ (y₃ ⊗ (y₄ ⊗ R)))) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (braid Z (y₃ ⊗ (y₄ ⊗ R)) ≫ assoc y₃ (y₄ ⊗ R) Z ≫ (𝟙 y₃ ⊗ₘ assoc y₄ R Z))))) ◁ ((sinkBottomPast F (assocInv y₃ y₄ (R ⊗ Z) ≫ (G ⊗ₘ 𝟙 (R ⊗ Z)) ≫ lunit (R ⊗ Z))).inv ▷ H)) := by
  have K1 := sink_under_cross (Z := Z) F (assocInv y₃ y₄ R ≫ (G ⊗ₘ 𝟙 R) ≫ lunit R)
  have K2 := sinkBottomPast_pass_left F (braid Z (y₃ ⊗ (y₄ ⊗ R)) ≫ assoc y₃ (y₄ ⊗ R) Z ≫ (𝟙 y₃ ⊗ₘ assoc y₄ R Z)) (assocInv y₃ y₄ (R ⊗ Z) ≫ (G ⊗ₘ 𝟙 (R ⊗ Z)) ≫ lunit (R ⊗ Z)) (isCast_sinkBottomPast_ov3n F Z y₃ y₄ R)
  have K3 := sinkBottomPast_congr_inv F (E := (braid Z (y₃ ⊗ (y₄ ⊗ R)) ≫ assoc y₃ (y₄ ⊗ R) Z ≫ (𝟙 y₃ ⊗ₘ assoc y₄ R Z)) ≫ assocInv y₃ y₄ (R ⊗ Z) ≫ (G ⊗ₘ 𝟙 (R ⊗ Z)) ≫ lunit (R ⊗ Z)) (E' := (𝟙 Z ⊗ₘ (assocInv y₃ y₄ R ≫ (G ⊗ₘ 𝟙 R) ≫ lunit R)) ≫ braid Z R)
    (by simpa only [Category.assoc] using ov3n_sink_carry Z y₃ y₄ R G)
  have K4 := sinkBottomPast_pass_right F (𝟙 Z ⊗ₘ (assocInv y₃ y₄ R ≫ (G ⊗ₘ 𝟙 R) ≫ lunit R)) (braid Z R) (isCast_sinkBottomPast_braid' F Z R)
  have L1 := CastConj.whiskerLeft_whiskerLeft ((𝟙 Z ⊗ₘ assocInv y₁ y₂ (y₃ ⊗ (y₄ ⊗ R))) ≫ assocInv Z (y₁ ⊗ y₂) (y₃ ⊗ (y₄ ⊗ R)) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (y₃ ⊗ (y₄ ⊗ R))) ≫ assoc (y₁ ⊗ y₂) Z (y₃ ⊗ (y₄ ⊗ R)) ≫ assoc y₁ y₂ (Z ⊗ (y₃ ⊗ (y₄ ⊗ R)))) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (braid Z (y₃ ⊗ (y₄ ⊗ R)) ≫ assoc y₃ (y₄ ⊗ R) Z ≫ (𝟙 y₃ ⊗ₘ assoc y₄ R Z)))) ((sinkBottomPast F (assocInv y₃ y₄ (R ⊗ Z) ≫ (G ⊗ₘ 𝟙 (R ⊗ Z)) ≫ lunit (R ⊗ Z))).inv ▷ H)
  have L2 := CastConj.whiskerLeft_whiskerRight (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (braid Z (y₃ ⊗ (y₄ ⊗ R)) ≫ assoc y₃ (y₄ ⊗ R) Z ≫ (𝟙 y₃ ⊗ₘ assoc y₄ R Z)))) (sinkBottomPast F (assocInv y₃ y₄ (R ⊗ Z) ≫ (G ⊗ₘ 𝟙 (R ⊗ Z)) ≫ lunit (R ⊗ Z))).inv H
  have L6 := CastConj.whiskerRight_whiskerRight (sinkBottomPast F (𝟙 Z ⊗ₘ (assocInv y₃ y₄ R ≫ (G ⊗ₘ 𝟙 R) ≫ lunit R))).inv (braid Z R) H
  have inner := L6.symm.trans ((K4.symm.whiskerRight H).trans ((K3.whiskerRight H).trans ((K2.whiskerRight H).trans L2)))
  have L8 := CastConj.whiskerLeft_whiskerRight ((𝟙 Z ⊗ₘ assocInv y₁ y₂ (y₃ ⊗ (y₄ ⊗ R))) ≫ assocInv Z (y₁ ⊗ y₂) (y₃ ⊗ (y₄ ⊗ R)) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (y₃ ⊗ (y₄ ⊗ R))) ≫ assoc (y₁ ⊗ y₂) Z (y₃ ⊗ (y₄ ⊗ R)) ≫ assoc y₁ y₂ (Z ⊗ (y₃ ⊗ (y₄ ⊗ R)))) (sinkBottomPast F (𝟙 Z ⊗ₘ (assocInv y₃ y₄ R ≫ (G ⊗ₘ 𝟙 R) ≫ lunit R))).inv (braid Z R ≫ H)
  exact ((K1.whiskerRight (braid Z R ≫ H)).trans (L8.trans ((inner.whiskerLeft ((𝟙 Z ⊗ₘ assocInv y₁ y₂ (y₃ ⊗ (y₄ ⊗ R))) ≫ assocInv Z (y₁ ⊗ y₂) (y₃ ⊗ (y₄ ⊗ R)) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (y₃ ⊗ (y₄ ⊗ R))) ≫ assoc (y₁ ⊗ y₂) Z (y₃ ⊗ (y₄ ⊗ R)) ≫ assoc y₁ y₂ (Z ⊗ (y₃ ⊗ (y₄ ⊗ R))))).trans L1))).symm

/-- The restless crossing of `Z` over the pair then the pair's sink, under `x`: the top sink (`slideUnderTop_src_eq_tgt`). -/
@[reassoc]
theorem cr2_sink_top_under (x : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) :
    (𝟙 x ⊗ₘ (braid Z (y₁ ⊗ y₂) ≫ assoc y₁ y₂ Z)) ≫ (𝟙 x ⊗ₘ (assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z)) = 𝟙 x ⊗ₘ ((𝟙 Z ⊗ₘ F) ≫ runit Z) := by
  rw [← id_tensorHom_comp, slideUnderTop_src_eq_tgt]

/-- **The core of the fourth hex·far head**: the swap of the sink `F` of `y₁ y₂` with the top sink `G` (under `p q₁`, κ(w)) under `Z`, the rests
`(𝟙 Z ⊗ Top(p;F_d)) ≫ F_c`, against the three crossings `p ▷ (q₁ q₂)` under `Z y₁ y₂`, `Z ▷ (y₁ y₂)`, `Z ▷ (q₁ q₂)` under `y₁ y₂`, the swap with
`G` under `q₁ q₂ Z p` and the rests `Sk(F_d; Z ⊗ p) ≫ F_c` (κ(w′)): each crossing is passed through the sink carries, `sink_under_cross`,
`tlComp₂₂_whisker` for the crossing under `Z`. -/
theorem hexfar_head4_core {Z y₁ y₂ p q₁ q₂ S U : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : S ⟶ unitObj B) (F_d : q₁ ⊗ q₂ ⟶ unitObj B)
    (F_c : Z ⊗ p ⟶ U) :
    CastConj ((tlComp₂₂ Z (sinkBottomPast F ((𝟙 p ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ G) ≫ runit q₂)))))).symm).hom ▷ ((𝟙 Z ⊗ₘ ((𝟙 p ⊗ₘ F_d) ≫ runit p)) ≫ F_c))
      (((𝟙 Z ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 p ⊗ₘ assocInv q₁ q₂ S) ≫ assocInv p (q₁ ⊗ q₂) S ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 S) ≫ assoc (q₁ ⊗ q₂) p S ≫ assoc q₁ q₂ (p ⊗ S))))))) ≫ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (p ⊗ S)))) ≫ assocInv Z (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (p ⊗ S))) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (p ⊗ S)))) ≫ assoc (y₁ ⊗ y₂) Z (q₁ ⊗ (q₂ ⊗ (p ⊗ S))) ≫ assoc y₁ y₂ (Z ⊗ (q₁ ⊗ (q₂ ⊗ (p ⊗ S))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z ⊗ₘ assocInv q₁ q₂ (p ⊗ S)) ≫ assocInv Z (q₁ ⊗ q₂) (p ⊗ S) ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ S)) ≫ assoc (q₁ ⊗ q₂) Z (p ⊗ S) ≫ assoc q₁ q₂ (Z ⊗ (p ⊗ S))))))) ◁ ((sinkBottomPast F ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 Z ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p)))))))).inv ▷ ((assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) ≫ F_c))) := by
  have M2a := sinkBottomPast_pass_left F ((𝟙 Z ⊗ₘ assocInv q₁ q₂ (p ⊗ S)) ≫ assocInv Z (q₁ ⊗ q₂) (p ⊗ S) ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ S)) ≫ assoc (q₁ ⊗ q₂) Z (p ⊗ S) ≫ assoc q₁ q₂ (Z ⊗ (p ⊗ S))) ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 Z ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p))))))) (isCast_sinkBottomPast_ov F Z q₁ q₂ (p ⊗ S))
  have M2b := sinkBottomPast_congr_inv F (E := ((𝟙 Z ⊗ₘ assocInv q₁ q₂ (p ⊗ S)) ≫ assocInv Z (q₁ ⊗ q₂) (p ⊗ S) ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ S)) ≫ assoc (q₁ ⊗ q₂) Z (p ⊗ S) ≫ assoc q₁ q₂ (Z ⊗ (p ⊗ S))) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 Z ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p))))))) (E' := (𝟙 Z ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p)))))) ≫ (𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p))
    (by simpa only [Category.assoc] using (ov_rest_past Z q₁ q₂ ((𝟙 p ⊗ₘ G) ≫ runit p)).symm)
  have M2c := sinkBottomPast_pass_right F (𝟙 Z ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p)))))) ((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)) (isCast_sinkBottomPast_ov F Z q₁ q₂ p)
  have M2 : CastConj (((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z ⊗ₘ assocInv q₁ q₂ (p ⊗ S)) ≫ assocInv Z (q₁ ⊗ q₂) (p ⊗ S) ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ S)) ≫ assoc (q₁ ⊗ q₂) Z (p ⊗ S) ≫ assoc q₁ q₂ (Z ⊗ (p ⊗ S))))))) ◁ ((sinkBottomPast F ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 Z ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p)))))))).inv ▷ ((assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) ≫ F_c)))
      ((sinkBottomPast F (𝟙 Z ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p))))))).inv ▷ (((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)) ≫ (assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) ≫ F_c)) :=
    (CastConj.whiskerRight_whiskerRight _ _ _).symm.trans ((M2c.symm.whiskerRight _).trans ((M2b.whiskerRight _).trans
      ((M2a.whiskerRight _).trans (CastConj.whiskerLeft_whiskerRight _ _ _))))
  have M3 : CastConj (((𝟙 Z ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (p ⊗ S)))) ≫ assocInv Z (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (p ⊗ S))) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (p ⊗ S)))) ≫ assoc (y₁ ⊗ y₂) Z (q₁ ⊗ (q₂ ⊗ (p ⊗ S))) ≫ assoc y₁ y₂ (Z ⊗ (q₁ ⊗ (q₂ ⊗ (p ⊗ S))))) ◁ ((sinkBottomPast F (𝟙 Z ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p))))))).inv ▷ (((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)) ≫ (assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) ≫ F_c)))
      ((tlComp₂₂ Z (sinkBottomPast F ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p)))))).symm).hom ▷ (((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)) ≫ (assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) ≫ F_c)) :=
    ((sink_under_cross F ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p)))))).whiskerRight _).trans (CastConj.whiskerLeft_whiskerRight _ _ _)
  have M4a := sinkBottomPast_pass_left F ((𝟙 p ⊗ₘ assocInv q₁ q₂ S) ≫ assocInv p (q₁ ⊗ q₂) S ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 S) ≫ assoc (q₁ ⊗ q₂) p S ≫ assoc q₁ q₂ (p ⊗ S)) ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p))))) (isCast_sinkBottomPast_ov F p q₁ q₂ S)
  have M4b := sinkBottomPast_congr_inv F (E := ((𝟙 p ⊗ₘ assocInv q₁ q₂ S) ≫ assocInv p (q₁ ⊗ q₂) S ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 S) ≫ assoc (q₁ ⊗ q₂) p S ≫ assoc q₁ q₂ (p ⊗ S)) ≫ (𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p))))) (E' := ((𝟙 p ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ G) ≫ runit q₂))))) ≫ braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p)
    (by simpa only [Category.assoc] using ov_top_sink_carry p q₁ q₂ G)
  have M4c := sinkBottomPast_pass_right F ((𝟙 p ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ G) ≫ runit q₂))))) (braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p) (isCast_sinkBottomPast_cr2 F p q₁ q₂)
  have M4 := CastConj.tlComp₂₂_whisker Z (bb := (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 p ⊗ₘ assocInv q₁ q₂ S) ≫ assocInv p (q₁ ⊗ q₂) S ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 S) ≫ assoc (q₁ ⊗ q₂) p S ≫ assoc q₁ q₂ (p ⊗ S)))))) (τ := (sinkBottomPast F ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p)))))).symm) (σ := (sinkBottomPast F ((𝟙 p ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ G) ≫ runit q₂)))))).symm)
    (cc := braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p) (M4c.symm.trans (M4b.trans M4a))
  have hrest : (𝟙 Z ⊗ₘ ((𝟙 p ⊗ₘ F_d) ≫ runit p)) ≫ F_c = (𝟙 Z ⊗ₘ (braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p)) ≫ ((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)) ≫ (assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) ≫ F_c := by
    simp only [Category.assoc]
    rw [← sink_slide_flat_assoc F_d Z p, ← cr2_sink_top_under_assoc Z F_d p]
  refine (CastConj.whiskerRight_eq hrest ?_).symm
  have L1 := CastConj.whiskerLeft_whiskerLeft ((𝟙 Z ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 p ⊗ₘ assocInv q₁ q₂ S) ≫ assocInv p (q₁ ⊗ q₂) S ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 S) ≫ assoc (q₁ ⊗ q₂) p S ≫ assoc q₁ q₂ (p ⊗ S)))))))) (((𝟙 Z ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (p ⊗ S)))) ≫ assocInv Z (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (p ⊗ S))) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (p ⊗ S)))) ≫ assoc (y₁ ⊗ y₂) Z (q₁ ⊗ (q₂ ⊗ (p ⊗ S))) ≫ assoc y₁ y₂ (Z ⊗ (q₁ ⊗ (q₂ ⊗ (p ⊗ S))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z ⊗ₘ assocInv q₁ q₂ (p ⊗ S)) ≫ assocInv Z (q₁ ⊗ q₂) (p ⊗ S) ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ S)) ≫ assoc (q₁ ⊗ q₂) Z (p ⊗ S) ≫ assoc q₁ q₂ (Z ⊗ (p ⊗ S))))))) ((sinkBottomPast F ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 Z ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p)))))))).inv ▷ ((assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) ≫ F_c))
  have L2 := CastConj.whiskerLeft_whiskerLeft ((𝟙 Z ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (p ⊗ S)))) ≫ assocInv Z (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (p ⊗ S))) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (p ⊗ S)))) ≫ assoc (y₁ ⊗ y₂) Z (q₁ ⊗ (q₂ ⊗ (p ⊗ S))) ≫ assoc y₁ y₂ (Z ⊗ (q₁ ⊗ (q₂ ⊗ (p ⊗ S))))) ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z ⊗ₘ assocInv q₁ q₂ (p ⊗ S)) ≫ assocInv Z (q₁ ⊗ q₂) (p ⊗ S) ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ S)) ≫ assoc (q₁ ⊗ q₂) Z (p ⊗ S) ≫ assoc q₁ q₂ (Z ⊗ (p ⊗ S))))))) ((sinkBottomPast F ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 Z ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p)))))))).inv ▷ ((assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) ≫ F_c))
  have inner := (M3.trans (M2.whiskerLeft ((𝟙 Z ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (p ⊗ S)))) ≫ assocInv Z (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (p ⊗ S))) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (p ⊗ S)))) ≫ assoc (y₁ ⊗ y₂) Z (q₁ ⊗ (q₂ ⊗ (p ⊗ S))) ≫ assoc y₁ y₂ (Z ⊗ (q₁ ⊗ (q₂ ⊗ (p ⊗ S))))))).trans L2
  have L3 := CastConj.whiskerLeft_whiskerRight ((𝟙 Z ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 p ⊗ₘ assocInv q₁ q₂ S) ≫ assocInv p (q₁ ⊗ q₂) S ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 S) ≫ assoc (q₁ ⊗ q₂) p S ≫ assoc q₁ q₂ (p ⊗ S)))))))) (tlComp₂₂ Z (sinkBottomPast F ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ ((𝟙 p ⊗ₘ G) ≫ runit p)))))).symm).hom (((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)) ≫ (assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) ≫ F_c)
  have L4 := CastConj.whiskerRight_whiskerRight (tlComp₂₂ Z (sinkBottomPast F ((𝟙 p ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ G) ≫ runit q₂)))))).symm).hom (𝟙 Z ⊗ₘ (braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p)) (((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)) ≫ (assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) ≫ F_c)
  exact L4.symm.trans ((M4.whiskerRight _).trans (L3.trans ((inner.whiskerLeft ((𝟙 Z ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 p ⊗ₘ assocInv q₁ q₂ S) ≫ assocInv p (q₁ ⊗ q₂) S ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 S) ≫ assoc (q₁ ⊗ q₂) p S ≫ assoc q₁ q₂ (p ⊗ S))))))))).trans L1)))

/-- **The core of the fifth hex·far head**: the swap of the sink `F` of `y₁ y₂` with the top sink `F_d` of `q₁ q₂` under `p`, under `Z` (κ(w)),
against the restless crossing `p ▷ (q₁ q₂)` under `Z y₁ y₂`, `Z ▷ (y₁ y₂)`, `Z ▷ (q₁ q₂)` under `y₁ y₂`, and the swap with the bottom sink
`Sk(F_d; Z ⊗ p)` (κ(w′)). -/
theorem hexfar_head5_core {Z y₁ y₂ p q₁ q₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (F_d : q₁ ⊗ q₂ ⟶ unitObj B) :
    CastConj (tlComp₂₂ Z (sinkBottomPast F ((𝟙 p ⊗ₘ F_d) ≫ runit p)).symm).hom
      (((𝟙 Z ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p)))))) ≫ ((𝟙 Z ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ p))) ≫ assocInv Z (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ p)) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ p))) ≫ assoc (y₁ ⊗ y₂) Z (q₁ ⊗ (q₂ ⊗ p)) ≫ assoc y₁ y₂ (Z ⊗ (q₁ ⊗ (q₂ ⊗ p)))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)))))) ◁ (sinkBottomPast F (assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p))).inv) := by
  have M2a := sinkBottomPast_pass_left F ((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)) (assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) (isCast_sinkBottomPast_ov F Z q₁ q₂ p)
  have M2b := sinkBottomPast_congr_inv F (E := ((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)) ≫ assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p)) (E' := 𝟙 Z ⊗ₘ (assocInv q₁ q₂ p ≫ (F_d ⊗ₘ 𝟙 p) ≫ lunit p))
    (by simpa only [Category.assoc] using (sink_slide_flat F_d Z p).symm)
  have M2 := M2b.trans M2a
  have M3 := sink_under_cross (Z := Z) F (assocInv q₁ q₂ p ≫ (F_d ⊗ₘ 𝟙 p) ≫ lunit p)
  have M4a := sinkBottomPast_pass_left F (braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p) (assocInv q₁ q₂ p ≫ (F_d ⊗ₘ 𝟙 p) ≫ lunit p) (isCast_sinkBottomPast_cr2 F p q₁ q₂)
  have M4b := sinkBottomPast_congr_inv F (E := (braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p) ≫ assocInv q₁ q₂ p ≫ (F_d ⊗ₘ 𝟙 p) ≫ lunit p) (E' := (𝟙 p ⊗ₘ F_d) ≫ runit p) (slideUnderTop_src_eq_tgt F_d p).symm
  have M4 := CastConj.tlComp₂₂_whiskerLeft Z (bb := (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p))))) (τ := (sinkBottomPast F (assocInv q₁ q₂ p ≫ (F_d ⊗ₘ 𝟙 p) ≫ lunit p)).symm) (σ := (sinkBottomPast F ((𝟙 p ⊗ₘ F_d) ≫ runit p)).symm)
    (M4b.trans M4a)
  have L1 := CastConj.whiskerLeft_whiskerLeft ((𝟙 Z ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p))))))) (((𝟙 Z ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ p))) ≫ assocInv Z (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ p)) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ p))) ≫ assoc (y₁ ⊗ y₂) Z (q₁ ⊗ (q₂ ⊗ p)) ≫ assoc y₁ y₂ (Z ⊗ (q₁ ⊗ (q₂ ⊗ p)))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)))))) (sinkBottomPast F (assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p))).inv
  have L2 := CastConj.whiskerLeft_whiskerLeft ((𝟙 Z ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ p))) ≫ assocInv Z (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ p)) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ p))) ≫ assoc (y₁ ⊗ y₂) Z (q₁ ⊗ (q₂ ⊗ p)) ≫ assoc y₁ y₂ (Z ⊗ (q₁ ⊗ (q₂ ⊗ p)))) ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z ⊗ₘ assocInv q₁ q₂ p) ≫ assocInv Z (q₁ ⊗ q₂) p ≫ (braid Z (q₁ ⊗ q₂) ⊗ₘ 𝟙 p) ≫ assoc (q₁ ⊗ q₂) Z p ≫ assoc q₁ q₂ (Z ⊗ p)))))) (sinkBottomPast F (assocInv q₁ q₂ (Z ⊗ p) ≫ (F_d ⊗ₘ 𝟙 (Z ⊗ p)) ≫ lunit (Z ⊗ p))).inv
  exact (M4.trans ((((M3.trans (M2.whiskerLeft ((𝟙 Z ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ p))) ≫ assocInv Z (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ p)) ≫ (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ p))) ≫ assoc (y₁ ⊗ y₂) Z (q₁ ⊗ (q₂ ⊗ p)) ≫ assoc y₁ y₂ (Z ⊗ (q₁ ⊗ (q₂ ⊗ p)))))).trans L2).whiskerLeft ((𝟙 Z ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (braid p (q₁ ⊗ q₂) ≫ assoc q₁ q₂ p)))))))).trans L1)).symm

/-- **The core of the first head of the second hex·far step** (`Lcj1CStep55`/`PentLnAStep54`): the swap of the sink `F` of `y₁ y₂` with the sink
`G` of `q₁ q₂` under `Z₀ Z₁` and `p` (κ(w), the rests the sink `F_c` of `Z₁ p` under `Z₀`, the braid of `Z₀` past `r`, `H`) against κ(w′)'s
six jumps followed by the swap at the bottom (the rests the sink of `Z₁ p` with `r ⊗ Z₀` and `H`): the six letters are peeled from the swap
one by one, through the sink carries (`sinkBottomPast_pass_left/right`), `sink_under_cross` for the two jumps over `y₁ y₂`, and
`tlComp₂₂_whiskerLeft` for the letters under `Z₀`, `Z₁`; the rest by `ov3n_sink_carry`. -/
theorem hexfar55_head1_core {Z₀ Z₁ y₁ y₂ p q₁ q₂ r : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (G : q₁ ⊗ q₂ ⟶ unitObj B) (F_c : Z₁ ⊗ p ⟶ unitObj B)
    (H : r ⊗ Z₀ ⟶ unitObj B) :
    CastConj ((tlComp₂₂ Z₀ (tlComp₂₂ Z₁ (sinkBottomPast F ((𝟙 p ⊗ₘ (assocInv q₁ q₂ r ≫ (G ⊗ₘ 𝟙 r) ≫ lunit r)))).symm)).hom ▷ ((𝟙 Z₀ ⊗ₘ (assocInv Z₁ p r ≫ (F_c ⊗ₘ 𝟙 r) ≫ lunit r)) ≫ braid Z₀ r ≫ H))
      (((𝟙 Z₀ ⊗ₘ ((𝟙 Z₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 p ⊗ₘ assocInv q₁ q₂ r) ≫ assocInv p (q₁ ⊗ q₂) r ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 r) ≫ assoc (q₁ ⊗ q₂) p r ≫ assoc q₁ q₂ (p ⊗ r))))))))) ≫ (𝟙 Z₀ ⊗ₘ ((𝟙 Z₁ ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (p ⊗ r)))) ≫ assocInv Z₁ (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (p ⊗ r))) ≫ (braid Z₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (p ⊗ r)))) ≫ assoc (y₁ ⊗ y₂) Z₁ (q₁ ⊗ (q₂ ⊗ (p ⊗ r))) ≫ assoc y₁ y₂ (Z₁ ⊗ (q₁ ⊗ (q₂ ⊗ (p ⊗ r)))))) ≫ (𝟙 Z₀ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₁ ⊗ₘ assocInv q₁ q₂ (p ⊗ r)) ≫ assocInv Z₁ (q₁ ⊗ q₂) (p ⊗ r) ≫ (braid Z₁ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ r)) ≫ assoc (q₁ ⊗ q₂) Z₁ (p ⊗ r) ≫ assoc q₁ q₂ (Z₁ ⊗ (p ⊗ r)))))))) ≫ ((𝟙 Z₀ ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assocInv Z₀ (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ (braid Z₀ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assoc (y₁ ⊗ y₂) Z₀ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ assoc y₁ y₂ (Z₀ ⊗ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₀ ⊗ₘ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r))) ≫ assocInv Z₀ (q₁ ⊗ q₂) (Z₁ ⊗ (p ⊗ r)) ≫ (braid Z₀ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ assoc (q₁ ⊗ q₂) Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)))))))))) ◁ ((sinkBottomPast F (assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ (r ⊗ Z₀))) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ (r ⊗ Z₀)))) ≫ lunit (Z₁ ⊗ (p ⊗ (r ⊗ Z₀))))).inv ▷ ((assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H))) := by
  -- e: the jump of `Z₀` over `Z₁ p r` under `q₁ q₂`
  have Pe : CastConj (((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)))))))))) ◁ ((sinkBottomPast F (assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ (r ⊗ Z₀))) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ (r ⊗ Z₀)))) ≫ lunit (Z₁ ⊗ (p ⊗ (r ⊗ Z₀))))).inv ▷ ((assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H))) ((sinkBottomPast F (assocInv q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))) ≫ (G ⊗ₘ 𝟙 (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ lunit (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))))).inv ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H)) := by
    have s1 := sinkBottomPast_pass_left F ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)))))) (assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ (r ⊗ Z₀))) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ (r ⊗ Z₀)))) ≫ lunit (Z₁ ⊗ (p ⊗ (r ⊗ Z₀)))) (isCast_sinkBottomPast_ov3n_under₂ q₁ q₂ F Z₀ Z₁ p r)
    have s2 := sinkBottomPast_congr_inv F (E := ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)))))) ≫ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ (r ⊗ Z₀))) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ (r ⊗ Z₀)))) ≫ lunit (Z₁ ⊗ (p ⊗ (r ⊗ Z₀)))) (E' := (assocInv q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))) ≫ (G ⊗ₘ 𝟙 (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ lunit (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀))
      (by simpa only [Category.assoc] using sink_past_ov3n G Z₀ Z₁ p r)
    have s3 := sinkBottomPast_pass_right F (assocInv q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))) ≫ (G ⊗ₘ 𝟙 (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ lunit (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) (isCast_sinkBottomPast_ov3n F Z₀ Z₁ p r)
    exact (CastConj.whiskerRight_whiskerRight _ _ _).symm.trans ((s3.symm.whiskerRight _).trans ((s2.whiskerRight _).trans
      ((s1.whiskerRight _).trans (CastConj.whiskerLeft_whiskerRight _ _ _))))
  -- c₂: the jump of `Z₀` over `q₁ q₂` under `y₁ y₂`
  have Pc2 : CastConj (((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₀ ⊗ₘ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r))) ≫ assocInv Z₀ (q₁ ⊗ q₂) (Z₁ ⊗ (p ⊗ r)) ≫ (braid Z₀ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ assoc (q₁ ⊗ q₂) Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))))))) ◁ ((sinkBottomPast F (assocInv q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))) ≫ (G ⊗ₘ 𝟙 (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ lunit (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))))).inv ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H))) ((sinkBottomPast F (𝟙 Z₀ ⊗ₘ (assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r)) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ lunit (Z₁ ⊗ (p ⊗ r))))).inv ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H)) := by
    have s1 := sinkBottomPast_pass_left F ((𝟙 Z₀ ⊗ₘ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r))) ≫ assocInv Z₀ (q₁ ⊗ q₂) (Z₁ ⊗ (p ⊗ r)) ≫ (braid Z₀ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ assoc (q₁ ⊗ q₂) Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) (assocInv q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))) ≫ (G ⊗ₘ 𝟙 (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ lunit (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) (isCast_sinkBottomPast_ov F Z₀ q₁ q₂ (Z₁ ⊗ (p ⊗ r)))
    have s2 := sinkBottomPast_congr_inv F (E := ((𝟙 Z₀ ⊗ₘ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r))) ≫ assocInv Z₀ (q₁ ⊗ q₂) (Z₁ ⊗ (p ⊗ r)) ≫ (braid Z₀ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ assoc (q₁ ⊗ q₂) Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ assocInv q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))) ≫ (G ⊗ₘ 𝟙 (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ lunit (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))) (E' := 𝟙 Z₀ ⊗ₘ (assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r)) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ lunit (Z₁ ⊗ (p ⊗ r))))
      (by simpa only [Category.assoc] using (sink_slide_flat G Z₀ (Z₁ ⊗ (p ⊗ r))).symm)
    exact (s2.whiskerRight _).trans ((s1.whiskerRight _).trans (CastConj.whiskerLeft_whiskerRight _ _ _))
  -- c₁: the jump of `Z₀` over `y₁ y₂`
  have Pc1 : CastConj (((𝟙 Z₀ ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assocInv Z₀ (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ (braid Z₀ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assoc (y₁ ⊗ y₂) Z₀ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ assoc y₁ y₂ (Z₀ ⊗ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))))) ◁ ((sinkBottomPast F (𝟙 Z₀ ⊗ₘ (assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r)) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ lunit (Z₁ ⊗ (p ⊗ r))))).inv ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H)))
      ((tlComp₂₂ Z₀ (sinkBottomPast F (assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r)) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ lunit (Z₁ ⊗ (p ⊗ r)))).symm).hom ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H)) :=
    ((sink_under_cross F (assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r)) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ lunit (Z₁ ⊗ (p ⊗ r)))).whiskerRight _).trans (CastConj.whiskerLeft_whiskerRight _ _ _)
  -- b₂: the jump of `Z₁` over `q₁ q₂` under `Z₀ y₁ y₂`
  have Pb2 : CastConj (((𝟙 Z₀ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₁ ⊗ₘ assocInv q₁ q₂ (p ⊗ r)) ≫ assocInv Z₁ (q₁ ⊗ q₂) (p ⊗ r) ≫ (braid Z₁ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ r)) ≫ assoc (q₁ ⊗ q₂) Z₁ (p ⊗ r) ≫ assoc q₁ q₂ (Z₁ ⊗ (p ⊗ r))))))))) ◁ ((tlComp₂₂ Z₀ (sinkBottomPast F (assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r)) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ lunit (Z₁ ⊗ (p ⊗ r)))).symm).hom ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H)))
      ((tlComp₂₂ Z₀ (sinkBottomPast F (𝟙 Z₁ ⊗ₘ (assocInv q₁ q₂ (p ⊗ r) ≫ (G ⊗ₘ 𝟙 (p ⊗ r)) ≫ lunit (p ⊗ r)))).symm).hom ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H)) := by
    have s1 := sinkBottomPast_pass_left F ((𝟙 Z₁ ⊗ₘ assocInv q₁ q₂ (p ⊗ r)) ≫ assocInv Z₁ (q₁ ⊗ q₂) (p ⊗ r) ≫ (braid Z₁ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ r)) ≫ assoc (q₁ ⊗ q₂) Z₁ (p ⊗ r) ≫ assoc q₁ q₂ (Z₁ ⊗ (p ⊗ r))) (assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r)) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ lunit (Z₁ ⊗ (p ⊗ r))) (isCast_sinkBottomPast_ov F Z₁ q₁ q₂ (p ⊗ r))
    have s2 := sinkBottomPast_congr_inv F (E := ((𝟙 Z₁ ⊗ₘ assocInv q₁ q₂ (p ⊗ r)) ≫ assocInv Z₁ (q₁ ⊗ q₂) (p ⊗ r) ≫ (braid Z₁ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ r)) ≫ assoc (q₁ ⊗ q₂) Z₁ (p ⊗ r) ≫ assoc q₁ q₂ (Z₁ ⊗ (p ⊗ r))) ≫ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r)) ≫ (G ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ lunit (Z₁ ⊗ (p ⊗ r))) (E' := 𝟙 Z₁ ⊗ₘ (assocInv q₁ q₂ (p ⊗ r) ≫ (G ⊗ₘ 𝟙 (p ⊗ r)) ≫ lunit (p ⊗ r)))
      (by simpa only [Category.assoc] using (sink_slide_flat G Z₁ (p ⊗ r)).symm)
    exact ((CastConj.tlComp₂₂_whiskerLeft Z₀ (bb := (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₁ ⊗ₘ assocInv q₁ q₂ (p ⊗ r)) ≫ assocInv Z₁ (q₁ ⊗ q₂) (p ⊗ r) ≫ (braid Z₁ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ r)) ≫ assoc (q₁ ⊗ q₂) Z₁ (p ⊗ r) ≫ assoc q₁ q₂ (Z₁ ⊗ (p ⊗ r))))))) (s2.trans s1)).whiskerRight _).trans (CastConj.whiskerLeft_whiskerRight _ _ _)
  -- b₁: the jump of `Z₁` over `y₁ y₂` under `Z₀`
  have Pb1 : CastConj (((𝟙 Z₀ ⊗ₘ ((𝟙 Z₁ ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (p ⊗ r)))) ≫ assocInv Z₁ (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (p ⊗ r))) ≫ (braid Z₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (p ⊗ r)))) ≫ assoc (y₁ ⊗ y₂) Z₁ (q₁ ⊗ (q₂ ⊗ (p ⊗ r))) ≫ assoc y₁ y₂ (Z₁ ⊗ (q₁ ⊗ (q₂ ⊗ (p ⊗ r))))))) ◁ ((tlComp₂₂ Z₀ (sinkBottomPast F (𝟙 Z₁ ⊗ₘ (assocInv q₁ q₂ (p ⊗ r) ≫ (G ⊗ₘ 𝟙 (p ⊗ r)) ≫ lunit (p ⊗ r)))).symm).hom ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H)))
      ((tlComp₂₂ Z₀ (tlComp₂₂ Z₁ (sinkBottomPast F (assocInv q₁ q₂ (p ⊗ r) ≫ (G ⊗ₘ 𝟙 (p ⊗ r)) ≫ lunit (p ⊗ r))).symm)).hom ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H)) :=
    ((CastConj.tlComp₂₂_whiskerLeft Z₀ (sink_under_cross F (assocInv q₁ q₂ (p ⊗ r) ≫ (G ⊗ₘ 𝟙 (p ⊗ r)) ≫ lunit (p ⊗ r)))).whiskerRight _).trans (CastConj.whiskerLeft_whiskerRight _ _ _)
  -- a: the jump of `p` over `q₁ q₂` under `Z₀ Z₁ y₁ y₂`
  have Pa : CastConj (((𝟙 Z₀ ⊗ₘ ((𝟙 Z₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 p ⊗ₘ assocInv q₁ q₂ r) ≫ assocInv p (q₁ ⊗ q₂) r ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 r) ≫ assoc (q₁ ⊗ q₂) p r ≫ assoc q₁ q₂ (p ⊗ r)))))))))) ◁ ((tlComp₂₂ Z₀ (tlComp₂₂ Z₁ (sinkBottomPast F (assocInv q₁ q₂ (p ⊗ r) ≫ (G ⊗ₘ 𝟙 (p ⊗ r)) ≫ lunit (p ⊗ r))).symm)).hom ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H)))
      ((tlComp₂₂ Z₀ (tlComp₂₂ Z₁ (sinkBottomPast F ((𝟙 p ⊗ₘ (assocInv q₁ q₂ r ≫ (G ⊗ₘ 𝟙 r) ≫ lunit r)))).symm)).hom ▷ ((braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H)) := by
    have s1 := sinkBottomPast_pass_left F ((𝟙 p ⊗ₘ assocInv q₁ q₂ r) ≫ assocInv p (q₁ ⊗ q₂) r ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 r) ≫ assoc (q₁ ⊗ q₂) p r ≫ assoc q₁ q₂ (p ⊗ r)) (assocInv q₁ q₂ (p ⊗ r) ≫ (G ⊗ₘ 𝟙 (p ⊗ r)) ≫ lunit (p ⊗ r)) (isCast_sinkBottomPast_ov F p q₁ q₂ r)
    have s2 := sinkBottomPast_congr_inv F (E := ((𝟙 p ⊗ₘ assocInv q₁ q₂ r) ≫ assocInv p (q₁ ⊗ q₂) r ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 r) ≫ assoc (q₁ ⊗ q₂) p r ≫ assoc q₁ q₂ (p ⊗ r)) ≫ assocInv q₁ q₂ (p ⊗ r) ≫ (G ⊗ₘ 𝟙 (p ⊗ r)) ≫ lunit (p ⊗ r)) (E' := (𝟙 p ⊗ₘ (assocInv q₁ q₂ r ≫ (G ⊗ₘ 𝟙 r) ≫ lunit r)))
      (by simpa only [Category.assoc] using (sink_slide_flat G p r).symm)
    exact ((CastConj.tlComp₂₂_whiskerLeft Z₀ (CastConj.tlComp₂₂_whiskerLeft Z₁ (bb := (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 p ⊗ₘ assocInv q₁ q₂ r) ≫ assocInv p (q₁ ⊗ q₂) r ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 r) ≫ assoc (q₁ ⊗ q₂) p r ≫ assoc q₁ q₂ (p ⊗ r)))))) (s2.trans s1))).whiskerRight _).trans
      (CastConj.whiskerLeft_whiskerRight _ _ _)
  have hrest : (𝟙 Z₀ ⊗ₘ (assocInv Z₁ p r ≫ (F_c ⊗ₘ 𝟙 r) ≫ lunit r)) ≫ braid Z₀ r ≫ H = (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)) ≫ (assocInv Z₁ p (r ⊗ Z₀) ≫ (F_c ⊗ₘ 𝟙 (r ⊗ Z₀)) ≫ lunit (r ⊗ Z₀)) ≫ H := by
    simp only [Category.assoc]
    rw [ov3n_sink_carry_assoc]
  refine (CastConj.whiskerRight_eq hrest ?_).symm
  have Q1 := Pc2.trans ((Pe.whiskerLeft _).trans (CastConj.whiskerLeft_whiskerLeft ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₀ ⊗ₘ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r))) ≫ assocInv Z₀ (q₁ ⊗ q₂) (Z₁ ⊗ (p ⊗ r)) ≫ (braid Z₀ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ assoc (q₁ ⊗ q₂) Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r)))))))) ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)))))))))) _))
  have Q2 := Pc1.trans ((Q1.whiskerLeft _).trans (CastConj.whiskerLeft_whiskerLeft ((𝟙 Z₀ ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assocInv Z₀ (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ (braid Z₀ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assoc (y₁ ⊗ y₂) Z₀ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ assoc y₁ y₂ (Z₀ ⊗ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))))) ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₀ ⊗ₘ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r))) ≫ assocInv Z₀ (q₁ ⊗ q₂) (Z₁ ⊗ (p ⊗ r)) ≫ (braid Z₀ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ assoc (q₁ ⊗ q₂) Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)))))))))) _))
  have Q3 := Pb2.trans ((Q2.whiskerLeft _).trans (CastConj.whiskerLeft_whiskerLeft ((𝟙 Z₀ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₁ ⊗ₘ assocInv q₁ q₂ (p ⊗ r)) ≫ assocInv Z₁ (q₁ ⊗ q₂) (p ⊗ r) ≫ (braid Z₁ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ r)) ≫ assoc (q₁ ⊗ q₂) Z₁ (p ⊗ r) ≫ assoc q₁ q₂ (Z₁ ⊗ (p ⊗ r))))))))) (((𝟙 Z₀ ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assocInv Z₀ (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ (braid Z₀ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assoc (y₁ ⊗ y₂) Z₀ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ assoc y₁ y₂ (Z₀ ⊗ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₀ ⊗ₘ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r))) ≫ assocInv Z₀ (q₁ ⊗ q₂) (Z₁ ⊗ (p ⊗ r)) ≫ (braid Z₀ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ assoc (q₁ ⊗ q₂) Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)))))))))) _))
  have Q4 := Pb1.trans ((Q3.whiskerLeft _).trans (CastConj.whiskerLeft_whiskerLeft ((𝟙 Z₀ ⊗ₘ ((𝟙 Z₁ ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (p ⊗ r)))) ≫ assocInv Z₁ (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (p ⊗ r))) ≫ (braid Z₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (p ⊗ r)))) ≫ assoc (y₁ ⊗ y₂) Z₁ (q₁ ⊗ (q₂ ⊗ (p ⊗ r))) ≫ assoc y₁ y₂ (Z₁ ⊗ (q₁ ⊗ (q₂ ⊗ (p ⊗ r))))))) ((𝟙 Z₀ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₁ ⊗ₘ assocInv q₁ q₂ (p ⊗ r)) ≫ assocInv Z₁ (q₁ ⊗ q₂) (p ⊗ r) ≫ (braid Z₁ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ r)) ≫ assoc (q₁ ⊗ q₂) Z₁ (p ⊗ r) ≫ assoc q₁ q₂ (Z₁ ⊗ (p ⊗ r)))))))) ≫ ((𝟙 Z₀ ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assocInv Z₀ (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ (braid Z₀ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assoc (y₁ ⊗ y₂) Z₀ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ assoc y₁ y₂ (Z₀ ⊗ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₀ ⊗ₘ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r))) ≫ assocInv Z₀ (q₁ ⊗ q₂) (Z₁ ⊗ (p ⊗ r)) ≫ (braid Z₀ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ assoc (q₁ ⊗ q₂) Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)))))))))) _))
  exact Pa.trans ((Q4.whiskerLeft _).trans (CastConj.whiskerLeft_whiskerLeft ((𝟙 Z₀ ⊗ₘ ((𝟙 Z₁ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 p ⊗ₘ assocInv q₁ q₂ r) ≫ assocInv p (q₁ ⊗ q₂) r ≫ (braid p (q₁ ⊗ q₂) ⊗ₘ 𝟙 r) ≫ assoc (q₁ ⊗ q₂) p r ≫ assoc q₁ q₂ (p ⊗ r)))))))))) ((𝟙 Z₀ ⊗ₘ ((𝟙 Z₁ ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (p ⊗ r)))) ≫ assocInv Z₁ (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (p ⊗ r))) ≫ (braid Z₁ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (p ⊗ r)))) ≫ assoc (y₁ ⊗ y₂) Z₁ (q₁ ⊗ (q₂ ⊗ (p ⊗ r))) ≫ assoc y₁ y₂ (Z₁ ⊗ (q₁ ⊗ (q₂ ⊗ (p ⊗ r)))))) ≫ (𝟙 Z₀ ⊗ₘ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₁ ⊗ₘ assocInv q₁ q₂ (p ⊗ r)) ≫ assocInv Z₁ (q₁ ⊗ q₂) (p ⊗ r) ≫ (braid Z₁ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (p ⊗ r)) ≫ assoc (q₁ ⊗ q₂) Z₁ (p ⊗ r) ≫ assoc q₁ q₂ (Z₁ ⊗ (p ⊗ r)))))))) ≫ ((𝟙 Z₀ ⊗ₘ assocInv y₁ y₂ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assocInv Z₀ (y₁ ⊗ y₂) (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ (braid Z₀ (y₁ ⊗ y₂) ⊗ₘ 𝟙 (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r))))) ≫ assoc (y₁ ⊗ y₂) Z₀ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))) ≫ assoc y₁ y₂ (Z₀ ⊗ (q₁ ⊗ (q₂ ⊗ (Z₁ ⊗ (p ⊗ r)))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 Z₀ ⊗ₘ assocInv q₁ q₂ (Z₁ ⊗ (p ⊗ r))) ≫ assocInv Z₀ (q₁ ⊗ q₂) (Z₁ ⊗ (p ⊗ r)) ≫ (braid Z₀ (q₁ ⊗ q₂) ⊗ₘ 𝟙 (Z₁ ⊗ (p ⊗ r))) ≫ assoc (q₁ ⊗ q₂) Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc q₁ q₂ (Z₀ ⊗ (Z₁ ⊗ (p ⊗ r))))))) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ ((𝟙 q₁ ⊗ₘ ((𝟙 q₂ ⊗ₘ (braid Z₀ (Z₁ ⊗ (p ⊗ r)) ≫ assoc Z₁ (p ⊗ r) Z₀ ≫ (𝟙 Z₁ ⊗ₘ assoc p r Z₀)))))))))) _))

end

end Cattrace.MonoidalBicategory
