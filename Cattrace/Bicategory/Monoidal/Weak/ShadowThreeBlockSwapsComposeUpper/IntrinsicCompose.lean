import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper.LevelIdentity
import Cattrace.Bicategory.PassPairKit

/-!
# (C°) The intrinsic mirrored swaps compose: `T°^{top}_1 = T°^{bot}_1 ; T°^{bot}_2` — WEAK

DAG node `lem_three_block_swaps_intrinsic_compose_upper` (G1, hand S15's split of 2026-11-13 of the upper swaps-compose twin
`lem_shadow_three_block_swaps_compose_upper_weak`; the upper counterpart of the lower row (C), `lem_three_block_swaps_intrinsic_compose`,
G4's; CANONICAL_FORMS v3.1 §3 second table, §2.3, §4.1, §11). The text of the landed quasistrict `stbsm_intrinsic_compose`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper.G1ComposeMirror`, l. 124-126) read over a symmetric monoidal
bicategory `B` in the FULLY WEAK sense of Stay's Definitions 6.3 and 6.10 as the paper recalls them
(`Cattrace.SymmetricMonoidalBicategoryWeak`, `coord/changes/weak_classes.md`; the human's decision of 2026-11-11, `SETUP.md`), every
constraint a genuine cell. The quasistrict proof is a cast erasure and is NOT generalized (the maintainer's ruling of 2026-11-12); this
twin is stated anew with the weak proof of its node in the docstring of the theorem.

## Setting (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells`, the `ShadowDatum` section)

Upper data `dR, dS, dP : ShadowDatum .upper R, S, P` (duals `R', S', P'`, coevaluations `C'_R = dR.coev : I → R' ⊗ R`, evaluations
`E'_R = dR.ev : R ⊗ R' → I`; `def_shadow_functor_either_side` with `s = upper`), 1-cells `M : R ⟶ S`, `N : S ⟶ P`, `Q : P ⟶ R` (the data
`(A₁, A₂, A₃; f₁, f₂, f₃)` of `def_shadow_three_block_necklace_upper` in the lettering of `ShadowThreeBlockNecklaceUpper`). The fully opened
mirrored necklaces `Φ°_3^{[1]} = necklaceThreeMirror dR dS dP M N Q`, `Φ°_3^{[2]} = necklaceThreeMirror dS dP dR N Q M`,
`Φ°_3^{[3]} = necklaceThreeMirror dP dR dS Q M N : I ⟶ I`,
`Φ°_3^{[1]} = R•_I ⊙ (R•_I ⊗ U) ⊙ ((C'_R ⊗ C'_S) ⊗ C'_P) ⊙ (((1_{R'} ⊗ M) ⊗ (1_{S'} ⊗ N)) ⊗ (1_{P'} ⊗ Q)) ⊙ P^{(3)mir}_{[1]} ⊙ ((E'_S ⊗ E'_P) ⊗ E'_R) ⊙ (R_I ⊗ U) ⊙ R_I`
with `P^{(3)mir}_{[1]} = cyclicShiftThreeMirror R R' P P' S S'`. The intrinsic mirrored swaps (`def_three_block_compat_cells`, moved from
`G1IntrinsicMirror` l. 114-175 under their exact names):

* `T°^{top}_1 = stbsm_swapTopIntrinsic dR dS dP M N Q : Φ°_3^{[1]} ≅ Φ°_3^{[3]}`, the list `unitSwapTopPreMirror ; (stbsm_tgtNat C'_P C'_R C'_S)⁻¹ ;
  (stbsm_tgtNat (1_{P'} ⊗ Q) (1_{R'} ⊗ M) (1_{S'} ⊗ N))⁻¹ ; swapTopBlockMirror R R' P P' S S' ; (stbsm_tgtNat E'_R E'_S E'_P)⁻¹ ; unitSwapTopSufMirror`;
* `T°^{bot}_1 = stbsm_swapBotIntrinsic dR dS dP M N Q : Φ°_3^{[1]} ≅ Φ°_3^{[2]}`, the list `unitSwapBotPreMirror ; (stbsm_botNat C'_R C'_S C'_P)⁻¹ ;
  (stbsm_botNat (1_{R'} ⊗ M) (1_{S'} ⊗ N) (1_{P'} ⊗ Q))⁻¹ ; swapBotBlockMirror R R' P P' S S' ; (stbsm_botNat E'_S E'_P E'_R)⁻¹ ; unitSwapBotSufMirror`;
* `T°^{bot}_2 = stbsm_swapBotIntrinsic dS dP dR N Q M : Φ°_3^{[2]} ≅ Φ°_3^{[3]}`, the same at the rotated data
  (`C'_S, C'_P, C'_R`; `1_{S'} ⊗ N, 1_{P'} ⊗ Q, 1_{R'} ⊗ M`; `swapBotBlockMirror S S' R R' P P'`; `E'_P, E'_R, E'_S`);

each cell whiskered by the rest of the necklace word and glued by the associators of `⊙` (`≪⊗≫`). The words: `stbsm_botWord X Y Z = b_{Y⊗Z,X} ⊙ a•_{X,Y,Z}`
(one block carried past two), `threeBlockSrcA' X Y Z = Λ' ⊙ a•` (two one-block words in a row), `threeBlockTgtA' X Y Z = Ρ' ⊙ a•` (the top word),
`threeBlockXiIsoA' X Y Z = Ξ' ▷ a• : threeBlockSrcA' ≅ threeBlockTgtA'` (`lem_three_block_braiding_modification`, one component of the syllepsis `ν`).

## The claim

`T°^{top}_1 = T°^{bot}_1 ; T°^{bot}_2` as 2-cells `Φ°_3^{[1]} ⇒ Φ°_3^{[3]}` of `B(I, I)` (`stbsm_intrinsic_compose_weak`): carrying the last
block `P` to the first place in one stroke is carrying the first block to the last place twice. The weak content: the three levels are matched by the
level identity `lem_three_block_swaps_level_identity_upper` (`stbsm_level_weak`; `Ξ' ▷ a•` at each level, hence three components of `ν`), and what the
`Ξ' ▷ a•` leave at the strand level and at the two unit ends is exactly the instance (Σ°) of `lem_three_block_cyclic_shift_compat_weak`
(`threeBlockSwapsResidueMirror_weak`, `threeBlockSwapsResiduePrefixMirror_weak`, `threeBlockSwapsResidueSuffixMirror_weak` of
`Weak.ThreeBlockCanonical.SwapsResidue`), the coherence residue of the hexagon axiom over weak `B`, which the quasistrict proof discharged by cast
commutation.

## Edge checks

* Types: `T°^{bot}_1 : Φ°_3^{[1]} ≅ Φ°_3^{[2]}` and `T°^{bot}_2 : Φ°_3^{[2]} ≅ Φ°_3^{[3]}` compose, and `T°^{top}_1 : Φ°_3^{[1]} ≅ Φ°_3^{[3]}` has the same
  endpoints: both sides are 2-cells `necklaceThreeMirror dR dS dP M N Q ⟶ necklaceThreeMirror dP dR dS Q M N`.
* `R = S = P` with `M = N = Q` is allowed (the rotated data coincide; the three necklaces are one 1-cell and the claim is an identity between two
  endo-2-cells of it, still not trivial); `M, N, Q` identities likewise.
* One-object strict case (a symmetric monoidal category as a bicategory with one 0-cell, every constraint an identity): every 1-cell is `𝟙`, every cell
  an identity, both sides `𝟙`.
* No cusp (`△`) occurs; the statement is natural in `M, N, Q` (every cell of the swaps is).
* The lower row (C) (`stbs_intrinsic_compose`'s weak twin, G4) is the mirror word for word (`stbsm_ ↦ stbs_`, the same rotated second instance).

Conventions: composition diagrammatic (`f ≫ g` is `f ⊙ g`, `α ≫ β` is "`α` then `β`"); `α_`, `λ_`, `ρ_` the coherence isomorphisms of `B` for `⊙`;
`a•` the adjoint inverse of the associator of `⊗`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-! ### The regions as lemmas

The proof is the node's C1°-C5° as the assembly of the involutivity proofs, through the public kit `Cattrace.Bicategory.PassPairKit`
(`lem_pass_pair_kit`): the three intrinsic swaps are swaps of a word through the necklace — a prefix cell inserting the word after
`R•_I ⊙ (R•_I ⊗ U)`, one square per letter, a suffix cell absorbing it — and the two bottom swaps paste level by level into the top swap.
The kit's shapes for this: `pairPass3`/`pairEnd3` (the letter order changes at every swap, `w → w' → w''`), `swapEnd2` (the two-letter
prefix), `passConsEnd`, and the conjugates `conj θ θ' q = (θ ▷ w) ; q ; (w'' ◁ θ'⁻¹)`, `conjEnd` by the change of word
`θ_{X,Y,Z} := r_{X,Y,Z} ≪≫ (Ξ' ▷ a•)_{X,Y,Z} : stbsm_botWord Y Z X ⊙ stbsm_botWord X Y Z ≅ threeBlockTgtA' X Y Z`, which telescope
(`passConsEnd_conj`, `swapEnd2_conj`); the laws `pairEnd3_passConsEnd`, `swapEnd2_comp` are C2°'s interchanges, one
`whisker_exchange` each. This side's regions, private:

* `pairPass3_botNat_inv` (C3°: the three levels at once, from `stbsm_level_weak`, SU's level identity);
* `pairPass3_swapBotBlockMirror` (C4° (ii): the strand level, from `threeBlockSwapsResidueMirror_weak`, the (Σ°) instance — a named `sorry`,
  blocked on the human's decision, cited never derived; `swapBotSq` is the strand cell with the associator its right-nested source needs);
* `prefix_pair`, `suffix_pair` (C4° (i), (iii): the two unit ends, from `threeBlockSwapsResiduePrefixMirror_weak` / `…SuffixMirror_weak`);
* `stbsm_swapBotIntrinsic_hom_eq`, `stbsm_swapTopIntrinsic_hom_eq` (C1°: the `≪⊗≫` glue is coherence, `bicategory`);
* the theorem (C5°): one `rw` chain. The lower row (C) (`…SwapsCompose.IntrinsicCompose`, G4) is the mirror word for word. -/

open PassPair

section Regions

/-- `θ_{X,Y,Z} := r_{X,Y,Z} ≪≫ (Ξ' ▷ a•)_{X,Y,Z} : stbsm_botWord Y Z X ⊙ stbsm_botWord X Y Z ≅ threeBlockTgtA' X Y Z`: the two bottom
words rebracketed to `Λ' ⊙ a•` and carried to the top word by the modification `Ξ'` (one component of `ν`). -/
private def θ (X Y Z : B) : stbsm_botWord Y Z X ≫ stbsm_botWord X Y Z ≅ threeBlockTgtA' X Y Z :=
  stbsm_srcWord_rebracket X Y Z ≪≫ threeBlockXiIsoA' X Y Z

/-- C3°, the three levels at once: the level pair of the two inverted one-block cells is the inverted top cell conjugated by `θ`
(`stbsm_level_weak`, `lem_three_block_swaps_level_identity_upper`, read with `r` moved to the other side). -/
private theorem pairPass3_botNat_inv {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    pairPass3 (stbsm_botNat f g h).inv (stbsm_botNat g h f).inv =
      conj (θ X Y Z) (θ X' Y' Z') (stbsm_tgtNat h f g).inv := by
  calc pairPass3 (stbsm_botNat f g h).inv (stbsm_botNat g h f).inv
      = (stbsm_srcWord_rebracket X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫
          ((stbsm_srcWord_rebracket X Y Z).inv ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫
            (Bicategory.associator (stbsm_botWord Y Z X) (stbsm_botWord X Y Z) ((f ⊗ₘ g) ⊗ₘ h)).hom ≫
            stbsm_botWord Y Z X ◁ (stbsm_botNat f g h).inv ≫
            (Bicategory.associator (stbsm_botWord Y Z X) ((g ⊗ₘ h) ⊗ₘ f) (stbsm_botWord X' Y' Z')).inv ≫
            (stbsm_botNat g h f).inv ▷ stbsm_botWord X' Y' Z' ≫
            (Bicategory.associator ((h ⊗ₘ f) ⊗ₘ g) (stbsm_botWord Y' Z' X') (stbsm_botWord X' Y' Z')).hom ≫
            ((h ⊗ₘ f) ⊗ₘ g) ◁ (stbsm_srcWord_rebracket X' Y' Z').hom) ≫
          ((h ⊗ₘ f) ⊗ₘ g) ◁ (stbsm_srcWord_rebracket X' Y' Z').inv := by
        dsimp only [pairPass3]
        simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
    _ = (stbsm_srcWord_rebracket X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫
          ((threeBlockXiIsoA' X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫ (stbsm_tgtNat h f g).inv ≫
            ((h ⊗ₘ f) ⊗ₘ g) ◁ (threeBlockXiIsoA' X' Y' Z').inv) ≫
          ((h ⊗ₘ f) ⊗ₘ g) ◁ (stbsm_srcWord_rebracket X' Y' Z').inv := by
        rw [stbsm_level_weak f g h]
    _ = conj (θ X Y Z) (θ X' Y' Z') (stbsm_tgtNat h f g).inv := by
        dsimp only [conj, θ]
        simp only [Iso.trans_hom, Iso.trans_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- The strand square of a bottom swap in the shape of a square at the letter `P^{(3)mir}_{[1]}`: `swapBotBlockMirror` is declared with
its source word right-nested (`b ⊙ (a• ⊙ P)`), so an associator of `⊙` brings it to `stbsm_botWord(blocks) ⊙ P`. -/
private def swapBotSq (X X' Y Y' Z Z' : B) :
    stbsm_botWord (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X) ≫ cyclicShiftThreeMirror X X' Y Y' Z Z' ⟶
      cyclicShiftThreeMirror Z Z' X X' Y Y' ≫ stbsm_botWord (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X') :=
  (α_ (braid ((Z' ⊗ Y) ⊗ (Y' ⊗ X)) (X' ⊗ Z)) (assocInv (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X)) (cyclicShiftThreeMirror X X' Y Y' Z Z')).hom ≫
    (swapBotBlockMirror X X' Y Y' Z Z').hom

/-- C4° (ii), the strand level: the pair of the two bottom strand cells is the top strand cell conjugated by `θ` at the block triples —
`threeBlockSwapsResidueMirror_weak`, the instance (Σ°) of `lem_three_block_cyclic_shift_compat_weak` (a named `sorry`, blocked on the
human's decision; cited, not derived), read through the definitions of `swapsResidueTopMirror`/`swapsResidueBotMirror`. -/
private theorem pairPass3_swapBotBlockMirror (X X' Y Y' Z Z' : B) :
    pairPass3 (swapBotSq X X' Y Y' Z Z') (swapBotSq Z Z' X X' Y Y') =
      conj (θ (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X)) (θ (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')) (swapTopBlockMirror X X' Y Y' Z Z').hom := by
  calc pairPass3 (swapBotSq X X' Y Y' Z Z') (swapBotSq Z Z' X X' Y Y')
      = (stbsm_srcWord_rebracket (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X)).hom ▷ cyclicShiftThreeMirror X X' Y Y' Z Z' ≫
          (swapsResidueBotMirror X X' Y Y' Z Z').hom ≫
          cyclicShiftThreeMirror Y Y' Z Z' X X' ◁ (stbsm_srcWord_rebracket (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')).inv := by
        dsimp only [pairPass3, swapBotSq, swapsResidueBotMirror, stbsm_srcWord_rebracket]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv]
        bicategory
    _ = conj (θ (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X)) (θ (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')) (swapTopBlockMirror X X' Y Y' Z Z').hom := by
        rw [← threeBlockSwapsResidueMirror_weak]
        dsimp only [conj, θ, swapsResidueTopMirror]
        simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight,
          whiskerLeft_comp, Category.assoc]

/-- C4° (i), the prefix: the two bottom prefix cells compose to the top prefix cell followed by `θ⁻¹_{I,I,I}`
(`threeBlockSwapsResiduePrefixMirror_weak`, the (Σ°) instance at the unit triple, through `unitResidueTopPreMirror`/`BotPreMirror`). -/
private theorem prefix_pair :
    (unitSwapBotPreMirror B).hom ≫
        (α_ (runitInv (unitObj B)) (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
          (stbsm_botWord (unitObj B) (unitObj B) (unitObj B))).inv ≫
        (unitSwapBotPreMirror B).hom ▷ stbsm_botWord (unitObj B) (unitObj B) (unitObj B) ≫
        (α_ (runitInv (unitObj B))
          ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ stbsm_botWord (unitObj B) (unitObj B) (unitObj B))
          (stbsm_botWord (unitObj B) (unitObj B) (unitObj B))).hom ≫
        runitInv (unitObj B) ◁ (α_ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))
          (stbsm_botWord (unitObj B) (unitObj B) (unitObj B)) (stbsm_botWord (unitObj B) (unitObj B) (unitObj B))).hom =
      (unitSwapTopPreMirror B).hom ≫
        runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (θ (unitObj B) (unitObj B) (unitObj B)).inv) := by
  calc _ = (unitResidueBotPreMirror B).hom ≫
          runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
            (stbsm_srcWord_rebracket (unitObj B) (unitObj B) (unitObj B)).inv) := by
        dsimp only [unitResidueBotPreMirror, stbsm_srcWord_rebracket]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom,
          whiskerRightIso_hom, whiskerLeftIso_inv]
        bicategory
    _ = _ := by
        rw [← threeBlockSwapsResiduePrefixMirror_weak]
        dsimp only [unitResidueTopPreMirror, θ]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerLeft_comp, Category.assoc]
        bicategory

/-- C4° (iii), the suffix: the two bottom suffix cells paste to `θ_{I,I,I}` followed by the top suffix cell
(`threeBlockSwapsResidueSuffixMirror_weak`, the (Σ°) instance at the unit triple, through `unitResidueTopSufMirror`/`BotSufMirror`). -/
private theorem suffix_pair :
    pairEnd3
        ((α_ (braid (unitObj B ⊗ unitObj B) (unitObj B)) (assocInv (unitObj B) (unitObj B) (unitObj B))
          ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))).hom ≫ (unitSwapBotSufMirror B).hom)
        ((α_ (braid (unitObj B ⊗ unitObj B) (unitObj B)) (assocInv (unitObj B) (unitObj B) (unitObj B))
          ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))).hom ≫ (unitSwapBotSufMirror B).hom) =
      conjEnd (θ (unitObj B) (unitObj B) (unitObj B)) (unitSwapTopSufMirror B).hom := by
  calc _ = (stbsm_srcWord_rebracket (unitObj B) (unitObj B) (unitObj B)).hom ▷
            ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)) ≫ (unitResidueBotSufMirror B).hom := by
        dsimp only [pairEnd3, unitResidueBotSufMirror, stbsm_srcWord_rebracket]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
          whiskerLeftIso_hom]
        bicategory
    _ = _ := by
        rw [← threeBlockSwapsResidueSuffixMirror_weak]
        dsimp only [unitResidueTopSufMirror, conjEnd, θ]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom,
          comp_whiskerRight, Category.assoc]
        bicategory

/-- C1°, the bottom swap as a swap shape: insert `stbsm_botWord I I I` after the prefix, pass it by the four squares, absorb it. -/
private theorem stbsm_swapBotIntrinsic_hom_eq :
    (stbsm_swapBotIntrinsic dR dS dP M N Q).hom =
      swapEnd2 (unitSwapBotPreMirror B).hom
        (passConsEnd (stbsm_botNat dR.coev dS.coev dP.coev).inv
          (passConsEnd (stbsm_botNat (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)).inv
            (passConsEnd (swapBotSq R dR.dual P dP.dual S dS.dual)
              (passConsEnd (stbsm_botNat dS.ev dP.ev dR.ev).inv
                ((α_ (braid (unitObj B ⊗ unitObj B) (unitObj B)) (assocInv (unitObj B) (unitObj B) (unitObj B))
                  ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))).hom ≫
                  (unitSwapBotSufMirror B).hom))))) := by
  simp only [stbsm_swapBotIntrinsic, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, swapEnd2, passConsEnd, swapBotSq]
  bicategory

/-- C1°, the top swap as a swap shape: insert `threeBlockTgtA' I I I` after the prefix, pass it by the four squares, absorb it. -/
private theorem stbsm_swapTopIntrinsic_hom_eq :
    (stbsm_swapTopIntrinsic dR dS dP M N Q).hom =
      swapEnd2 (unitSwapTopPreMirror B).hom
        (passConsEnd (stbsm_tgtNat dP.coev dR.coev dS.coev).inv
          (passConsEnd (stbsm_tgtNat (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)).inv
            (passConsEnd (swapTopBlockMirror R dR.dual P dP.dual S dS.dual).hom
              (passConsEnd (stbsm_tgtNat dR.ev dS.ev dP.ev).inv (unitSwapTopSufMirror B).hom)))) := by
  simp only [stbsm_swapTopIntrinsic, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, swapEnd2, passConsEnd]
  bicategory

end Regions

/-- **(C°) The intrinsic mirrored swaps compose, weak** (DAG node `lem_three_block_swaps_intrinsic_compose_upper`):
`T°^{top}_1 = T°^{bot}_1 ; T°^{bot}_2`, i.e. `(stbsm_swapTopIntrinsic dR dS dP M N Q).hom = (stbsm_swapBotIntrinsic dR dS dP M N Q).hom ≫
(stbsm_swapBotIntrinsic dS dP dR N Q M).hom` as 2-cells `Φ°_3^{[1]} ⇒ Φ°_3^{[3]}` of `B(I, I)`. The text of the quasistrict
`stbsm_intrinsic_compose` (`…ShadowThreeBlockSwapsComposeUpper.G1ComposeMirror` l. 124-126) over `[SymmetricMonoidalBicategoryWeak B]`.

**Source.** No document states it: Campbell–Ponto, proof of Proposition 6.11, Figure `fig:shadow_isomorphism_assoc` (`iterated_traces.tex` line 1111,
"all regions commute by the naturality of the monoidal symmetry map and the unit maps"); the lemma is the agent's — steps S3°, S5°-S7° of
`lem_shadow_three_block_swaps_compose_upper_weak` for the intrinsic swaps, the mirror of the lower row (C) of COMPAT_WEAK_PARTS.md §4; the
quasistrict proof is a cast erasure (`G1ComposeMirror` l. 127-170: the strand and unit cells erased to `eqToHom`, the generic `stbs_core`, `stbsm_level`
with `eqToHom`) and does not carry over.

**Proof (the node's steps C1°-C5°; `proof_source` by agent, G1 hand S15, 2026-11-13).**

* **C1° (the two sides as lists).** Unfold the `≪⊗≫` glue of the three intrinsic swaps (`bicategoricalIsoComp`: `BicategoricalCoherence`'s
  `refl`/`whiskerLeft`/`whiskerRight`/`assoc` isos — over weak `B` the associators and unitors of `⊙`, genuine but coherent,
  `mathlib_bicategory_coherence`) into the cell lists above, each cell whiskered on the left by the necklace prefix up to its level and on the right by
  the suffix from its level. LEFT: the six cells of `T°^{top}_1`. RIGHT: the six of `T°^{bot}_1`, then the six of `T°^{bot}_2` acting on the letters of
  `Φ°_3^{[2]}`. (Quasistrictly the glue and the unit/strand cells were erased to `eqToHom`; weakly every one is kept.)
* **C2° (interchange sorting).** Two cells on disjoint blocks of the word commute (`whisker_exchange`, `mathlib_whisker_exchange`): the cells of
  `T°^{bot}_2` are moved back to the level of the corresponding cells of `T°^{bot}_1`, so that the right side reads, level by level: prefix
  (`unitSwapBotPreMirror` twice, at the two prefixes), C-level (`(stbsm_botNat C'_R C'_S C'_P)⁻¹` of the first swap, then `(stbsm_botNat C'_S C'_P C'_R)⁻¹`
  of the second, on `Φ°_3^{[2]}`'s letters), box level, strand level (`swapBotBlockMirror R R' P P' S S'` then `swapBotBlockMirror S S' R R' P P'`),
  E-level, suffix — the same permutation of genuine cells as the quasistrict `stbs_core`, with the `≪⊗≫` glue carried along (the associators of `⊙`
  re-associated by coherence).
* **C3° (the level identity at the three levels).** At each level the pair of inverted one-block cells of the right side is, by
  `lem_three_block_swaps_level_identity_upper` in its inverted form L4° (`stbsm_level_weak`, `…SwapsComposeUpper.LevelIdentity`) — at
  `(f, g, h) = (C'_R, C'_S, C'_P)` for the C-level, `(1_{R'} ⊗ M, 1_{S'} ⊗ N, 1_{P'} ⊗ Q)` for the box level, `(E'_S, E'_P, E'_R)` for the E-level,
  whiskered by the prefix word and the suffix word of that level as the quasistrict instances fix them (`G1ComposeMirror` l. 150-170) — equal to the
  inverted top cell `(stbsm_tgtNat h f g)⁻¹` of `T°^{top}_1` at that level, conjugated by `(Ξ' ▷ a•)` at the level's source strand triple before and
  `(Ξ' ▷ a•)⁻¹` at its target triple after, with the rebracketings `r` (`stbsm_tgtNat_inv` of `CompatCells` read backwards:
  `(stbsm_srcNat h f g)⁻¹ = (Ξ' ▷ a•)_{X,Y,Z} ▷ _ ≫ (stbsm_tgtNat h f g)⁻¹ ≫ _ ◁ (Ξ' ▷ a•)⁻¹_{X',Y',Z'}`). The three top cells are exactly those of
  `T°^{top}_1`: `(stbsm_tgtNat C'_P C'_R C'_S)⁻¹`, `(stbsm_tgtNat (1_{P'} ⊗ Q) (1_{R'} ⊗ M) (1_{S'} ⊗ N))⁻¹`, `(stbsm_tgtNat E'_R E'_S E'_P)⁻¹`. This is
  where the syllepsis enters, three times: each `Ξ'` carries one component of `ν` (`lem_three_block_braiding_modification`, cell (x5')).
* **C4° (the `Ξ' ▷ a•` cancel between adjacent levels; the (Σ°) residue is what is left).** The target triple of the C-level is the source triple of the
  box level (the strands `(R' ⊗ R, S' ⊗ S, P' ⊗ P)` after the coevaluations), so the trailing `(Ξ' ▷ a•)⁻¹` of the C-level and the leading `(Ξ' ▷ a•)` of
  the box level cancel (`Iso.inv_hom_id`, after `whisker_exchange` brings them together). What does not cancel: (i) the leading `(Ξ' ▷ a•)_{I,I,I}` of the
  C-level at the unit triple, which meets the two prefix cells `unitSwapBotPreMirror` of the right side against `unitSwapTopPreMirror` of the left —
  `threeBlockSwapsResiduePrefixMirror_weak : (unitResidueTopPreMirror B).hom = (unitResidueBotPreMirror B).hom` (`unitResidueTopPreMirror =
  unitSwapTopPreMirror` followed by `(Ξ' ▷ a•)⁻¹_{I,I,I}`, `unitResidueBotPreMirror` the two `unitSwapBotPreMirror` pasted along `r_{I,I,I}`; the right
  side's leading `(Ξ' ▷ a•)_{I,I,I}` moved to the left is the `(Ξ' ▷ a•)⁻¹_{I,I,I}` of `unitResidueTopPreMirror`); (ii) the trailing `(Ξ' ▷ a•)⁻¹` of the
  box level at the box-target blocks `(R' ⊗ S, S' ⊗ P, P' ⊗ R)` (the residue's `(X' ⊗ Z, Z' ⊗ Y, Y' ⊗ X)` at `(X, X', Y, Y', Z, Z') = (R, R', P, P', S, S')`),
  the two strand cells `swapBotBlockMirror R R' P P' S S'`, `swapBotBlockMirror S S' R R' P P'` (with the rebracketing to the composite word) and the
  leading `(Ξ' ▷ a•)` of the E-level at the shifted blocks `(S ⊗ S', P ⊗ P', R ⊗ R')` — so the right side's strand level reads
  `(Ξ' ▷ a•)⁻¹(blocks) ▷ P ; swapsResidueBotMirror ; P ◁ (Ξ' ▷ a•)(E-blocks)`, and moving the two conjugates to the left gives `swapsResidueTopMirror`
  against `swapTopBlockMirror R R' P P' S S'` of the left — `threeBlockSwapsResidueMirror_weak : (swapsResidueTopMirror R R' P P' S S').hom =
  (swapsResidueBotMirror R R' P P' S S').hom`; (iii) the trailing `(Ξ' ▷ a•)⁻¹_{I,I,I}` of the E-level with the two suffix cells `unitSwapBotSufMirror`
  against `unitSwapTopSufMirror` — `threeBlockSwapsResidueSuffixMirror_weak : (unitResidueTopSufMirror B).hom = (unitResidueBotSufMirror B).hom`. These
  three equations are the instance (Σ°) of `lem_three_block_cyclic_shift_compat_weak` (its `lean.parts` module `Weak.ThreeBlockCanonical.SwapsResidue`,
  named sorries with routes (A)/(B) recorded there) — the only place in (C°) where more than naturality, interchange and the level identity is used.
* **C5° (assembly).** After C2°-C4° the right side is the left side's list — `unitSwapTopPreMirror`; the three inverted `stbsm_tgtNat`;
  `swapTopBlockMirror R R' P P' S S'`; `unitSwapTopSufMirror` — in the glue of C1°, equal as 2-cells `Φ°_3^{[1]} ⇒ Φ°_3^{[3]}` (the `Iso` calculus,
  `mathlib_category`). ∎

**Estimate (node).** 1-2 hand-days for the first side, 0.5-1 as the mirror of the lower row (C); plus its inputs `stbsm_level_weak` (open) and the (Σ°)
instance (named sorries). -/
theorem stbsm_intrinsic_compose_weak :
    (stbsm_swapTopIntrinsic dR dS dP M N Q).hom =
      (stbsm_swapBotIntrinsic dR dS dP M N Q).hom ≫ (stbsm_swapBotIntrinsic dS dP dR N Q M).hom := by
  rw [stbsm_swapTopIntrinsic_hom_eq, stbsm_swapBotIntrinsic_hom_eq dR dS dP M N Q,
    stbsm_swapBotIntrinsic_hom_eq dS dP dR N Q M, swapEnd2_comp,
    pairEnd3_passConsEnd, pairEnd3_passConsEnd, pairEnd3_passConsEnd, pairEnd3_passConsEnd, suffix_pair,
    pairPass3_botNat_inv, pairPass3_botNat_inv, pairPass3_swapBotBlockMirror, pairPass3_botNat_inv,
    passConsEnd_conj, passConsEnd_conj, passConsEnd_conj, passConsEnd_conj, prefix_pair, swapEnd2_conj]

end Cattrace.ShadowDatum
