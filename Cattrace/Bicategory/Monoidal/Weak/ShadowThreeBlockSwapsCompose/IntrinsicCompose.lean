import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.LevelIdentity
import Cattrace.Bicategory.PassPairKit

/-!
# (C) The intrinsic swaps compose: `T^{top}_1 = T^{bot}_1 ; T^{bot}_2` — WEAK

DAG node `lem_three_block_swaps_intrinsic_compose` (G4, hand DG's split of 2026-11-13 of the lower swaps-compose twin
`lem_shadow_three_block_swaps_compose_lower_weak`; the lower row (C) of COMPAT_WEAK_PARTS.md §4, whose upper counterpart is G1's
`lem_three_block_swaps_intrinsic_compose_upper`; CANONICAL_FORMS v3.4 §2.3, §3 second table, §4/§4.1, §14). The text of the landed
quasistrict `stbs_intrinsic_compose` (`Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1Compose`, l. 106-108) read over a
symmetric monoidal bicategory `B` in the FULLY WEAK sense of Stay's Definitions 6.3 and 6.10 as the paper recalls them
(`Cattrace.SymmetricMonoidalBicategoryWeak`, `coord/changes/weak_classes.md`; the human's decision of 2026-11-11, `SETUP.md`), every
constraint a genuine cell. The quasistrict proof is a cast commutation and is NOT generalized (the maintainer's ruling of 2026-11-12);
this lemma is stated anew with the weak proof of its node in the docstring of the theorem. The mirror, word for word (`stbsm_ ↦ stbs_`),
of G1's landed `Weak.ShadowThreeBlockSwapsComposeUpper.IntrinsicCompose`.

## Setting (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells`, the `ShadowDatum` section)

Lower data `dR, dS, dP : ShadowDatum .lower R, S, P` (duals `R', S', P'`, coevaluations `C'_R = dR.coev : I → R ⊗ R'`, evaluations
`E'_R = dR.ev : R' ⊗ R → I`; `def_shadow_functor_either_side` with `s = lower`), 1-cells `M : R ⟶ S`, `N : S ⟶ P`, `Q : P ⟶ R` (the data
`(A₁, A₂, A₃; f₁, f₂, f₃)` of `def_shadow_three_block_necklace_lower`). The fully opened necklaces `Φ_3^{[1]} = necklaceThree dR dS dP M N Q`,
`Φ_3^{[2]} = necklaceThree dS dP dR N Q M`, `Φ_3^{[3]} = necklaceThree dP dR dS Q M N : I ⟶ I`,
`Φ_3^{[1]} = L•_I ⊙ (U ⊗ L•_I) ⊙ (C'_P ⊗ (C'_S ⊗ C'_R)) ⊙ ((Q ⊗ 1_P) ⊗ ((N ⊗ 1_S) ⊗ (M ⊗ 1_R))) ⊙ P^{(3)}_{[1]} ⊙ (E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U ⊗ L_I) ⊙ L_I`
with `P^{(3)}_{[1]} = cyclicShiftThree R R' P P' S S'`, `P^{(3)}_{[2]} = cyclicShiftThree S S' R R' P P'`, `P^{(3)}_{[3]} = cyclicShiftThree P P' S S' R R'`.
The intrinsic swaps (`def_three_block_compat_cells`, moved from `G1Intrinsic` l. 93-170 under their exact names):

* `T^{top}_1 = stbs_swapTopIntrinsic dR dS dP M N Q : Φ_3^{[1]} ≅ Φ_3^{[3]}`, the list `unitSwapTopPre ; (stbs_tgtNat C'_S C'_R C'_P)⁻¹ ;
  (stbs_tgtNat (N ⊗ 1_S) (M ⊗ 1_R) (Q ⊗ 1_P))⁻¹ ; swapTopBlock R R' P P' S S' ; (stbs_tgtNat E'_P E'_S E'_R)⁻¹ ; unitSwapTopSuf` (the bottom
  block `P` carried to the top at once, over `S` and `R`: the `Ρ`-type word `threeBlockTgtA` at each level);
* `T^{bot}_1 = stbs_swapBotIntrinsic dR dS dP M N Q : Φ_3^{[1]} ≅ Φ_3^{[2]}`, the list `unitSwapBotPre ; (stbs_botNat C'_P C'_S C'_R)⁻¹ ;
  (stbs_botNat (Q ⊗ 1_P) (N ⊗ 1_S) (M ⊗ 1_R))⁻¹ ; swapBotBlock R R' P P' S S' ; (stbs_botNat E'_R E'_P E'_S)⁻¹ ; unitSwapBotSuf` (the top
  block `R` carried to the bottom: the word `stbs_botWord = b ⊙ a` at each level);
* `T^{bot}_2 = stbs_swapBotIntrinsic dS dP dR N Q M : Φ_3^{[2]} ≅ Φ_3^{[3]}`, the same at the rotated data (`C'_R, C'_P, C'_S`;
  `M ⊗ 1_R, Q ⊗ 1_P, N ⊗ 1_S`; `swapBotBlock S S' R R' P P'`; `E'_S, E'_R, E'_P`);

each cell whiskered by the rest of the necklace word and glued by the associators of `⊙` (`≪⊗≫`). The words (the LOWER words carry `a`,
CANONICAL_FORMS v3.2 §15.2 (a)): `stbs_botWord X Y Z = b_{Z,X⊗Y} ⊙ a_{X,Y,Z}` (the last block carried to the first place),
`threeBlockSrcA X Y Z = Λ ⊙ a` (two one-block words in a row), `threeBlockTgtA X Y Z = Ρ ⊙ a` (the top word),
`threeBlockXiIsoA X Y Z = Ξ ▷ a : threeBlockSrcA ≅ threeBlockTgtA` (`lem_three_block_braiding_modification`, one component of the syllepsis `ν`).

## The claim

`T^{top}_1 = T^{bot}_1 ; T^{bot}_2` as 2-cells `Φ_3^{[1]} ⇒ Φ_3^{[3]}` of `B(I, I)` (`stbs_intrinsic_compose_weak`): on the fully opened
three-block necklace, carrying the bottom block to the top at once equals carrying the top block to the bottom twice. The weak content:
the three levels are matched by the level identity `lem_three_block_swaps_level_identity` (`stbs_level_weak`; `Ξ ▷ a` at each level, hence
three components of `ν`), and what the `Ξ ▷ a` leave at the strand level and at the two unit ends is exactly the instance (Σ) of
`lem_three_block_cyclic_shift_compat_weak` (`threeBlockSwapsResidue_weak`, `threeBlockSwapsResiduePrefix_weak`,
`threeBlockSwapsResidueSuffix_weak` of `Weak.ThreeBlockCanonical.SwapsResidue`), the coherence residue of the hexagon axiom over weak `B`,
which the quasistrict proof discharged by cast commutation. This is the place where the SYMMETRY of `B` enters the hexagon axiom of
Proposition 6.11 (the blocks cross twice on one side and not on the other: the syllepsis `ν` inside `Ξ` and inside each `Θ`).

## Edge checks

* Types: `T^{bot}_1 : Φ_3^{[1]} ≅ Φ_3^{[2]}` and `T^{bot}_2 : Φ_3^{[2]} ≅ Φ_3^{[3]}` compose, and `T^{top}_1 : Φ_3^{[1]} ≅ Φ_3^{[3]}` has the same
  endpoints: both sides are 2-cells `necklaceThree dR dS dP M N Q ⟶ necklaceThree dP dR dS Q M N` (checked by the compile).
* `R = S = P` with `M = N = Q` is allowed (the rotated data coincide; the three necklaces are one 1-cell and the claim is an identity
  between two endo-2-cells of it, still not trivial); `M, N, Q` identities likewise.
* One-object strict case (a symmetric monoidal category as a bicategory with one 0-cell, every constraint an identity): every 1-cell is
  `𝟙`, every cell an identity, both sides `𝟙`.
* No cusp (`△`) occurs; the statement is natural in `M, N, Q` (every cell of the swaps is); the quasistrict `stbs_intrinsic_compose` has
  the same text over `[SymmetricMonoidalBicategory B]` (rule 5 keys by binders: two statements).
* The upper row (C°) (G1's `stbsm_intrinsic_compose_weak`) is the mirror word for word (`stbs_ ↦ stbsm_`, the same rotated second instance).

Conventions: composition diagrammatic (`f ≫ g` is `f ⊙ g`, `α ≫ β` is "`α` then `β`"); `α_`, `λ_`, `ρ_` the coherence isomorphisms of `B` for `⊙`;
`a = assoc`, `a• = assocInv` the associator of `⊗` and its adjoint inverse.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-! ### The regions as lemmas (stage 3, G4 hand IC, 2026-11-14)

The proof is the node's A1-A6 as the assembly of the involutivity proofs, through the public kit `Cattrace.Bicategory.PassPairKit`
(`lem_pass_pair_kit`): the three intrinsic swaps are swaps of a word through the necklace — a prefix cell inserting the word after
`L•_I ⊙ (U ⊗ L•_I)`, one square per letter, a suffix cell absorbing it — and the two bottom swaps paste level by level into the top swap.
The kit's shapes for this: `pairPass3`/`pairEnd3` (the letter order changes at every swap, `w → w' → w''`), `swapEnd2` (the two-letter
prefix), `passConsEnd`, and the conjugates `conj θ θ' q = (θ ▷ w) ; q ; (w'' ◁ θ'⁻¹)`, `conjEnd` by the change of word
`θ_{X,Y,Z} := r_{X,Y,Z} ≪≫ (Ξ ▷ a)_{X,Y,Z} : stbs_botWord Z X Y ⊙ stbs_botWord X Y Z ≅ threeBlockTgtA X Y Z`, which telescope
(`passConsEnd_conj`, `swapEnd2_conj`: A3's cancellation of the `Ξ ▷ a` between adjacent levels); the laws `pairEnd3_passConsEnd`,
`swapEnd2_comp` are A1's interchanges, one `whisker_exchange` each. This side's regions, private:

* `pairPass3_botNat_inv` (A2: the three levels at once, from `stbs_level_weak`, the level identity, PROVED);
* `pairPass3_swapBotBlock` (A4: the strand level, from `threeBlockSwapsResidue_weak`, the (Σ) instance — a named `sorry`, blocked on the
  human's decision (A)/(B), cited never derived; `swapBotSq` is the strand cell with the associator its right-nested source needs);
* `prefix_pair`, `suffix_pair` (A5: the two unit ends, from `threeBlockSwapsResiduePrefix_weak` / `…Suffix_weak`, named sorries, cited);
* `stbs_swapBotIntrinsic_hom_eq`, `stbs_swapTopIntrinsic_hom_eq` (A1: the `≪⊗≫` glue is coherence, `bicategory`);
* the theorem (A6): one `rw` chain. The upper row (C°) (`…SwapsComposeUpper.IntrinsicCompose`, G1) is the mirror word for word. -/

open PassPair

section Regions

/-- `θ_{X,Y,Z} := r_{X,Y,Z} ≪≫ (Ξ ▷ a)_{X,Y,Z} : stbs_botWord Z X Y ⊙ stbs_botWord X Y Z ≅ threeBlockTgtA X Y Z`: the two bottom words
rebracketed to `Λ ⊙ a` and carried to the top word by the modification `Ξ` (one component of `ν`). -/
private def θ (X Y Z : B) : stbs_botWord Z X Y ≫ stbs_botWord X Y Z ≅ threeBlockTgtA X Y Z :=
  stbs_srcWord_rebracket X Y Z ≪≫ threeBlockXiIsoA X Y Z

/-- A2, the three levels at once: the level pair of the two inverted one-block cells is the inverted top cell conjugated by `θ`
(`stbs_level_weak`, `lem_three_block_swaps_level_identity`, read with `r` moved to the other side). -/
private theorem pairPass3_botNat_inv {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    pairPass3 (stbs_botNat f g h).inv (stbs_botNat h f g).inv =
      conj (θ X Y Z) (θ X' Y' Z') (stbs_tgtNat g h f).inv := by
  calc pairPass3 (stbs_botNat f g h).inv (stbs_botNat h f g).inv
      = (stbs_srcWord_rebracket X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫
          ((stbs_srcWord_rebracket X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫
            (Bicategory.associator (stbs_botWord Z X Y) (stbs_botWord X Y Z) (f ⊗ₘ (g ⊗ₘ h))).hom ≫
            stbs_botWord Z X Y ◁ (stbs_botNat f g h).inv ≫
            (Bicategory.associator (stbs_botWord Z X Y) (h ⊗ₘ (f ⊗ₘ g)) (stbs_botWord X' Y' Z')).inv ≫
            (stbs_botNat h f g).inv ▷ stbs_botWord X' Y' Z' ≫
            (Bicategory.associator (g ⊗ₘ (h ⊗ₘ f)) (stbs_botWord Z' X' Y') (stbs_botWord X' Y' Z')).hom ≫
            (g ⊗ₘ (h ⊗ₘ f)) ◁ (stbs_srcWord_rebracket X' Y' Z').hom) ≫
          (g ⊗ₘ (h ⊗ₘ f)) ◁ (stbs_srcWord_rebracket X' Y' Z').inv := by
        dsimp only [pairPass3]
        simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
    _ = (stbs_srcWord_rebracket X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫
          ((threeBlockXiIsoA X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫ (stbs_tgtNat g h f).inv ≫
            (g ⊗ₘ (h ⊗ₘ f)) ◁ (threeBlockXiIsoA X' Y' Z').inv) ≫
          (g ⊗ₘ (h ⊗ₘ f)) ◁ (stbs_srcWord_rebracket X' Y' Z').inv := by
        rw [stbs_level_weak f g h]
    _ = conj (θ X Y Z) (θ X' Y' Z') (stbs_tgtNat g h f).inv := by
        dsimp only [conj, θ]
        simp only [Iso.trans_hom, Iso.trans_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- The strand square of a bottom swap in the shape of a square at the letter `P^{(3)}_{[1]}`: `swapBotBlock` is declared with its
source word right-nested (`b ⊙ (a ⊙ P)`), so an associator of `⊙` brings it to `stbs_botWord(blocks) ⊙ P`. -/
private def swapBotSq (X X' Y Y' Z Z' : B) :
    stbs_botWord (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ cyclicShiftThree X X' Y Y' Z Z' ⟶
      cyclicShiftThree Z Z' X X' Y Y' ≫ stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) :=
  (α_ (braid (Z ⊗ X') ((X ⊗ Y') ⊗ (Y ⊗ Z'))) (assoc (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) (cyclicShiftThree X X' Y Y' Z Z')).hom ≫
    (swapBotBlock X X' Y Y' Z Z').hom

/-- A4, the strand level: the pair of the two bottom strand cells is the top strand cell conjugated by `θ` at the block triples —
`threeBlockSwapsResidue_weak`, the instance (Σ) of `lem_three_block_cyclic_shift_compat_weak` (a named `sorry`, blocked on the
human's decision; cited, not derived), read through the definitions of `swapsResidueTop`/`swapsResidueBot`. -/
private theorem pairPass3_swapBotBlock (X X' Y Y' Z Z' : B) :
    pairPass3 (swapBotSq X X' Y Y' Z Z') (swapBotSq Z Z' X X' Y Y') =
      conj (θ (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) (θ (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) (swapTopBlock X X' Y Y' Z Z').hom := by
  calc pairPass3 (swapBotSq X X' Y Y' Z Z') (swapBotSq Z Z' X X' Y Y')
      = (stbs_srcWord_rebracket (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')).hom ▷ cyclicShiftThree X X' Y Y' Z Z' ≫
          (swapsResidueBot X X' Y Y' Z Z').hom ≫
          cyclicShiftThree Y Y' Z Z' X X' ◁ (stbs_srcWord_rebracket (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).inv := by
        dsimp only [pairPass3, swapBotSq, swapsResidueBot, stbs_srcWord_rebracket]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv]
        bicategory
    _ = conj (θ (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')) (θ (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) (swapTopBlock X X' Y Y' Z Z').hom := by
        rw [← threeBlockSwapsResidue_weak]
        dsimp only [conj, θ, swapsResidueTop]
        simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, comp_whiskerRight,
          whiskerLeft_comp, Category.assoc]

/-- A5, the prefix: the two bottom prefix cells compose to the top prefix cell followed by `θ⁻¹_{I,I,I}`
(`threeBlockSwapsResiduePrefix_weak`, the (Σ) instance at the unit triple, through `unitResidueTopPre`/`unitResidueBotPre`). -/
private theorem prefix_pair :
    (unitSwapBotPre B).hom ≫
        (α_ (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
          (stbs_botWord (unitObj B) (unitObj B) (unitObj B))).inv ≫
        (unitSwapBotPre B).hom ▷ stbs_botWord (unitObj B) (unitObj B) (unitObj B) ≫
        (α_ (lunitInv (unitObj B))
          ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ stbs_botWord (unitObj B) (unitObj B) (unitObj B))
          (stbs_botWord (unitObj B) (unitObj B) (unitObj B))).hom ≫
        lunitInv (unitObj B) ◁ (α_ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
          (stbs_botWord (unitObj B) (unitObj B) (unitObj B)) (stbs_botWord (unitObj B) (unitObj B) (unitObj B))).hom =
      (unitSwapTopPre B).hom ≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (θ (unitObj B) (unitObj B) (unitObj B)).inv) := by
  calc _ = (unitResidueBotPre B).hom ≫
          lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
            (stbs_srcWord_rebracket (unitObj B) (unitObj B) (unitObj B)).inv) := by
        dsimp only [unitResidueBotPre, stbs_srcWord_rebracket]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom,
          whiskerRightIso_hom, whiskerLeftIso_inv]
        bicategory
    _ = _ := by
        rw [← threeBlockSwapsResiduePrefix_weak]
        dsimp only [unitResidueTopPre, θ]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerLeft_comp, Category.assoc]
        bicategory

/-- A5, the suffix: the two bottom suffix cells paste to `θ_{I,I,I}` followed by the top suffix cell
(`threeBlockSwapsResidueSuffix_weak`, the (Σ) instance at the unit triple, through `unitResidueTopSuf`/`unitResidueBotSuf`). -/
private theorem suffix_pair :
    pairEnd3
        ((α_ (braid (unitObj B) (unitObj B ⊗ unitObj B)) (assoc (unitObj B) (unitObj B) (unitObj B))
          ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))).hom ≫ (unitSwapBotSuf B).hom)
        ((α_ (braid (unitObj B) (unitObj B ⊗ unitObj B)) (assoc (unitObj B) (unitObj B) (unitObj B))
          ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))).hom ≫ (unitSwapBotSuf B).hom) =
      conjEnd (θ (unitObj B) (unitObj B) (unitObj B)) (unitSwapTopSuf B).hom := by
  calc _ = (stbs_srcWord_rebracket (unitObj B) (unitObj B) (unitObj B)).hom ▷
            ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ≫ (unitResidueBotSuf B).hom := by
        dsimp only [pairEnd3, unitResidueBotSuf, stbs_srcWord_rebracket]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
          whiskerLeftIso_hom]
        bicategory
    _ = _ := by
        rw [← threeBlockSwapsResidueSuffix_weak]
        dsimp only [unitResidueTopSuf, conjEnd, θ]
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom,
          comp_whiskerRight, Category.assoc]
        bicategory

/-- A1, the bottom swap as a swap shape: insert `stbs_botWord I I I` after the prefix, pass it by the four squares, absorb it. -/
private theorem stbs_swapBotIntrinsic_hom_eq :
    (stbs_swapBotIntrinsic dR dS dP M N Q).hom =
      swapEnd2 (unitSwapBotPre B).hom
        (passConsEnd (stbs_botNat dP.coev dS.coev dR.coev).inv
          (passConsEnd (stbs_botNat (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).inv
            (passConsEnd (swapBotSq R dR.dual P dP.dual S dS.dual)
              (passConsEnd (stbs_botNat dR.ev dP.ev dS.ev).inv
                ((α_ (braid (unitObj B) (unitObj B ⊗ unitObj B)) (assoc (unitObj B) (unitObj B) (unitObj B))
                  ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))).hom ≫
                  (unitSwapBotSuf B).hom))))) := by
  simp only [stbs_swapBotIntrinsic, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, swapEnd2, passConsEnd, swapBotSq]
  bicategory

/-- A1, the top swap as a swap shape: insert `threeBlockTgtA I I I` after the prefix, pass it by the four squares, absorb it. -/
private theorem stbs_swapTopIntrinsic_hom_eq :
    (stbs_swapTopIntrinsic dR dS dP M N Q).hom =
      swapEnd2 (unitSwapTopPre B).hom
        (passConsEnd (stbs_tgtNat dS.coev dR.coev dP.coev).inv
          (passConsEnd (stbs_tgtNat (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)).inv
            (passConsEnd (swapTopBlock R dR.dual P dP.dual S dS.dual).hom
              (passConsEnd (stbs_tgtNat dP.ev dS.ev dR.ev).inv (unitSwapTopSuf B).hom)))) := by
  simp only [stbs_swapTopIntrinsic, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, swapEnd2, passConsEnd]
  bicategory

end Regions

/-- **(C) The intrinsic swaps compose, weak** (DAG node `lem_three_block_swaps_intrinsic_compose`): `T^{top}_1 = T^{bot}_1 ; T^{bot}_2`,
i.e. `(stbs_swapTopIntrinsic dR dS dP M N Q).hom = (stbs_swapBotIntrinsic dR dS dP M N Q).hom ≫ (stbs_swapBotIntrinsic dS dP dR N Q M).hom`
as 2-cells `Φ_3^{[1]} ⇒ Φ_3^{[3]}` of `B(I, I)`. The text of the quasistrict `stbs_intrinsic_compose` (`…SwapsCompose.G1Compose` l. 106-108)
over `[SymmetricMonoidalBicategoryWeak B]`.

**Source.** No document states it: Campbell–Ponto, proof of Proposition 6.11, Figure `fig:shadow_isomorphism_assoc` (`iterated_traces.tex`
line 1111, "all regions commute by the naturality of the monoidal symmetry map and the unit maps"); the lemma is the agent's — steps S3,
S5-S8 of `lem_shadow_three_block_swaps_compose_lower_weak` read on the intrinsic swaps (G3's first plan of 2026-10-25, re-pointed to the
weak ids 2026-11-12; G4 hand DG, 2026-11-13); the quasistrict proof (`G1Compose` l. 106-137: the strand and unit cells erased to `eqToHom`,
the generic `stbs_core`, `stbs_level` with `eqToHom`, citing no residue theorem) is a cast commutation and does not carry over.

**Proof (the node's steps A1-A6).**

* **A1 (both sides as lists; pairing the levels).** Unfold the `≪⊗≫` glue of the three intrinsic swaps (`bicategoricalIsoComp`: over weak
  `B` the associators and unitors of `⊙`, genuine but coherent, `mathlib_bicategory_coherence`) into the cell lists above, each cell
  whiskered on the left by the necklace prefix up to its level and on the right by the suffix from its level. LEFT: the six cells of
  `T^{top}_1`. RIGHT: the six of `T^{bot}_1`, then the six of `T^{bot}_2` acting on the letters of `Φ_3^{[2]}`. By `whisker_exchange`
  (`mathlib_whisker_exchange`) each factor of `T^{bot}_2` commutes upward past the factors of `T^{bot}_1` that act on OTHER levels (disjoint
  factors of the 1-cell word), until it meets `T^{bot}_1`'s factor of its own level: the right side becomes `(Pre^{bot}_1 ; Pre^{bot}_2) ;
  (C^{bot}_1 ; C^{bot}_2) ; (Box^{bot}_1 ; Box^{bot}_2) ; (swapBotBlock₁ ; swapBotBlock₂) ; (E^{bot}_1 ; E^{bot}_2) ; (Suf^{bot}_1 ; Suf^{bot}_2)`,
  the `⊙`-coherence cells re-glued. (Quasistrictly this sorting was `stbs_core` on erased atoms; weakly the junction words between
  consecutive levels are the right-nested words of `Φ_3` with the swap words `b ⊙ a` inserted, and the moves are literal `whisker_exchange`
  instances.)
* **A2 (the level identity at the three levels).** By `lem_three_block_swaps_level_identity` in its inverted form (`stbs_level_weak`,
  `…SwapsCompose.LevelIdentity`: the pasting of the two inverted bottom cells along the rebracketing `r = stbs_srcWord_rebracket` equals
  `(Ξ ▷ a)_{src} ▷ _ ≫ (stbs_tgtNat g h f).inv ≫ _ ◁ (Ξ ▷ a)⁻¹_{tgt}`; `stbs_tgtNat_inv` of `CompatCells` read backwards) at the C-level with
  `(f, g, h) = (C'_P, C'_S, C'_R)`, sources `(I, I, I)`, targets `(P ⊗ P', S ⊗ S', R ⊗ R')`: `C^{bot}_1 ; C^{bot}_2 = (stbs_botNat C'_P C'_S C'_R)⁻¹ ;
  (stbs_botNat C'_R C'_P C'_S)⁻¹` (whiskered, with `r`) `= Ξ_A(I,I,I) ▷ … ; (stbs_tgtNat C'_S C'_R C'_P)⁻¹ ; … ◁ Ξ_A(P⊗P', S⊗S', R⊗R')⁻¹ =
  Ξ_A(I,I,I) ▷ … ; C^{top} ; … ◁ Ξ_A(P⊗P', S⊗S', R⊗R')⁻¹`; at the box level with `(Q ⊗ 1_P, N ⊗ 1_S, M ⊗ 1_R)`, sources `(P ⊗ P', S ⊗ S', R ⊗ R')`,
  targets the blocks `(R ⊗ P', P ⊗ S', S ⊗ R')`: `Box^{bot}_1 ; Box^{bot}_2 = Ξ_A(P⊗P', S⊗S', R⊗R') ▷ … ; Box^{top} ; … ◁ Ξ_A(blocks)⁻¹`; at the
  E-level with `(E'_R, E'_P, E'_S)`, sources the E-blocks `(R' ⊗ R, P' ⊗ P, S' ⊗ S)`, targets `(I, I, I)`: `E^{bot}_1 ; E^{bot}_2 = Ξ_A(E-blocks) ▷ … ;
  E^{top} ; … ◁ Ξ_A(I,I,I)⁻¹` (`Ξ_A = threeBlockXiIsoA = Ξ ▷ a`; the letter orders are `G1Intrinsic`'s, REVIEW A2). This is where the
  syllepsis enters, three times: each `Ξ` carries one component of `ν` (`lem_three_block_braiding_modification`, cell (x5)).
* **A3 (cancellation between consecutive levels).** The `Ξ_A(P⊗P', S⊗S', R⊗R')⁻¹` left after the C-level and the `Ξ_A(P⊗P', S⊗S', R⊗R')` in
  front of the box level act on the same factor of the word (the strand triple after the coevaluations, nothing between them but the
  junction word) and cancel: `Iso.inv_hom_id` (`mathlib_category`), after `whisker_exchange` has brought them together. What remains:
  `Ξ_A(I,I,I)` at the prefix end, `Ξ_A(blocks)⁻¹` after the boxes, `Ξ_A(E-blocks)` before the evaluations, `Ξ_A(I,I,I)⁻¹` at the suffix end —
  the four `Ξ`-insertions of the twin's S5-S6.
* **A4 (the strand level: the (Σ) residue).** The two swap blocks paste along the common shift `P^{(3)}_{[2]} = cyclicShiftThree S S' R R' P P'`
  of `Φ_3^{[2]}` to `swapsResidueBot R R' P P' S S'` (its definition, `CompatCells`: `Iso.refl ≪⊗≫ (b ⊙ a) ◁ swapBotBlock R R' P P' S S' ≪⊗≫
  swapBotBlock S S' R R' P P' ▷ (b ⊙ a) ≪⊗≫ Iso.refl`, between `threeBlockSrcA(blocks) ⊙ P^{(3)}_{[1]}` and `P^{(3)}_{[3]} ⊙ threeBlockSrcA(E-blocks)`,
  with `r` relating `(b ⊙ a) ⊙ (b ⊙ a)` to `threeBlockSrcA`). The instance (Σ) of `lem_three_block_cyclic_shift_compat_weak`,
  `threeBlockSwapsResidue_weak : (swapsResidueTop R R' P P' S S').hom = (swapsResidueBot R R' P P' S S').hom` (`SwapsResidue`; the pure binder
  restatement of `threeBlockSwapsResidue`), with `swapsResidueTop = Ξ_A(blocks) ▷ P^{(3)}_{[1]} ≪≫ swapTopBlock R R' P P' S S' ≪≫ P^{(3)}_{[3]} ◁
  Ξ_A(E-blocks)⁻¹`, gives `Ξ_A(blocks)⁻¹ ▷ P^{(3)}_{[1]} ; swapsResidueBot ; P^{(3)}_{[3]} ◁ Ξ_A(E-blocks) = swapTopBlock R R' P P' S S'` (iso
  calculus, `mathlib_category`). So the strand level of the right side, with the `Ξ_A(blocks)⁻¹` and `Ξ_A(E-blocks)` left by A3, is
  `swapTopBlock` — the strand factor of `T^{top}_1`. This is the twin's step S7 (the strand-level residue), cited as a theorem instead of
  discharged by casts.
* **A5 (the unit ends).** At the prefix, the two bottom prefix cells `Pre^{bot}_1 ; Pre^{bot}_2` (`unitSwapBotPre` twice, on the prefix word
  `L•_I ⊙ (U_I ⊗ L•_I)` and the unit letters) together with the `Ξ_A(I,I,I)` left by A3 are the two sides of the instance
  `threeBlockSwapsResiduePrefix_weak : (unitResidueTopPre B).hom = (unitResidueBotPre B).hom` of `lem_three_block_cyclic_shift_compat_weak`
  (`unitResidueTopPre = unitSwapTopPre` followed by `Ξ_A(I,I,I)⁻¹`, `unitResidueBotPre` the two bottom prefix cells pasted), so they equal
  `Pre^{top} = unitSwapTopPre`; at the suffix likewise `threeBlockSwapsResidueSuffix_weak : (unitResidueTopSuf B).hom = (unitResidueBotSuf B).hom`
  turns `Suf^{bot}_1 ; Suf^{bot}_2` with the `Ξ_A(I,I,I)⁻¹` of A3 into `Suf^{top} = unitSwapTopSuf`. The unit cells inside are those of
  `lem_braiding_unit` (`braidUnitLunitInvIso`, `braidUnitLunitIso`) with the unitors of `⊗` at `I` and `lunitInvUnitSplit` / `lunitUnitMerge`
  (`lem_unit_equivalences_agree`); quasistrictly `stbs_botWord_unit` and `stbs_tgtA_unit` (the words at `I` equal `𝟙` as 1-cells,
  `Bicategory.Strict`) did this work.
* **A6 (assembly).** After A2-A5 the right side is `Pre^{top} ; C^{top} ; Box^{top} ; swapTopBlock R R' P P' S S' ; E^{top} ; Suf^{top}`, each
  factor whiskered into its place — the definition of `stbs_swapTopIntrinsic dR dS dP M N Q` up to the `⊙`-coherence cells of `≪⊗≫`
  (`mathlib_bicategory_coherence`). Nothing depends on `j`; the twin uses the instance at `(dR, dS, dP; M, N, Q)`. ∎

The three equations of A4-A5 are the instance (Σ) of `lem_three_block_cyclic_shift_compat_weak` (its `lean.parts` module
`Weak.ThreeBlockCanonical.SwapsResidue`, named sorries with routes (A)/(B) recorded there; BLOCKED on the human's decision (A)/(B) in
`coord/HUMAN.md`) — the only place in (C) where more than naturality, interchange and the level identity is used; nothing of route (B) is
written here.

**Estimate (node).** 0.5-1 hand-day ((C) together with the level identity 1-2 hd, REVIEW.md §e.2); the `≪⊗≫`-glued necklace words
(six-factor isos on a 9-letter word) are the compile-time risk (the quasistrict proof hit the 200 s wall on kabstract and went through a
generic core on variables; if that is needed again, the core is stated on variables over the weak class in a part module). -/
theorem stbs_intrinsic_compose_weak :
    (stbs_swapTopIntrinsic dR dS dP M N Q).hom =
      (stbs_swapBotIntrinsic dR dS dP M N Q).hom ≫ (stbs_swapBotIntrinsic dS dP dR N Q M).hom := by
  rw [stbs_swapTopIntrinsic_hom_eq, stbs_swapBotIntrinsic_hom_eq dR dS dP M N Q,
    stbs_swapBotIntrinsic_hom_eq dS dP dR N Q M, swapEnd2_comp,
    pairEnd3_passConsEnd, pairEnd3_passConsEnd, pairEnd3_passConsEnd, pairEnd3_passConsEnd, suffix_pair,
    pairPass3_botNat_inv, pairPass3_botNat_inv, pairPass3_swapBotBlock, pairPass3_botNat_inv,
    passConsEnd_conj, passConsEnd_conj, passConsEnd_conj, passConsEnd_conj, prefix_pair, swapEnd2_conj]

end Cattrace.ShadowDatum
