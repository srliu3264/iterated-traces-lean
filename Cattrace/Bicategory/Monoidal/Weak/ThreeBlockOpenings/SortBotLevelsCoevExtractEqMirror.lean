import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPextExtractMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst

/-!
# `coevExtractMirror` is `pextMirror` at the composite prefix (brick (A°) of G1°, assembled)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su), step (A°): the mirror, under the design's dictionary (CANONICAL_FORMS.md
v3.4, md5 aab8048c, §5), of lv's `SortBotLevelsCoevExtractEq` (aa1fc53b), generated from the landed text by
`gen/gen_lv.py`. `kappaMirror`'s coevaluation extraction `coevExtractMirror cR cS M` (k2°–k8° at `M`) equals the prefix extraction
`pextMirror (cR ⊙ (1 ⊗ M)) cS` followed by the bookkeeping (the tensorator splitting `(cR ⊙ (1 ⊗ M)) ⊗ U_{S'⊗S}`, the merge `unitBlockMerge cR cS`).
The interchange cell of the mirror is `(blockInterchange Φ C).symm`, so the composite law it needs is the inverse form of the FIRST-argument law
`blockInterchange_comp_hom` (`BlockInterchangeCompFirst`), derived here as `blockInterchange_comp_left_inv`. The prose of the declaration
docstrings is lv's read through the name dictionary.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section CompLeftInv

variable {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y')

/-- The inverse form of `blockInterchange_comp_hom`: `(blockInterchange (u ⊙ v) G).inv` as the pasting of the inverse cells at `u` and at `v`
with the tensorators `tensorRightComp u v` between. -/
theorem blockInterchange_comp_left_inv :
    (blockInterchange (u ≫ v) G).inv =
      (tensorRightComp u v Y).inv ▷ (𝟙 X'' ⊗ₘ G) ≫ (α_ _ _ _).hom ≫
        (u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).inv ≫ (α_ _ _ _).inv ≫
        (blockInterchange u G).inv ▷ (v ⊗ₘ 𝟙 Y') ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ G) ◁ (tensorRightComp u v Y').hom := by
  rw [← cancel_epi (blockInterchange (u ≫ v) G).hom, Iso.hom_inv_id, blockInterchange_comp_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_inv_hom]

end CompLeftInv

section Comp

variable {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Mirror of `lunitInvNaturalityWeak_comp` (`SortBotLevelsCoevExtractEq`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `runitInvNat_comp_hom` solved for the two naturality cells: `L•`-nat at `g` under `f`, then `L•`-nat at `f` before `U ⊗ g`, equals
`L•`-nat at `f ⊙ g` followed by the inverse tensorator `tensorLeftComp I f g` (in `runitInvNaturalityWeak`'s seam-free form). -/
theorem runitInvNaturalityWeak_comp :
    f ◁ (runitInvNaturalityWeak g).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak f).hom ▷ (g ⊗ₘ 𝟙 (unitObj B)) =
      (α_ f g (runitInv Z)).inv ≫ (runitInvNaturalityWeak (f ≫ g)).hom ≫ runitInv X ◁ (tensorRightComp f g (unitObj B)).inv ≫ (α_ _ _ _).inv := by
  rw [show (runitInvNaturalityWeak (f ≫ g)).hom = (α_ f g (runitInv Z)).hom ≫ f ◁ (runitInvNaturalityWeak g).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak f).hom ▷ (g ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫ runitInv X ◁ (tensorRightComp f g (unitObj B)).hom from runitInvNat_comp_hom f g]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]

end Comp

section Extract

variable {R R' S S' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (M : R ⟶ S)

/-- Mirror of `coevExtract_hom` (`SortBotLevelsCoevExtractEq`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The hom form of `coevExtractMirror`, with the seven cells and the associators of `⊙` written out. -/
theorem coevExtractMirror_hom :
    (coevExtractMirror cR cS M).hom =
      cR ◁ (α_ _ _ _).inv ≫ cR ◁ ((k2MirrorGen R' M).hom ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ≫ cR ◁ (α_ _ _ _).hom ≫ cR ◁ ((𝟙 R' ⊗ₘ runitInv R) ◁ (k3MirrorGen R' cS M).hom) ≫ cR ◁ ((runitInvTensor R' R).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ≫ cR ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak cR).hom ▷ (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ _ _ _).inv) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen R' R cS).hom ▷ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ _ _ _).hom) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).inv ≫ runitInv (unitObj B) ◁ ((blockUnitMerge cR cS).hom ▷ (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ cS) ◁ (k8MirrorGen R' M (S' ⊗ S)).hom) := by
  simp only [coevExtractMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- Mirror of `coevExtract_hom_normal` (`SortBotLevelsCoevExtractEq`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The normal form shared by `coevExtractMirror cR cS M` and `pextMirror (cR ⊙ (1 ⊗ M)) cS ⊙ bookkeeping`: `runitInvTensor S R'` under `1 ⊗ M`,
`L•`-nat at the composite prefix, the inverse tensorator `tensorLeftComp I cR (1 ⊗ M)`, `k16Gen cS S R'`, the interchange of `cS` with
`1 ⊗ M`, and `unitBlockMerge cS cR`. -/
theorem coevExtractMirror_hom_normal :
    (coevExtractMirror cR cS M).hom =
      cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((𝟙 R' ⊗ₘ M) ◁ (runitInvTensor R' S).hom) ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ (runitInvNaturalityWeak (cR ≫ (𝟙 R' ⊗ₘ M))).hom ▷ (assoc R' S (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ runitInv (unitObj B) ◁ ((tensorRightComp cR (𝟙 R' ⊗ₘ M) (unitObj B)).inv ▷ (assoc R' S (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)))) ⊗≫ runitInv (unitObj B) ◁ (((cR ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (unitObj B))) ◁ (k16Gen R' S cS).hom) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) cS).inv ▷ assoc R' S (S' ⊗ S))) ⊗≫ runitInv (unitObj B) ◁ ((blockUnitMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) := by
  -- (A1) in the seam-free form
  have hA1 : (k2MirrorGen R' M).hom ≫ (runitInvTensor R' R).hom ▷ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B))) = (𝟙 R' ⊗ₘ M) ◁ (runitInvTensor R' S).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (𝟙 R' ⊗ₘ M)).hom ▷ assoc R' S (unitObj B) ≫ (α_ _ _ _).hom ≫ runitInv (R' ⊗ R) ◁ (k8MirrorGen R' M (unitObj B)).inv ≫ (α_ _ _ _).inv :=
      runitInvTensor_natural_right M R'
  rw [coevExtractMirror_hom]
  calc _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ ((k2MirrorGen R' M).hom ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ≫ cR ◁ (α_ _ _ _).hom ≫ cR ◁ ((𝟙 R' ⊗ₘ runitInv R) ◁ (k3MirrorGen R' cS M).hom ≫ (runitInvTensor R' R).hom ▷ ((𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ≫ cR ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak cR).hom ▷ (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ _ _ _).inv) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen R' R cS).hom ▷ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ _ _ _).hom) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).inv ≫ runitInv (unitObj B) ◁ ((blockUnitMerge cR cS).hom ▷ (assoc R' R (S' ⊗ S) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) ≫ (cR ⊗ₘ cS) ◁ (k8MirrorGen R' M (S' ⊗ S)).hom) := by
        simp only [whiskerLeft_comp, Category.assoc]
    -- the two exchanges of cells on disjoint factors: k3Gen past `lunitInvTensor R R'`, `unitBlockMerge` past k8Gen
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ ((k2MirrorGen R' M).hom ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ≫ cR ◁ (α_ _ _ _).hom ≫ cR ◁ ((runitInvTensor R' R).hom ▷ ((𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ≫ (runitInv (R' ⊗ R) ≫ assoc R' R (unitObj B)) ◁ (k3MirrorGen R' cS M).hom) ≫ cR ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak cR).hom ▷ (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S)))) ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ _ _ _).inv) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen R' R cS).hom ▷ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ (α_ _ _ _).hom) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).inv ≫ runitInv (unitObj B) ◁ (((cR ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ cS)) ◁ (k8MirrorGen R' M (S' ⊗ S)).hom ≫ (blockUnitMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) := by
        rw [whisker_exchange (runitInvTensor R' R).hom (k3MirrorGen R' cS M).hom, ← whisker_exchange (blockUnitMerge cR cS).hom (k8MirrorGen R' M (S' ⊗ S)).hom]
    -- regroup: (A1)'s pair, and `L•`-nat at `cR` behind k3Gen
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((k2MirrorGen R' M).hom ≫ (runitInvTensor R' R).hom ▷ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ ((cR ≫ runitInv (R' ⊗ R)) ◁ (assoc R' R (unitObj B) ◁ (k3MirrorGen R' cS M).hom) ≫ (runitInvNaturalityWeak cR).hom ▷ (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ cS)) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen R' R cS).hom ▷ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ⊗≫ runitInv (unitObj B) ◁ (((cR ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ cS)) ◁ (k8MirrorGen R' M (S' ⊗ S)).hom ≫ (blockUnitMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) := by
        bicategory
    -- (A1), and `L•`-nat at `cR` past k3Gen
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((𝟙 R' ⊗ₘ M) ◁ (runitInvTensor R' S).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (𝟙 R' ⊗ₘ M)).hom ▷ assoc R' S (unitObj B) ≫ (α_ _ _ _).hom ≫ runitInv (R' ⊗ R) ◁ (k8MirrorGen R' M (unitObj B)).inv ≫ (α_ _ _ _).inv) ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ ((runitInvNaturalityWeak cR).hom ▷ (assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ≫ (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (assoc R' R (unitObj B) ◁ (k3MirrorGen R' cS M).hom)) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen R' R cS).hom ▷ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ⊗≫ runitInv (unitObj B) ◁ (((cR ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ cS)) ◁ (k8MirrorGen R' M (S' ⊗ S)).hom ≫ (blockUnitMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) := by
        rw [hA1, whisker_exchange (runitInvNaturalityWeak cR).hom (assoc R' R (unitObj B) ◁ (k3MirrorGen R' cS M).hom)]
    -- regroup: `L•`-nat at `cR` behind `(k8Gen I M R')⁻¹`
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((𝟙 R' ⊗ₘ M) ◁ (runitInvTensor R' S).hom) ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ cR ◁ (((runitInvNaturalityWeak (𝟙 R' ⊗ₘ M)).hom ▷ assoc R' S (unitObj B)) ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ ((cR ≫ runitInv (R' ⊗ R)) ◁ ((k8MirrorGen R' M (unitObj B)).inv ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ≫ (runitInvNaturalityWeak cR).hom ▷ ((assoc R' R (unitObj B) ≫ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B)))) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)))) ⊗≫ (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (assoc R' R (unitObj B) ◁ (k3MirrorGen R' cS M).hom) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen R' R cS).hom ▷ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ⊗≫ runitInv (unitObj B) ◁ (((cR ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ cS)) ◁ (k8MirrorGen R' M (S' ⊗ S)).hom ≫ (blockUnitMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) := by
        bicategory
    -- the exchange, then regroup the two `L•`-naturalities
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((𝟙 R' ⊗ₘ M) ◁ (runitInvTensor R' S).hom) ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ ((cR ◁ (runitInvNaturalityWeak (𝟙 R' ⊗ₘ M)).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak cR).hom ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (unitObj B))) ▷ (assoc R' S (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)))) ⊗≫ (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((k8MirrorGen R' M (unitObj B)).inv ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (assoc R' R (unitObj B) ◁ (k3MirrorGen R' cS M).hom) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen R' R cS).hom ▷ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))))) ⊗≫ runitInv (unitObj B) ◁ (((cR ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ cS)) ◁ (k8MirrorGen R' M (S' ⊗ S)).hom ≫ (blockUnitMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) := by
        rw [whisker_exchange (runitInvNaturalityWeak cR).hom ((k8MirrorGen R' M (unitObj B)).inv ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)))]
        bicategory
    -- the two `L•`-naturalities merge; regroup the three `a•`-cells into (A2)'s left side
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((𝟙 R' ⊗ₘ M) ◁ (runitInvTensor R' S).hom) ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ (runitInvNaturalityWeak (cR ≫ (𝟙 R' ⊗ₘ M))).hom ▷ (assoc R' S (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ runitInv (unitObj B) ◁ ((tensorRightComp cR (𝟙 R' ⊗ₘ M) (unitObj B)).inv ▷ (assoc R' S (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)))) ⊗≫ (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((k8MirrorGen R' M (unitObj B)).inv ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)) ≫ (α_ _ _ _).hom ≫ (assoc R' R (unitObj B) ◁ (k3MirrorGen R' cS M).hom ≫ (α_ _ _ _).inv ≫ (k16Gen R' R cS).hom ▷ (𝟙 R' ⊗ₘ (M ⊗ₘ 𝟙 (S' ⊗ S))) ≫ (α_ _ _ _).hom ≫ (𝟙 (R' ⊗ R) ⊗ₘ cS) ◁ (k8MirrorGen R' M (S' ⊗ S)).hom)) ⊗≫ runitInv (unitObj B) ◁ ((blockUnitMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) := by
        rw [runitInvNaturalityWeak_comp cR (𝟙 R' ⊗ₘ M)]
        bicategory
    -- (A2); `k8Gen I M R'` cancels
    _ = _ := by
        rw [assocNat_pass_interchange cS M]
        simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
        bicategory

/-- Mirror of `pext_bookkeeping_hom_normal` (`SortBotLevelsCoevExtractEq`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pextMirror (cR ⊙ (1 ⊗ M)) cS` followed by the bookkeeping (the inverse tensorator splitting `U ⊗ (cR ⊙ (1 ⊗ M))`, then `blockUnitMerge cS cR`)
has the same normal form: the interchange of `cS` with the composite prefix splits along it (`blockInterchange_comp_left_inv`), the two
tensorators `tensorLeftComp (S ⊗ S') cR (1 ⊗ M)` cancel, `blockInterchange cS cR ⊙ blockUnitMerge cS cR = unitBlockMerge cS cR`, and
`k16Gen cS S R'` passes the tensorator `tensorLeftComp I cR (1 ⊗ M)` (disjoint factors). -/
theorem pextMirror_bookkeeping_hom_normal :
    (α_ cR (𝟙 R' ⊗ₘ M) ((𝟙 R' ⊗ₘ runitInv S) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)))).inv ≫ (pextMirror (cR ≫ (𝟙 R' ⊗ₘ M)) cS).hom ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cS) ◁ ((tensorRightComp cR (𝟙 R' ⊗ₘ M) (S' ⊗ S)).inv ▷ assoc R' S (S' ⊗ S))) ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cS) ◁ (α_ _ _ _).hom) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).inv ≫ runitInv (unitObj B) ◁ ((unitBlockMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) =
      cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((𝟙 R' ⊗ₘ M) ◁ (runitInvTensor R' S).hom) ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ (runitInvNaturalityWeak (cR ≫ (𝟙 R' ⊗ₘ M))).hom ▷ (assoc R' S (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ runitInv (unitObj B) ◁ ((tensorRightComp cR (𝟙 R' ⊗ₘ M) (unitObj B)).inv ▷ (assoc R' S (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)))) ⊗≫ runitInv (unitObj B) ◁ (((cR ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (unitObj B))) ◁ (k16Gen R' S cS).hom) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) cS).inv ▷ assoc R' S (S' ⊗ S))) ⊗≫ runitInv (unitObj B) ◁ ((blockUnitMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) := by
  have hu : (blockInterchange cR cS).inv ≫ (unitBlockMerge cR cS).hom = (blockUnitMerge cR cS).hom := by
    simp only [blockInterchange, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.trans_inv, Iso.symm_inv]
  rw [pextMirror_hom, blockInterchange_comp_left_inv]
  calc _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((𝟙 R' ⊗ₘ M) ◁ (runitInvTensor R' S).hom) ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ (runitInvNaturalityWeak (cR ≫ (𝟙 R' ⊗ₘ M))).hom ▷ (assoc R' S (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ runitInv (unitObj B) ◁ (((cR ≫ (𝟙 R' ⊗ₘ M)) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen R' S cS).hom ≫ (tensorRightComp cR (𝟙 R' ⊗ₘ M) (unitObj B)).inv ▷ ((𝟙 (R' ⊗ S) ⊗ₘ cS) ≫ assoc R' S (S' ⊗ S))) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) cS).inv ▷ assoc R' S (S' ⊗ S))) ⊗≫ runitInv (unitObj B) ◁ (((blockInterchange cR cS).inv ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S))) ▷ assoc R' S (S' ⊗ S)) ⊗≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cS) ◁ (((tensorRightComp cR (𝟙 R' ⊗ₘ M) (S' ⊗ S)).hom ≫ (tensorRightComp cR (𝟙 R' ⊗ₘ M) (S' ⊗ S)).inv) ▷ assoc R' S (S' ⊗ S))) ⊗≫ runitInv (unitObj B) ◁ ((unitBlockMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) := by
        bicategory
    _ = cR ◁ (α_ _ _ _).inv ≫ cR ◁ (((𝟙 R' ⊗ₘ M) ◁ (runitInvTensor R' S).hom) ▷ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ (runitInvNaturalityWeak (cR ≫ (𝟙 R' ⊗ₘ M))).hom ▷ (assoc R' S (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS))) ⊗≫ runitInv (unitObj B) ◁ ((tensorRightComp cR (𝟙 R' ⊗ₘ M) (unitObj B)).inv ▷ (assoc R' S (unitObj B) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)))) ⊗≫ runitInv (unitObj B) ◁ (((cR ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (unitObj B))) ◁ (k16Gen R' S cS).hom) ⊗≫ runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) cS).inv ▷ assoc R' S (S' ⊗ S))) ⊗≫ runitInv (unitObj B) ◁ (((blockInterchange cR cS).inv ≫ (unitBlockMerge cR cS).hom) ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) := by
        rw [Iso.hom_inv_id (tensorRightComp cR (𝟙 R' ⊗ₘ M) (S' ⊗ S)), whisker_exchange (tensorRightComp cR (𝟙 R' ⊗ₘ M) (unitObj B)).inv (k16Gen R' S cS).hom]
        bicategory
    _ = _ := by rw [hu]

/-- Mirror of `coevExtract_eq_pext` (`SortBotLevelsCoevExtractEq`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`coevExtractMirror` is `pextMirror` at the composite prefix**: `kappaMirror`'s k2°–k8° at `M` equal `pextMirror (cR ⊙ (1 ⊗ M)) cS` followed by the splitting
of `U_{S⊗S'} ⊗ (cR ⊙ (1 ⊗ M))` (`tensorLeftComp⁻¹`) and the merge `(cS ⊗ U_I) ⊙ (U ⊗ cR) ≅ cS ⊗ cR` (`blockUnitMerge`). -/
theorem coevExtractMirror_eq_pext :
    (coevExtractMirror cR cS M).hom =
      (α_ cR (𝟙 R' ⊗ₘ M) ((𝟙 R' ⊗ₘ runitInv S) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ cS)))).inv ≫ (pextMirror (cR ≫ (𝟙 R' ⊗ₘ M)) cS).hom ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cS) ◁ ((tensorRightComp cR (𝟙 R' ⊗ₘ M) (S' ⊗ S)).inv ▷ assoc R' S (S' ⊗ S))) ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cS) ◁ (α_ _ _ _).hom) ≫ runitInv (unitObj B) ◁ (α_ _ _ _).inv ≫ runitInv (unitObj B) ◁ ((unitBlockMerge cR cS).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' S (S' ⊗ S))) :=
  (coevExtractMirror_hom_normal cR cS M).trans (pextMirror_bookkeeping_hom_normal cR cS M).symm

end Extract

end Cattrace.MonoidalBicategory
