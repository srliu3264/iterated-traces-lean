import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The slot bricks at the closed slot, part `XiCore`: the generic cores of the left Ξ-stretch squares

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the part `Jump`, whose vocabulary `srcIns`,
`srcTop`, `crossUnder`, `crossTop`, `crossBlock₂/₃/₄`, `crossBlock₂T/₃T/₄T`, `mergeTop₂/₃/₄`, `mergeUnder₂/₃/₄` (with the
stacking word `Tw : Obj B`) it uses; nothing of that vocabulary is redefined here).

The left Ξ-stretch squares of `lem_3_fold_twisting_gamma1_eq_slot` (G4's `g1eAXiSq1`, `g1eAXiSq2`) reduce to two cores:
the slot's three jump steps, the transport brick and `E` past `S` equal γ₁'s `E` past `S` and its jumps and merges
(section 1 of `lean/.sandbox/G3/ThreeFoldTwistingGamma1SlotEq/XI_SQUARES_PLAN.md`). Both cores are the Ξ-stretch
core L1'' (resp. its stacked form L1''(T)) whiskered into the generated words. The two sides of L1'' are `xiL`, `xiR`
(resp. `xiLT`, `xiRT`), isos of the local word; the transport brick (`E` carried back across the block crossing, G4's
`g1eASrcAcross1`, resp. the stacked `g1eASrcAcross2`) enters `xiL` (resp. `xiLT`) as a parameter `K` (resp. `KT`), so this
module depends on neither the brick's definition nor L1'' itself: the cores `xiCore1_generic`, `xiCore2_generic` take
L1'' (`h : xiL … K = xiR …`), resp. L1''(T), as a hypothesis, to be discharged by `jumpsUnderSource_eq_srcAcross`,
resp. `jumpsUnderSource_eq_srcAcrossT`, at the brick `srcAcrossBlock₂`, resp. `srcAcrossBlock₂T`, when they land.

The generated-shape cells `gD13 gD14 gD15 gK8 gK9`, `gJ6 … gJ13` (resp. `gD16 gD17 gD18 gK7T gK8T`, `gK7T'`, `gJ14 … gJ20`)
are each the local cell of the side whiskered by an abstract head `c` (resp. `c₁ c₂ c₃`) and tail `rest`, up to
associators; the splice lemmas (`xiCore1_lhs_splice`, …) are coherence (`bicategory`) on the generic words, and the cores
follow by rewriting with the hypothesis. G4's `g1eAXiCore1`, `g1eAXiCore2` are the instances at
`(z₁ z₂ w₁ v₁ v₂ w₄) = (A, A*, A, A*, A, A*)`, `S = d.coev`, `E = d.evDual`, the stacking `Tw = (Obj.atom A).tensor
(.atom d.dual)` for (A2), heads `d.coev` (resp. `d.coev`, `C1`, `β1^Z`) and the tails `xiRest1`, `xiRest2` of their words
(the identifications are `rfl` and live with the instances).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

noncomputable section

/-! ### (A1): the two sides of L1'' as isomorphisms of the local word -/

section XiCore1

/-- The left side of L1'' (`jumpsUnderSource_eq_srcAcross`): the slot's steps 13-15 (`S` jumps under `w₄`, under `w₁`,
the hexagon merge), the transport brick and `E` past `S`'s insertion, as an iso of the local word
`(U_{w₁} ⊗ S on w₄) ⊙ (U_{w₁} ⊗ E inserted between w₁ and w₄)`. -/
def xiL {z₁ z₂ : B} (w₁ v₁ v₂ w₄ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (E : unitObj B ⟶ v₁ ⊗ v₂)
    (K : crossBlock₂ z₁ z₂ w₁ w₄ ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≅
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ srcIns w₄ E))) ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄) :
    (𝟙 w₁ ⊗ₘ srcTop w₄ S) ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≅
      (𝟙 w₁ ⊗ₘ srcIns w₄ E) ≫ (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄) :=
  (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderTop w₄ S)) (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≪≫ α_ _ _ _) ≪≫
    (whiskerRightIso (jumpUnderStrand w₁ w₄ S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeTop₂ z₁ z₂ w₁ w₄) _) ≪≫
    whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) K ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ srcIns w₄ E)).symm _ ≪≫ α_ _ _ _)

/-- The right side of L1'': `E` past `S` on top (γ₁'s Jumps 6), γ₁'s jumps of `S` under `w₄, v₂, v₁, w₁` and the three
merges (Jumps 7-13). -/
def xiR {z₁ z₂ : B} (w₁ v₁ v₂ w₄ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (E : unitObj B ⟶ v₁ ⊗ v₂) :
    (𝟙 w₁ ⊗ₘ srcTop w₄ S) ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≅
      (𝟙 w₁ ⊗ₘ srcIns w₄ E) ≫ (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄) :=
  tlComp₂₂ w₁ (srcBottomPast E (srcTop w₄ S)) ≪≫
    whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E) (tlComp₁₂ w₁ (tlComp₁₂ v₁ (tlComp₁₂ v₂ (jumpUnderTop w₄ S)))) ≪≫
    whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (tlComp₁₂ v₁ (jumpUnderStrand v₂ w₄ S))) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v₁ (v₂ ⊗ w₄) S)) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerRightIso (jumpUnderStrand w₁ (v₁ ⊗ (v₂ ⊗ w₄)) S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
      (tlComp₂₁ w₁ (tlComp₂₁ v₁ (mergeTop₂ z₁ z₂ v₂ w₄)))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeTop₃ z₁ z₂ v₁ v₂ w₄)))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (mergeTop₄ z₁ z₂ w₁ v₁ v₂ w₄))

/-! ### (A1): the generated-shape cells on the word `c ≫ ((U_{w₁} ⊗ S on w₄) ≫ ((U_{w₁} ⊗ E below) ≫ rest))` -/

section GeneratedShapes

variable {I' W : B} {z₁ z₂ w₁ v₁ v₂ w₄ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : unitObj B ⟶ v₁ ⊗ v₂)
  (K : crossBlock₂ z₁ z₂ w₁ w₄ ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≅
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ srcIns w₄ E))) ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄)
  (c : I' ⟶ w₁ ⊗ w₄) (rest : w₁ ⊗ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ (z₁ ⊗ z₂)))) ⟶ W)

/-- The slot's step 13 (`S` under `w₄`) in the generator's shape. -/
def gD13 := whiskerLeftIso c (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderTop w₄ S))
  ((𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≫ rest) ≪≫ α_ _ _ _)

/-- The slot's step 14 (`S` under `w₁`). -/
def gD14 := whiskerLeftIso c (whiskerRightIso (jumpUnderStrand w₁ w₄ S)
  ((𝟙 w₁ ⊗ₘ crossTop z₁ z₂ w₄) ≫ ((𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≫ rest)) ≪≫ α_ _ _ _)

/-- The slot's step 15 (the merge). -/
def gD15 := whiskerLeftIso c (whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) ((α_ _ _ _).symm ≪≫
  whiskerRightIso (mergeTop₂ z₁ z₂ w₁ w₄) ((𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≫ rest)))

/-- The carry move 8 of word 15: the transport brick. -/
def gK8 := whiskerLeftIso c (whiskerLeftIso (srcIns (w₁ ⊗ w₄) S) ((α_ _ _ _).symm ≪≫
  whiskerRightIso K rest ≪≫ α_ _ _ _))

/-- The carry move 9 of word 15: `E` past `S`'s insertion. -/
def gK9 := whiskerLeftIso c ((α_ _ _ _).symm ≪≫
  whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ srcIns w₄ E)).symm (crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄ ≫ rest) ≪≫ α_ _ _ _)

/-- γ₁'s Jumps 6: `E` past `S` on top. -/
def gJ6 := whiskerLeftIso c ((α_ _ _ _).symm ≪≫
  whiskerRightIso (tlComp₂₂ w₁ (srcBottomPast E (srcTop w₄ S))) rest ≪≫ α_ _ _ _)

/-- γ₁'s Jumps 7: `S` under `w₄`. -/
def gJ7 := whiskerLeftIso c (whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E)
  (whiskerRightIso (tlComp₁₂ w₁ (tlComp₁₂ v₁ (tlComp₁₂ v₂ (jumpUnderTop w₄ S)))) rest ≪≫ α_ _ _ _))

/-- γ₁'s Jumps 8: `S` under `v₂`. -/
def gJ8 := whiskerLeftIso c (whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E)
  (whiskerRightIso (tlComp₁₂ w₁ (tlComp₁₂ v₁ (jumpUnderStrand v₂ w₄ S)))
    ((𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossTop z₁ z₂ w₄))) ≫ rest) ≪≫ α_ _ _ _))

/-- γ₁'s Jumps 9: `S` under `v₁`. -/
def gJ9 := whiskerLeftIso c (whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E)
  (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v₁ (v₂ ⊗ w₄) S))
    ((𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ crossUnder z₁ z₂ v₂ w₄)) ≫
      ((𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossTop z₁ z₂ w₄))) ≫ rest)) ≪≫ α_ _ _ _))

/-- γ₁'s Jumps 10: `S` under `w₁`. -/
def gJ10 := whiskerLeftIso c (whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E)
  (whiskerRightIso (jumpUnderStrand w₁ (v₁ ⊗ (v₂ ⊗ w₄)) S)
    ((𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ v₁ (v₂ ⊗ w₄)) ≫ ((𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ crossUnder z₁ z₂ v₂ w₄)) ≫
      ((𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossTop z₁ z₂ w₄))) ≫ rest))) ≪≫ α_ _ _ _))

/-- γ₁'s Jumps 11: the merge of the crossings under `v₂`, `w₄`. -/
def gJ11 := whiskerLeftIso c (whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E)
  (whiskerLeftIso (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S) (whiskerLeftIso (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ w₄)))
    (whiskerLeftIso (𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ v₁ (v₂ ⊗ w₄)) ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tlComp₂₁ w₁ (tlComp₂₁ v₁ (mergeTop₂ z₁ z₂ v₂ w₄))) rest)))))

/-- γ₁'s Jumps 12: the merge with the block of two. -/
def gJ12 := whiskerLeftIso c (whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E)
  (whiskerLeftIso (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S) (whiskerLeftIso (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ w₄)))
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ w₁ (mergeTop₃ z₁ z₂ v₁ v₂ w₄)) rest))))

/-- γ₁'s Jumps 13: the merge with the block of three. -/
def gJ13 := whiskerLeftIso c (whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns w₄ E)
  (whiskerLeftIso (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ w₄))) S)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeTop₄ z₁ z₂ w₁ v₁ v₂ w₄) rest)))

end GeneratedShapes

/-- The splice of a local 2-cell `φ : u₁ ≫ u₂ ⟶ v₁ ≫ (v₂ ≫ v₃)` into the word `c ≫ (u₁ ≫ (u₂ ≫ rest))`. -/
abbrev splice {I' W X Y Y₁ Z₁ Z₂ : B} (c : I' ⟶ X) {u₁ : X ⟶ Y₁} {u₂ : Y₁ ⟶ Y} {v₁ : X ⟶ Z₁} {v₂ : Z₁ ⟶ Z₂}
    {v₃ : Z₂ ⟶ Y} (φ : u₁ ≫ u₂ ⟶ v₁ ≫ (v₂ ≫ v₃)) (rest : Y ⟶ W) :
    c ≫ (u₁ ≫ (u₂ ≫ rest)) ⟶ c ≫ (v₁ ≫ (v₂ ≫ (v₃ ≫ rest))) :=
  c ◁ ((α_ u₁ u₂ rest).inv ≫ φ ▷ rest ≫ (α_ v₁ (v₂ ≫ v₃) rest).hom ≫ v₁ ◁ (α_ v₂ v₃ rest).hom)

section Splice

variable {I' W : B} {z₁ z₂ w₁ v₁ v₂ w₄ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : unitObj B ⟶ v₁ ⊗ v₂)
  (K : crossBlock₂ z₁ z₂ w₁ w₄ ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ z₂)) E) ≅
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ srcIns w₄ E))) ≫ crossBlock₄ z₁ z₂ w₁ v₁ v₂ w₄)
  (c : I' ⟶ w₁ ⊗ w₄) (rest : w₁ ⊗ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ (z₁ ⊗ z₂)))) ⟶ W)

/-- The slot's side of the core is the splice of L1''s left side. -/
theorem xiCore1_lhs_splice :
    (gD13 S E c rest).hom ≫ (gD14 S E c rest).hom ≫ (gD15 S E c rest).hom ≫ (gK8 S E K c rest).hom ≫
        (gK9 S E c rest).hom =
      splice c (xiL w₁ v₁ v₂ w₄ S E K).hom rest := by
  simp only [gD13, gD14, gD15, gK8, gK9, xiL, splice, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  bicategory

/-- γ₁'s side of the core is the splice of L1''s right side. -/
theorem xiCore1_rhs_splice :
    (gJ6 S E c rest).hom ≫ (gJ7 S E c rest).hom ≫ (gJ8 S E c rest).hom ≫ (gJ9 S E c rest).hom ≫
        (gJ10 S E c rest).hom ≫ (gJ11 S E c rest).hom ≫ (gJ12 S E c rest).hom ≫ (gJ13 S E c rest).hom =
      splice c (xiR w₁ v₁ v₂ w₄ S E).hom rest := by
  simp only [gJ6, gJ7, gJ8, gJ9, gJ10, gJ11, gJ12, gJ13, xiR, splice, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  bicategory

/-- **The core of the Ξ-stretch square (A1), generic**: the slot's steps 13-15, the transport brick and `E` past `S`
equal γ₁'s Jumps 6-13, on any word `c ≫ ((U_{w₁} ⊗ S on w₄) ≫ ((U_{w₁} ⊗ E below) ≫ rest))` (L1'' spliced in). -/
theorem xiCore1_generic (h : xiL w₁ v₁ v₂ w₄ S E K = xiR w₁ v₁ v₂ w₄ S E) :
    (gD13 S E c rest).hom ≫ (gD14 S E c rest).hom ≫ (gD15 S E c rest).hom ≫ (gK8 S E K c rest).hom ≫
        (gK9 S E c rest).hom =
      (gJ6 S E c rest).hom ≫ (gJ7 S E c rest).hom ≫ (gJ8 S E c rest).hom ≫ (gJ9 S E c rest).hom ≫
        (gJ10 S E c rest).hom ≫ (gJ11 S E c rest).hom ≫ (gJ12 S E c rest).hom ≫ (gJ13 S E c rest).hom := by
  rw [xiCore1_lhs_splice, xiCore1_rhs_splice, h]

end Splice

end XiCore1

/-! ### (A2), the stacked variant: the two sides of L1''(T) with the stacking word `Tw : Obj B` (`T = Tw.eval`) -/

section XiCore2

/-- The slot's side of L1''(T): steps 16-18 (`S` jumps under `w₄` with the stacking `T` below it, under `w₁`, the stacked
merge), the stacked transport brick, `E` past `S`'s stacked insertion, on the local word
`(U_{w₁} ⊗ (U_{w₄} ⊗ S inserted below T)) ⊙ (U_{w₁} ⊗ E inserted between w₁ and w₄)`. -/
def xiLT {z₁ z₂ : B} (w₁ v₁ v₂ w₄ : B) (Tw : Obj B) (S : unitObj B ⟶ z₁ ⊗ z₂) (E : unitObj B ⟶ v₁ ⊗ v₂)
    (KT : crossBlock₂T z₁ z₂ w₁ w₄ Tw.eval ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))) E) ≅
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ Tw.eval) E))) ≫ crossBlock₄T z₁ z₂ w₁ v₁ v₂ w₄ Tw.eval) :
    (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))) E) ≅
      (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ Tw.eval) E) ≫
        (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ Tw.eval)))) S ≫ crossBlock₄T z₁ z₂ w₁ v₁ v₂ w₄ Tw.eval) :=
  (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand w₄ Tw.eval S))
      (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))) E) ≪≫ α_ _ _ _) ≪≫
    (whiskerRightIso (jumpUnderStrand w₁ (w₄ ⊗ Tw.eval) S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeUnder₂ z₁ z₂ w₁ w₄ Tw) _) ≪≫
    whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S) KT ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ Tw.eval) E)).symm _ ≪≫ α_ _ _ _)

/-- γ₁'s side of L1''(T): `E` past the unjumped stacked `S`, the jumps of `S` under `w₄, v₂, v₁, w₁` with their stackings
(Jumps 14-17) and the three stacked merges (Jumps 18-20). -/
def xiRT {z₁ z₂ : B} (w₁ v₁ v₂ w₄ : B) (Tw : Obj B) (S : unitObj B ⟶ z₁ ⊗ z₂) (E : unitObj B ⟶ v₁ ⊗ v₂) :
    (𝟙 w₁ ⊗ₘ (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))) E) ≅
      (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ Tw.eval) E) ≫
        (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ Tw.eval)))) S ≫ crossBlock₄T z₁ z₂ w₁ v₁ v₂ w₄ Tw.eval) :=
  tlComp₂₂ w₁ (srcBottomPast E (𝟙 w₄ ⊗ₘ srcIns Tw.eval S)) ≪≫
    whiskerLeftIso (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ Tw.eval) E)
      (tlComp₁₂ w₁ (tlComp₁₂ v₁ (tlComp₁₂ v₂ (jumpUnderStrand w₄ Tw.eval S)))) ≪≫
    whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (tlComp₁₂ v₁ (jumpUnderStrand v₂ (w₄ ⊗ Tw.eval) S))) _ ≪≫
      α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v₁ (v₂ ⊗ (w₄ ⊗ Tw.eval)) S)) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerRightIso (jumpUnderStrand w₁ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ Tw.eval))) S) _ ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
      (tlComp₂₁ w₁ (tlComp₂₁ v₁ (mergeUnder₂ z₁ z₂ v₂ w₄ Tw)))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (tlComp₂₁ w₁ (mergeUnder₃ z₁ z₂ v₁ v₂ w₄ Tw)))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (mergeUnder₄ z₁ z₂ w₁ v₁ v₂ w₄ Tw))

/-! ### (A2): the generated-shape cells on the word
`c₁ ≫ (c₂ ≫ (c₃ ≫ ((U_{w₁} ⊗ (U_{w₄} ⊗ S below T)) ≫ ((U_{w₁} ⊗ E) ≫ rest))))` (heads `Cc, C1, β1^Z` in the instance) -/

section GeneratedShapesT

variable {I' X₁ X₂ W : B} {z₁ z₂ w₁ v₁ v₂ w₄ : B} (Tw : Obj B) (S : unitObj B ⟶ z₁ ⊗ z₂) (E : unitObj B ⟶ v₁ ⊗ v₂)
  (KT : crossBlock₂T z₁ z₂ w₁ w₄ Tw.eval ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))) E) ≅
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ Tw.eval) E))) ≫ crossBlock₄T z₁ z₂ w₁ v₁ v₂ w₄ Tw.eval)
  (c₁ : I' ⟶ X₁) (c₂ : X₁ ⟶ X₂) (c₃ : X₂ ⟶ w₁ ⊗ (w₄ ⊗ Tw.eval))
  (rest : w₁ ⊗ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))))) ⟶ W)

local notation "E₂" => (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))) E)
local notation "E₁" => (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ Tw.eval) E)
local notation "hd" c => whiskerLeftIso c₁ (whiskerLeftIso c₂ (whiskerLeftIso c₃ c))

/-- The slot's step 16 (`S` under `w₄`, stacking `T`). -/
def gD16 := hd (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand w₄ Tw.eval S)) (E₂ ≫ rest) ≪≫ α_ _ _ _)

/-- The slot's step 17 (`S` under `w₁`, stacking `w₄ ⊗ T`). -/
def gD17 := hd (whiskerRightIso (jumpUnderStrand w₁ (w₄ ⊗ Tw.eval) S)
  ((𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ w₄ Tw.eval) ≫ (E₂ ≫ rest)) ≪≫ α_ _ _ _)

/-- The slot's step 18 (the stacked merge). -/
def gD18 := hd (whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S) ((α_ _ _ _).symm ≪≫
  whiskerRightIso (mergeUnder₂ z₁ z₂ w₁ w₄ Tw) (E₂ ≫ rest)))

/-- The carry move 7 of word 18: the stacked transport brick. -/
def gK7T := hd (whiskerLeftIso (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S) ((α_ _ _ _).symm ≪≫
  whiskerRightIso KT rest ≪≫ α_ _ _ _))

/-- The carry move 8 of word 18: `E` past `S`'s stacked insertion. -/
def gK8T := hd ((α_ _ _ _).symm ≪≫
  whiskerRightIso (srcBottomPast S E₁).symm (crossBlock₄T z₁ z₂ w₁ v₁ v₂ w₄ Tw.eval ≫ rest) ≪≫ α_ _ _ _)

/-- The carry move 7 of word 15: `E` past the unjumped stacked `S`. -/
def gK7T' := hd ((α_ _ _ _).symm ≪≫
  whiskerRightIso (tlComp₂₂ w₁ (srcBottomPast E (𝟙 w₄ ⊗ₘ srcIns Tw.eval S))) rest ≪≫ α_ _ _ _)

/-- γ₁'s Jumps 14: `S` under `w₄` (stacking `T`), replayed below `E`. -/
def gJ14 := hd (whiskerLeftIso E₁
  (whiskerRightIso (tlComp₁₂ w₁ (tlComp₁₂ v₁ (tlComp₁₂ v₂ (jumpUnderStrand w₄ Tw.eval S)))) rest ≪≫ α_ _ _ _))

/-- γ₁'s Jumps 15: `S` under `v₂`. -/
def gJ15 := hd (whiskerLeftIso E₁ (whiskerRightIso (tlComp₁₂ w₁ (tlComp₁₂ v₁ (jumpUnderStrand v₂ (w₄ ⊗ Tw.eval) S)))
  ((𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossUnder z₁ z₂ w₄ Tw.eval))) ≫ rest) ≪≫ α_ _ _ _))

/-- γ₁'s Jumps 16: `S` under `v₁`. -/
def gJ16 := hd (whiskerLeftIso E₁ (whiskerRightIso (tlComp₁₂ w₁ (jumpUnderStrand v₁ (v₂ ⊗ (w₄ ⊗ Tw.eval)) S))
  ((𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ crossUnder z₁ z₂ v₂ (w₄ ⊗ Tw.eval))) ≫
    ((𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossUnder z₁ z₂ w₄ Tw.eval))) ≫ rest)) ≪≫ α_ _ _ _))

/-- γ₁'s Jumps 17: `S` under `w₁`. -/
def gJ17 := hd (whiskerLeftIso E₁ (whiskerRightIso (jumpUnderStrand w₁ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ Tw.eval))) S)
  ((𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ v₁ (v₂ ⊗ (w₄ ⊗ Tw.eval))) ≫ ((𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ crossUnder z₁ z₂ v₂ (w₄ ⊗ Tw.eval))) ≫
    ((𝟙 w₁ ⊗ₘ (𝟙 v₁ ⊗ₘ (𝟙 v₂ ⊗ₘ crossUnder z₁ z₂ w₄ Tw.eval))) ≫ rest))) ≪≫ α_ _ _ _))

/-- γ₁'s Jumps 18: the stacked merge of the crossings under `v₂`, `w₄`. -/
def gJ18 := hd (whiskerLeftIso E₁ (whiskerLeftIso (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ Tw.eval)))) S)
  (whiskerLeftIso (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ Tw.eval))))
    (whiskerLeftIso (𝟙 w₁ ⊗ₘ crossUnder z₁ z₂ v₁ (v₂ ⊗ (w₄ ⊗ Tw.eval))) ((α_ _ _ _).symm ≪≫
      whiskerRightIso (tlComp₂₁ w₁ (tlComp₂₁ v₁ (mergeUnder₂ z₁ z₂ v₂ w₄ Tw))) rest)))))

/-- γ₁'s Jumps 19: the stacked merge with the block of two. -/
def gJ19 := hd (whiskerLeftIso E₁ (whiskerLeftIso (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ Tw.eval)))) S)
  (whiskerLeftIso (crossUnder z₁ z₂ w₁ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ Tw.eval))))
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₁ w₁ (mergeUnder₃ z₁ z₂ v₁ v₂ w₄ Tw)) rest))))

/-- γ₁'s Jumps 20: the stacked merge with the block of three. -/
def gJ20 := hd (whiskerLeftIso E₁ (whiskerLeftIso (srcIns (w₁ ⊗ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ Tw.eval)))) S)
  ((α_ _ _ _).symm ≪≫ whiskerRightIso (mergeUnder₄ z₁ z₂ w₁ v₁ v₂ w₄ Tw) rest)))

end GeneratedShapesT

/-- The splice of a local 2-cell `φ : u₁ ≫ u₂ ⟶ v₁ ≫ (v₂ ≫ v₃)` into the word `c₁ ≫ (c₂ ≫ (c₃ ≫ (u₁ ≫ (u₂ ≫ rest))))`. -/
abbrev splice₃ {I' X₁ X₂ X Y Y₁ Z₁ Z₂ W : B} (c₁ : I' ⟶ X₁) (c₂ : X₁ ⟶ X₂) (c₃ : X₂ ⟶ X) {u₁ : X ⟶ Y₁} {u₂ : Y₁ ⟶ Y}
    {v₁ : X ⟶ Z₁} {v₂ : Z₁ ⟶ Z₂} {v₃ : Z₂ ⟶ Y} (φ : u₁ ≫ u₂ ⟶ v₁ ≫ (v₂ ≫ v₃)) (rest : Y ⟶ W) :
    c₁ ≫ (c₂ ≫ (c₃ ≫ (u₁ ≫ (u₂ ≫ rest)))) ⟶ c₁ ≫ (c₂ ≫ (c₃ ≫ (v₁ ≫ (v₂ ≫ (v₃ ≫ rest))))) :=
  c₁ ◁ (c₂ ◁ (c₃ ◁ ((α_ u₁ u₂ rest).inv ≫ φ ▷ rest ≫ (α_ v₁ (v₂ ≫ v₃) rest).hom ≫ v₁ ◁ (α_ v₂ v₃ rest).hom)))

section SpliceT

variable {I' X₁ X₂ W : B} {z₁ z₂ w₁ v₁ v₂ w₄ : B} (Tw : Obj B) (S : unitObj B ⟶ z₁ ⊗ z₂) (E : unitObj B ⟶ v₁ ⊗ v₂)
  (KT : crossBlock₂T z₁ z₂ w₁ w₄ Tw.eval ≫ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))) E) ≅
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ srcIns (w₄ ⊗ Tw.eval) E))) ≫ crossBlock₄T z₁ z₂ w₁ v₁ v₂ w₄ Tw.eval)
  (c₁ : I' ⟶ X₁) (c₂ : X₁ ⟶ X₂) (c₃ : X₂ ⟶ w₁ ⊗ (w₄ ⊗ Tw.eval))
  (rest : w₁ ⊗ (v₁ ⊗ (v₂ ⊗ (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))))) ⟶ W)

/-- The slot's side of the stacked core is the splice of L1''(T)'s left side. -/
theorem xiCore2_lhs_splice :
    (gD16 Tw S E c₁ c₂ c₃ rest).hom ≫ (gD17 Tw S E c₁ c₂ c₃ rest).hom ≫ (gD18 Tw S E c₁ c₂ c₃ rest).hom ≫
        (gK7T Tw S E KT c₁ c₂ c₃ rest).hom ≫ (gK8T Tw S E c₁ c₂ c₃ rest).hom =
      splice₃ c₁ c₂ c₃ (xiLT w₁ v₁ v₂ w₄ Tw S E KT).hom rest := by
  simp only [gD16, gD17, gD18, gK7T, gK8T, xiLT, splice₃, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  bicategory

/-- γ₁'s side of the stacked core is the splice of L1''(T)'s right side. -/
theorem xiCore2_rhs_splice :
    (gK7T' Tw S E c₁ c₂ c₃ rest).hom ≫ (gJ14 Tw S E c₁ c₂ c₃ rest).hom ≫ (gJ15 Tw S E c₁ c₂ c₃ rest).hom ≫
        (gJ16 Tw S E c₁ c₂ c₃ rest).hom ≫ (gJ17 Tw S E c₁ c₂ c₃ rest).hom ≫ (gJ18 Tw S E c₁ c₂ c₃ rest).hom ≫
        (gJ19 Tw S E c₁ c₂ c₃ rest).hom ≫ (gJ20 Tw S E c₁ c₂ c₃ rest).hom =
      splice₃ c₁ c₂ c₃ (xiRT w₁ v₁ v₂ w₄ Tw S E).hom rest := by
  simp only [gK7T', gJ14, gJ15, gJ16, gJ17, gJ18, gJ19, gJ20, xiRT, splice₃, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  bicategory

/-- **The core of the Ξ-stretch square (A2), generic** (G4's `g1eAXiCore2` at `(z₁ z₂ w₁ v₁ v₂ w₄) = (A, A*, A, A*, A, A*)`,
`Tw = (Obj.atom A).tensor (.atom d.dual)`, `S = C₅ = d.coev`, `E = E*_8 = d.evDual`, heads `Cc, C1, β1^Z`, `rest` the
tail): the slot's steps 16-18, the stacked brick and `E` past `S` equal `E` past the unjumped `S` and γ₁'s Jumps 14-20. -/
theorem xiCore2_generic (h : xiLT w₁ v₁ v₂ w₄ Tw S E KT = xiRT w₁ v₁ v₂ w₄ Tw S E) :
    (gD16 Tw S E c₁ c₂ c₃ rest).hom ≫ (gD17 Tw S E c₁ c₂ c₃ rest).hom ≫ (gD18 Tw S E c₁ c₂ c₃ rest).hom ≫
        (gK7T Tw S E KT c₁ c₂ c₃ rest).hom ≫ (gK8T Tw S E c₁ c₂ c₃ rest).hom =
      (gK7T' Tw S E c₁ c₂ c₃ rest).hom ≫ (gJ14 Tw S E c₁ c₂ c₃ rest).hom ≫ (gJ15 Tw S E c₁ c₂ c₃ rest).hom ≫
        (gJ16 Tw S E c₁ c₂ c₃ rest).hom ≫ (gJ17 Tw S E c₁ c₂ c₃ rest).hom ≫ (gJ18 Tw S E c₁ c₂ c₃ rest).hom ≫
        (gJ19 Tw S E c₁ c₂ c₃ rest).hom ≫ (gJ20 Tw S E c₁ c₂ c₃ rest).hom := by
  rw [xiCore2_lhs_splice, xiCore2_rhs_splice, h]

end SpliceT

end XiCore2

end

end BraidedMonoidalBicategory
end Cattrace
