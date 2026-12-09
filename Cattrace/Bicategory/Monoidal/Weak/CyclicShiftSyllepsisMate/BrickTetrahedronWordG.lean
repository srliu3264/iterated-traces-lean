import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronWordGRM2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronWordEnds
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBraidNatSix
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideR
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideL
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideA
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAi

/-!
# BRK-T on words, the g-side: `triangleSlideSideFirst` is the route "θ, then X passes g"

Region of the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's `BRIEF_LA_20261202.md`
§2 table "ROUTE FIRST", §3 column g; interface `BrickTetrahedronWord`). `triangleSlideSideFirst X Y Z W` is the Yang–Baxter cell of the triangle under
`X ⊗ −` followed by the landed slide `triangleSlideOpen' X Y Z W` (`X`'s block crossing passes the six letters of `g = ZW · YW · YZ`, closed), between
the two fully opened words. Here it is the ROUTE of seven moves on single crossings, in CS's elementary model
`[θ, F, YBi(X;Y,Z), YBi(X;Y,W), F, F, YBi(X;Z,W)]` on `YZ·YW·ZW·XW·XZ·XY ↦ XY·XZ·XW·ZW·YW·YZ`:

| # | move | cell, in its slot | inside |
|---|---|---|---|
| 1 | θ under `X ⊗ −`: `YZ·YW·ZW ↦ ZW·YW·YZ` | `tensorLeftIso₆₆ X (breenFramedIsoMirror Y Z W)`, the FIRST cell, no frame before it | — |
|   | frames: `X` passes `a•_{W,Z,Y}` | — | `strandSlideAssocInv X W Z Y` |
| 2 | far: `XW` past `YZ` | `(braidInterchange X Y W Z).symm` | `strandSlideWhiskerLeft X W Y Z` (letter `W ⊗ b_{Y,Z}`) |
| 3 | `YBi(X;Y,Z)`: `YZ·XZ·XY ↦ XY·XZ·YZ` | `tensorLeftIso₆₆ W (breenFramedIsoMirror X Y Z).symm` | the same cell |
|   | frames: `X` passes `a_{W,Y,Z}` | — | `strandSlideAssoc X W Y Z` |
| 4 | `YBi(X;Y,W)`: `YW·XW·XY ↦ XY·XW·YW` | `tensorRightIso₆₆ (breenFramedIsoMirror X Y W).symm Z` | `strandSlideWhiskerRight X Y W Z` (letter `b_{Y,W} ⊗ Z`) |
| 5 | far: `YW` past `XZ` | `braidInterchange Y X W Z` | the same cell |
|   | frames: `X` passes `a•_{Y,W,Z}` | — | `strandSlideAssocInv X Y W Z` |
| 6 | far: `ZW` past `XY` | `(braidInterchange X Z Y W).symm` | `strandSlideWhiskerLeft X Y Z W` (letter `Y ⊗ b_{Z,W}`) |
| 7 | `YBi(X;Z,W)`: `ZW·XW·XZ ↦ XZ·XW·ZW` | `tensorLeftIso₆₆ Y (breenFramedIsoMirror X Z W).symm` | the same cell |

`triangleSlideRouteFirst` is the `≪⊗≫`-chain of the flip and of the six slide cells of `BrickStrandSlideCells`, each whiskered by the letters of
`g` it has not reached (under `X ⊗ −`, in front) and by those it has passed (under `− ⊗ X`, behind). Unfolding the four slide definitions gives the flat
route: the seven move cells in the slot forms and the order of the table, and between them frame cells only (`assocNat` / `assocInvNat` at one crossing
or at the slid letter with `tensorIdLeft` / `tensorIdRight`, `pentRev`, `pentVar₁`, `pentVar₂`, units and counits of `a ⊣ a•`).

**Proof of `triangleSlideSideFirst_eq_route` (in words).** `strandBlockOpenL X P Q T`, `strandBlockOpenR X P Q T` are the two generic openings of
`b_{X,(P⊗Q)⊗T}`, `b_{X,P⊗(Q⊗T)}` into `L(X;P,Q,T)`, `R(X;P,Q,T)` (BrickStrandSlideCells).
1. (The flip.) `tensorLeftIso₆₆ X θ` is by definition `tensorLeftIso₁₁ X θ` between the fusion `tensorLeftComp₆` of `f`'s letters and the unfusion of
   `g`'s. In `triangleSlideSideFirst` the fusion of `f`'s letters is the last cell of `triangleSlideOpenSrc⁻¹`; the flip `tensorLeftIso₁₁ X θ` and the
   closing of the block act on disjoint letters (`whisker_exchange`); so the flip comes out as
   `whiskerRightIso (tensorLeftIso₆₆ X θ) (the nine letters)`, the first cell, followed by the closing `(strandBlockOpenL X W Z Y)⁻¹` under the six
   letters of `g` and the fusion of `g`'s letters.
2. (The slide across `g` splits into letter slides.) `triangleSlideOpen' X Y Z W` is `braidNat (𝟙 X) g` (`braidNat_triangle_eq_Open'`), i.e. its
   five unfusions `tensorLeftComp⁻¹` — they compose to `(tensorLeftComp₆ …)⁻¹` (the letter form `braidNat_id_comp₆`, BrickBraidNatSix) and cancel the fusion just
   named —, the six letter slides `braidNat (𝟙 X) ℓ` for `ℓ = a•_{W,Z,Y}`, `W ⊗ b_{Y,Z}`, `a_{W,Y,Z}`, `b_{Y,W} ⊗ Z`, `a•_{Y,W,Z}`, `Y ⊗ b_{Z,W}`
   (last letter first; in `triangleSlideOpen'` in the forms k1′ `slideAssocInvFree X W Z Y`, k2′ `slideWhiskerLeftFreeBreen X W Y Z`, k3′
   `(slideAssocFree X W Y Z).symm`, k4′ `slideWhiskerRightFreeBreen X Y W Z`, k5′ `slideAssocInvFree X Y W Z`, k6′
   `slideWhiskerLeftFreeBreen X Y Z W`, which are these letter slides by `braidNat_assocInv_eq_free`, `braidNat_whiskerLeft_eq_free` /
   `slideWhiskerLeftFree_breen`, `braidNat_assoc_symm_eq_free`, `braidNat_whiskerRight_eq_free` / `slideWhiskerRightFree_breen`), and five fusions
   `tensorRightComp`, which act on letters behind the block, commute with the later slides (`whisker_exchange`), compose to `tensorRightComp₆` and
   cancel the unfusion of `triangleSlideOpenTgt`.
3. (Openings.) Between consecutive letter slides the block crossing `b_{X,Tᵢ}` is closed
   (`T₀ … T₆ = (W⊗Z)⊗Y, W⊗(Z⊗Y), W⊗(Y⊗Z), (W⊗Y)⊗Z, (Y⊗W)⊗Z, Y⊗(W⊗Z), Y⊗(Z⊗W)`): insert the opening of `b_{X,Tᵢ}` and its inverse
   (`Iso.symm_self_id`; `strandBlockOpenL` for the left-nested `Tᵢ`, `strandBlockOpenR` for the right-nested). The opening after the last slide is that
   of `triangleSlideOpenTgt` (`strandBlockOpenR X Y Z W`). Each letter slide now stands between the inverse opening before it and the opening after it.
4. (The four slide identities.) Rewrite the six conjugated letter slides by `strandSlideAssocInv_eq X W Z Y` (BrickStrandSlideAi),
   `strandSlideWhiskerLeft_eq X W Y Z` (BrickStrandSlideL), `strandSlideAssoc_eq X W Y Z` (BrickStrandSlideA), `strandSlideWhiskerRight_eq X Y W Z`
   (BrickStrandSlideR), `strandSlideAssocInv_eq X Y W Z`, `strandSlideWhiskerLeft_eq X Y Z W`, right to left: the six slide cells of the route.
No frame is compared outside the four slide identities.
**In Lean.** The ends in terms of the generic openings: `triangleSlideOpenSrc_eq`, `triangleSlideOpenTgt_eq` (BrickTetrahedronWordEnds);
steps 1–2: `braidNat_id_comp₆` (BrickBraidNatSix; the fusions already behind the slides) and the moves of `BrickTetrahedronWordGSM1`; step 3, read from the route:
the five cancellations of `BrickTetrahedronWordGRM1`, `M2`; step 4: six `rw`'s. The two sides then meet in the normal form (`⊗≫`-blocks on the fifteen letters).
Binder `[SymmetricMonoidalBicategoryWeak B]`. Mirror (BB): the mirror route.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- ROUTE FIRST: the triangle flips under `X ⊗ −`, then `X` passes the six letters of `g` one by one, last letter first (`a•_{W,Z,Y}`, `W ⊗ b_{Y,Z}`,
`a_{W,Y,Z}`, `b_{Y,W} ⊗ Z`, `a•_{Y,W,Z}`, `Y ⊗ b_{Z,W}`), its three crossings staying single letters. -/
def triangleSlideRouteFirst (X Y Z W : B) : triangleSlideWordSrc X Y Z W ≅ triangleSlideWordTgt X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftIso₆₆ X (breenFramedIsoMirror Y Z W)) (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z))) (strandSlideAssocInv X W Z Y) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z))
      (whiskerRightIso (strandSlideWhiskerLeft X W Y Z) ((assocInv W Z Y ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)))
      (whiskerRightIso (strandSlideAssoc X W Y Z) (((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z))
      (whiskerRightIso (strandSlideWhiskerRight X Y W Z) ((assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)))
      (whiskerRightIso (strandSlideAssocInv X Y W Z) (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerRightIso (strandSlideWhiskerLeft X Y Z W) ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ≪⊗≫
    Iso.refl _

/-- **The g-side of BRK-T on words.** The flip of the triangle on the left followed by the landed slide of `X`'s block crossing across `g`, between
the opened words, is ROUTE FIRST. Proof in the module docstring. -/
theorem triangleSlideSideFirst_eq_route (X Y Z W : B) : triangleSlideSideFirst X Y Z W = triangleSlideRouteFirst X Y Z W := by
  have hflip : tensorLeftIso₆₆ X (breenFramedIsoMirror Y Z W) =
      tensorLeftComp₆ X (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y) ≪≫
        tensorLeftIso₁₁ X (breenFramedIsoMirror Y Z W) ≪≫
        (tensorLeftComp₆ X (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y)).symm := rfl
  unfold triangleSlideSideFirst triangleSlideRouteFirst
  rw [triangleSlideOpenSrc_eq, triangleSlideOpenTgt_eq, ← braidNat_triangle_eq_Open', braidNat_id_comp₆, hflip,
    strandSlideAssocInv_eq X W Z Y,
    strandSlideWhiskerLeft_eq X W Y Z,
    strandSlideAssoc_eq X W Y Z,
    strandSlideWhiskerRight_eq X Y W Z,
    strandSlideAssocInv_eq X Y W Z,
    strandSlideWhiskerLeft_eq X Y Z W]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y)) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y))) ◁ ((strandBlockOpenL X W Z Y).inv) ⊗≫
        (tensorLeftComp₆ X (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y)).hom ▷ (braid X ((W ⊗ Z) ⊗ Y)) ⊗≫
        (tensorLeftIso₁₁ X (breenFramedIsoMirror Y Z W)).hom ▷ (braid X ((W ⊗ Z) ⊗ Y)) ⊗≫
        (tensorLeftComp₆ X (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y)).inv ▷ (braid X ((W ⊗ Z) ⊗ Y)) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z))) ◁ ((braidNat (𝟙 X) (assocInv W Z Y)).hom) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ◁ ((braidNat (𝟙 X) (𝟙 W ⊗ₘ braid Y Z)).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z))) ◁ ((braidNat (𝟙 X) (assoc W Y Z)).hom ▷ (((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((braidNat (𝟙 X) (braid Y W ⊗ₘ 𝟙 Z)).hom ▷ ((assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((braidNat (𝟙 X) (assocInv Y W Z)).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        (braidNat (𝟙 X) (𝟙 Y ⊗ₘ braid Z W)).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ⊗≫
        (braid X (Y ⊗ (Z ⊗ W))) ◁ ((tensorRightComp₆ (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y) X).hom) ⊗≫
        (strandBlockOpenR X Y Z W).hom ▷ ((((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X) ◁ ((tensorRightComp₆ (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y) X).inv) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y)) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        (tensorLeftComp₆ X (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        (tensorLeftIso₁₁ X (breenFramedIsoMirror Y Z W)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        (tensorLeftComp₆ X (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y)).inv ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z)) ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((strandBlockOpenL X W Z Y).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z))) ◁ ((braidNat (𝟙 X) (assocInv W Z Y)).hom) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ◁ ((braidNat (𝟙 X) (𝟙 W ⊗ₘ braid Y Z)).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z))) ◁ ((braidNat (𝟙 X) (assoc W Y Z)).hom ▷ (((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((braidNat (𝟙 X) (braid Y W ⊗ₘ 𝟙 Z)).hom ▷ ((assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((braidNat (𝟙 X) (assocInv Y W Z)).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        (braidNat (𝟙 X) (𝟙 Y ⊗ₘ braid Z W)).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ⊗≫
        (strandBlockOpenR X Y Z W).hom ▷ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) := (triangleSlideSideFirstFlat_moves₁ X Y Z W)
    _ = 𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y)) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        (tensorLeftComp₆ X (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        (tensorLeftIso₁₁ X (breenFramedIsoMirror Y Z W)).hom ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        (tensorLeftComp₆ X (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y)).inv ▷ (assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z)) ≫ (𝟙 X ⊗ₘ assocInv W Z Y)) ◁ ((strandBlockOpenL X W Z Y).inv) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z))) ◁ ((braidNat (𝟙 X) (assocInv W Z Y)).hom) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z))) ◁ ((strandBlockOpenR X W Z Y).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 W ⊗ₘ braid Y Z))) ◁ ((strandBlockOpenR X W Z Y).inv ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ◁ ((braidNat (𝟙 X) (𝟙 W ⊗ₘ braid Y Z)).hom ▷ ((assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ◁ ((strandBlockOpenR X W Y Z).hom ▷ (((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z)) ≫ (𝟙 X ⊗ₘ assoc W Y Z)) ◁ ((strandBlockOpenR X W Y Z).inv ▷ (((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z))) ◁ ((braidNat (𝟙 X) (assoc W Y Z)).hom ▷ (((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z))) ◁ ((strandBlockOpenL X W Y Z).hom ▷ ((assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ (𝟙 X ⊗ₘ (braid Y W ⊗ₘ 𝟙 Z))) ◁ ((strandBlockOpenL X W Y Z).inv ▷ ((assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((braidNat (𝟙 X) (braid Y W ⊗ₘ 𝟙 Z)).hom ▷ ((assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((strandBlockOpenL X Y W Z).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z)) ◁ ((strandBlockOpenL X Y W Z).inv ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((braidNat (𝟙 X) (assocInv Y W Z)).hom ▷ (((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((strandBlockOpenR X Y W Z).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))) ◁ ((strandBlockOpenR X Y W Z).inv ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X))) ⊗≫
        (braidNat (𝟙 X) (𝟙 Y ⊗ₘ braid Z W)).hom ▷ ((assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ⊗≫
        (strandBlockOpenR X Y Z W).hom ▷ (((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) := ((triangleSlideRouteFirstFlat_moves₁ X Y Z W).trans ((triangleSlideRouteFirstFlat_moves₂ X Y Z W))).symm
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
