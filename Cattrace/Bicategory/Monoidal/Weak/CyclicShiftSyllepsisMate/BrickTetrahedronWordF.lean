import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronWordFRM2
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTetrahedronWordEnds
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickBraidNatSix
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideR
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideL
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideA
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAi

/-!
# BRK-T on words, the f-side: `triangleSlideSideLast` is the route "X passes f, then θ"

Region of the word-level tetrahedron brick of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand LA, 2026-12-02; CS's `BRIEF_LA_20261202.md`
§2 table "ROUTE LAST", §3 column f; interface `BrickTetrahedronWord`). `triangleSlideSideLast X Y Z W` is the landed slide `triangleSlideOpen X Y Z W`
(`X`'s block crossing passes the six letters of `f = YZ · YW · ZW`, closed) followed by the Yang–Baxter cell of the triangle under `− ⊗ X`, between the
two fully opened words. Here it is the ROUTE of seven moves on single crossings, in CS's elementary model
`[YBi(X;Z,W), F, F, YBi(X;Y,W), YBi(X;Y,Z), F, θ]` on `YZ·YW·ZW·XW·XZ·XY ↦ XY·XZ·XW·ZW·YW·YZ`:

| # | move | cell, in its slot | inside |
|---|---|---|---|
| 1 | `YBi(X;Z,W)`: `ZW·XW·XZ ↦ XZ·XW·ZW` | `tensorRightIso₆₆ (breenFramedIsoMirror X Z W).symm Y` | `strandSlideWhiskerRight X Z W Y` (letter `b_{Z,W} ⊗ Y`) |
| 2 | far: `ZW` past `XY` | `braidInterchange Z X W Y` | the same cell |
|   | frames: `X` passes `a•_{Z,W,Y}` | — | `strandSlideAssocInv X Z W Y` |
| 3 | far: `YW` past `XZ` | `(braidInterchange X Y Z W).symm` | `strandSlideWhiskerLeft X Z Y W` (letter `Z ⊗ b_{Y,W}`) |
| 4 | `YBi(X;Y,W)`: `YW·XW·XY ↦ XY·XW·YW` | `tensorLeftIso₆₆ Z (breenFramedIsoMirror X Y W).symm` | the same cell |
|   | frames: `X` passes `a_{Z,Y,W}` | — | `strandSlideAssoc X Z Y W` |
| 5 | `YBi(X;Y,Z)`: `YZ·XZ·XY ↦ XY·XZ·YZ` | `tensorRightIso₆₆ (breenFramedIsoMirror X Y Z).symm W` | `strandSlideWhiskerRight X Y Z W` (letter `b_{Y,Z} ⊗ W`) |
| 6 | far: `YZ` past `XW` | `braidInterchange Y X Z W` | the same cell |
|   | frames: `X` passes `a•_{Y,Z,W}` | — | `strandSlideAssocInv X Y Z W` |
| 7 | θ under `− ⊗ X`: `YZ·YW·ZW ↦ ZW·YW·YZ` | `tensorRightIso₆₆ (breenFramedIsoMirror Y Z W) X`, the LAST cell, no frame after it | — |

`triangleSlideRouteLast` is the `≪⊗≫`-chain of the six slide cells of `BrickStrandSlideCells`, each whiskered by the letters of `f` it has not
reached (under `X ⊗ −`, in front) and by those it has passed (under `− ⊗ X`, behind), and of the flip. Unfolding the four slide definitions gives the
flat route: the seven move cells in the slot forms and the order of the table, and between them frame cells only (`assocNat` / `assocInvNat` at one
crossing or at the slid letter with `tensorIdLeft` / `tensorIdRight`, `pentRev`, `pentVar₁`, `pentVar₂`, units and counits of `a ⊣ a•`).

**Proof of `triangleSlideSideLast_eq_route` (in words).** `strandBlockOpenL X P Q T`, `strandBlockOpenR X P Q T` are the two generic openings of
`b_{X,(P⊗Q)⊗T}`, `b_{X,P⊗(Q⊗T)}` into `L(X;P,Q,T)`, `R(X;P,Q,T)` (BrickStrandSlideCells).
1. (The slide across `f` splits into letter slides.) `triangleSlideOpen X Y Z W` is `braidNat (𝟙 X) f` (`braidNat_triangle_eq_Open`), i.e. its five
   unfusions `tensorLeftComp⁻¹`, the six letter slides `braidNat (𝟙 X) ℓ` for `ℓ = b_{Z,W} ⊗ Y`, `a•_{Z,W,Y}`, `Z ⊗ b_{Y,W}`, `a_{Z,Y,W}`,
   `b_{Y,Z} ⊗ W`, `a•_{Y,Z,W}` (last letter first; in `triangleSlideOpen` in the forms k1 `slideWhiskerRightFreeBreen X Z W Y`, k2
   `slideAssocInvFree X Z W Y`, k3 `slideWhiskerLeftFreeBreen X Z Y W`, k4 `(slideAssocFree X Z Y W).symm`, k5 `slideWhiskerRightFreeBreen X Y Z W`,
   k6 `slideAssocInvFree X Y Z W`, which are these letter slides by `braidNat_whiskerRight_eq_free` / `slideWhiskerRightFree_breen`,
   `braidNat_whiskerLeft_eq_free` / `slideWhiskerLeftFree_breen`, `braidNat_assoc_symm_eq_free`, `braidNat_assocInv_eq_free`), and five fusions
   `tensorRightComp`.
2. (Tensorators.) The five unfusions compose to `(tensorLeftComp₆ …)⁻¹` (the letter form `braidNat_id_comp₆`, BrickBraidNatSix) and cancel the fusion of
   `triangleSlideOpenSrc⁻¹`. Each fusion `tensorRightComp` acts on letters behind the block and commutes with the later slides
   (`whisker_exchange`); the five compose to `tensorRightComp₆` of `f`'s letters, which passes the flip — `tensorRightIso₆₆ θ X` is by definition
   `tensorRightIso₁₁ θ X` between `tensorRightComp₆` of `f`'s letters and `tensorRightComp₆⁻¹` of `g`'s — and the unfusion of `g`'s letters is the last
   cell of `triangleSlideOpenTgt`; so the flip comes out as `whiskerLeftIso (the nine letters) (tensorRightIso₆₆ θ X)` after the opening of the block,
   the last cell.
3. (Openings.) Between consecutive letter slides the block crossing `b_{X,Tᵢ}` is closed
   (`T₀ … T₆ = (W⊗Z)⊗Y, (Z⊗W)⊗Y, Z⊗(W⊗Y), Z⊗(Y⊗W), (Z⊗Y)⊗W, (Y⊗Z)⊗W, Y⊗(Z⊗W)`): insert the opening of `b_{X,Tᵢ}` and its inverse
   (`Iso.symm_self_id`; `strandBlockOpenL` for the left-nested `Tᵢ`, `strandBlockOpenR` for the right-nested). The closing before the first slide is
   that of `triangleSlideOpenSrc⁻¹` (`(strandBlockOpenL X W Z Y)⁻¹` under the six letters), the opening after the last that of
   `triangleSlideOpenTgt` (`strandBlockOpenR X Y Z W`). Each letter slide now stands between the inverse opening before it and the opening after it.
4. (The four slide identities.) Rewrite the six conjugated letter slides by `strandSlideWhiskerRight_eq X Z W Y` (BrickStrandSlideR),
   `strandSlideAssocInv_eq X Z W Y` (BrickStrandSlideAi), `strandSlideWhiskerLeft_eq X Z Y W` (BrickStrandSlideL), `strandSlideAssoc_eq X Z Y W`
   (BrickStrandSlideA), `strandSlideWhiskerRight_eq X Y Z W`, `strandSlideAssocInv_eq X Y Z W`, right to left: the six slide cells of the route.
No frame is compared outside the four slide identities.
**In Lean.** The ends in terms of the generic openings: `triangleSlideOpenSrc_eq`, `triangleSlideOpenTgt_eq` (BrickTetrahedronWordEnds);
steps 1–2: `braidNat_id_comp₆` (BrickBraidNatSix; the fusions already behind the slides) and the moves of `BrickTetrahedronWordFSM1`; step 3, read from the route:
the five cancellations of `BrickTetrahedronWordFRM1`, `M2`; step 4: six `rw`'s. The two sides then meet in the normal form (`⊗≫`-blocks on the fifteen letters).
Binder `[SymmetricMonoidalBicategoryWeak B]`. Mirror (BB): the mirror route.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- ROUTE LAST: `X` passes the six letters of `f` one by one, last letter first (`b_{Z,W} ⊗ Y`, `a•_{Z,W,Y}`, `Z ⊗ b_{Y,W}`, `a_{Z,Y,W}`, `b_{Y,Z} ⊗ W`,
`a•_{Y,Z,W}`), its three crossings staying single letters, then the triangle flips under `− ⊗ X`. -/
def triangleSlideRouteLast (X Y Z W : B) : triangleSlideWordSrc X Y Z W ≅ triangleSlideWordTgt X Y Z W :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) (strandSlideWhiskerRight X Z W Y) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)))
      (whiskerRightIso (strandSlideAssocInv X Z W Y) (((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W))
      (whiskerRightIso (strandSlideWhiskerLeft X Z Y W) ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)))
      (whiskerRightIso (strandSlideAssoc X Z Y W) (((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W))
      (whiskerRightIso (strandSlideWhiskerRight X Y Z W) ((assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ≪⊗≫
    whiskerRightIso (strandSlideAssocInv X Y Z W) (((braid Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X) ≫ (assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ≪⊗≫
    whiskerLeftIso (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X) (tensorRightIso₆₆ (breenFramedIsoMirror Y Z W) X) ≪⊗≫
    Iso.refl _

/-- **The f-side of BRK-T on words.** The landed slide of `X`'s block crossing across `f`, followed by the flip of the triangle on the right, between
the opened words, is ROUTE LAST. Proof in the module docstring. -/
theorem triangleSlideSideLast_eq_route (X Y Z W : B) : triangleSlideSideLast X Y Z W = triangleSlideRouteLast X Y Z W := by
  have hflip : tensorRightIso₆₆ (breenFramedIsoMirror Y Z W) X =
      tensorRightComp₆ (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y) X ≪≫
        tensorRightIso₁₁ (breenFramedIsoMirror Y Z W) X ≪≫
        (tensorRightComp₆ (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y) X).symm := rfl
  unfold triangleSlideSideLast triangleSlideRouteLast
  rw [triangleSlideOpenSrc_eq, triangleSlideOpenTgt_eq, ← braidNat_triangle_eq_Open, braidNat_id_comp₆, hflip,
    strandSlideWhiskerRight_eq X Z W Y,
    strandSlideAssocInv_eq X Z W Y,
    strandSlideWhiskerLeft_eq X Z Y W,
    strandSlideAssoc_eq X Z Y W,
    strandSlideWhiskerRight_eq X Y Z W,
    strandSlideAssocInv_eq X Y Z W]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y)) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y))) ◁ ((strandBlockOpenL X W Z Y).inv) ⊗≫
        (tensorLeftComp₆ X (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y)).hom ▷ (braid X ((W ⊗ Z) ⊗ Y)) ⊗≫
        (tensorLeftComp₆ X (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y)).inv ▷ (braid X ((W ⊗ Z) ⊗ Y)) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((braidNat (𝟙 X) (braid Z W ⊗ₘ 𝟙 Y)).hom) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W))) ◁ ((braidNat (𝟙 X) (assocInv Z W Y)).hom ▷ (((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W)) ◁ ((braidNat (𝟙 X) (𝟙 Z ⊗ₘ braid Y W)).hom ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W))) ◁ ((braidNat (𝟙 X) (assoc Z Y W)).hom ▷ (((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W)) ◁ ((braidNat (𝟙 X) (braid Y Z ⊗ₘ 𝟙 W)).hom ▷ ((assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        (braidNat (𝟙 X) (assocInv Y Z W)).hom ▷ (((braid Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X) ≫ (assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
        (braid X (Y ⊗ (Z ⊗ W))) ◁ ((tensorRightComp₆ (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y) X).hom) ⊗≫
        (braid X (Y ⊗ (Z ⊗ W))) ◁ ((tensorRightIso₁₁ (breenFramedIsoMirror Y Z W) X).hom) ⊗≫
        (strandBlockOpenR X Y Z W).hom ▷ ((((𝟙 Y ⊗ₘ braid Z W) ≫ assocInv Y W Z ≫ (braid Y W ⊗ₘ 𝟙 Z) ≫ assoc W Y Z ≫ (𝟙 W ⊗ₘ braid Y Z) ≫ assocInv W Z Y) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X) ◁ ((tensorRightComp₆ (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y) X).inv) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y)) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y))) ◁ ((strandBlockOpenL X W Z Y).inv) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((braidNat (𝟙 X) (braid Z W ⊗ₘ 𝟙 Y)).hom) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W))) ◁ ((braidNat (𝟙 X) (assocInv Z W Y)).hom ▷ (((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W)) ◁ ((braidNat (𝟙 X) (𝟙 Z ⊗ₘ braid Y W)).hom ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W))) ◁ ((braidNat (𝟙 X) (assoc Z Y W)).hom ▷ (((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W)) ◁ ((braidNat (𝟙 X) (braid Y Z ⊗ₘ 𝟙 W)).hom ▷ ((assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        (braidNat (𝟙 X) (assocInv Y Z W)).hom ▷ (((braid Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X) ≫ (assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
        (strandBlockOpenR X Y Z W).hom ▷ ((assocInv Y Z W ⊗ₘ 𝟙 X) ≫ ((braid Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X) ≫ (assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X) ◁ ((tensorRightComp₆ (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X) ◁ ((tensorRightIso₁₁ (breenFramedIsoMirror Y Z W) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X) ◁ ((tensorRightComp₆ (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y) X).inv) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) := (triangleSlideSideLastFlat_moves₁ X Y Z W)
    _ = 𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y)) ≫ assocInv X (W ⊗ Z) Y ≫ (assocInv X W Z ⊗ₘ 𝟙 Y) ≫ ((braid X W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (assoc W X Z ⊗ₘ 𝟙 Y) ≫ ((𝟙 W ⊗ₘ braid X Z) ⊗ₘ 𝟙 Y) ≫ (assocInv W Z X ⊗ₘ 𝟙 Y) ≫ assoc (W ⊗ Z) X Y ≫ (𝟙 (W ⊗ Z) ⊗ₘ braid X Y) ≫ assocInv (W ⊗ Z) Y X) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y) ≫ (𝟙 X ⊗ₘ (braid Z W ⊗ₘ 𝟙 Y))) ◁ ((strandBlockOpenL X W Z Y).inv) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((braidNat (𝟙 X) (braid Z W ⊗ₘ 𝟙 Y)).hom) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((strandBlockOpenL X Z W Y).hom ▷ (((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ≫ (𝟙 X ⊗ₘ assocInv Z W Y)) ◁ ((strandBlockOpenL X Z W Y).inv ▷ (((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W))) ◁ ((braidNat (𝟙 X) (assocInv Z W Y)).hom ▷ (((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W))) ◁ ((strandBlockOpenR X Z W Y).hom ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W) ≫ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W))) ◁ ((strandBlockOpenR X Z W Y).inv ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W)) ◁ ((braidNat (𝟙 X) (𝟙 Z ⊗ₘ braid Y W)).hom ▷ ((assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W)) ◁ ((strandBlockOpenR X Z Y W).hom ▷ (((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Z Y W)) ◁ ((strandBlockOpenR X Z Y W).inv ▷ (((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W))) ◁ ((braidNat (𝟙 X) (assoc Z Y W)).hom ▷ (((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W))) ◁ ((strandBlockOpenL X Z Y W).hom ▷ ((assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W))) ◁ ((strandBlockOpenL X Z Y W).inv ▷ ((assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W)) ◁ ((braidNat (𝟙 X) (braid Y Z ⊗ₘ 𝟙 W)).hom ▷ ((assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W)) ◁ ((strandBlockOpenL X Y Z W).hom ▷ (((braid Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X) ≫ (assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y Z W)) ◁ ((strandBlockOpenL X Y Z W).inv ▷ (((braid Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X) ≫ (assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X))) ⊗≫
        (braidNat (𝟙 X) (assocInv Y Z W)).hom ▷ (((braid Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X) ≫ (assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
        (strandBlockOpenR X Y Z W).hom ▷ ((assocInv Y Z W ⊗ₘ 𝟙 X) ≫ ((braid Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X) ≫ (assoc Z Y W ⊗ₘ 𝟙 X) ≫ ((𝟙 Z ⊗ₘ braid Y W) ⊗ₘ 𝟙 X) ≫ (assocInv Z W Y ⊗ₘ 𝟙 X) ≫ ((braid Z W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X) ◁ ((tensorRightComp₆ (assocInv Y Z W) (braid Y Z ⊗ₘ 𝟙 W) (assoc Z Y W) (𝟙 Z ⊗ₘ braid Y W) (assocInv Z W Y) (braid Z W ⊗ₘ 𝟙 Y) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X) ◁ ((tensorRightIso₁₁ (breenFramedIsoMirror Y Z W) X).hom) ⊗≫
        (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X) ◁ ((tensorRightComp₆ (𝟙 Y ⊗ₘ braid Z W) (assocInv Y W Z) (braid Y W ⊗ₘ 𝟙 Z) (assoc W Y Z) (𝟙 W ⊗ₘ braid Y Z) (assocInv W Z Y) X).inv) ⊗≫
        𝟙 (assocInv X Y (Z ⊗ W) ≫ (braid X Y ⊗ₘ 𝟙 (Z ⊗ W)) ≫ assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assocInv X Z W) ≫ (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)) ≫ (𝟙 Y ⊗ₘ assocInv Z W X) ≫ assocInv Y (Z ⊗ W) X ≫ ((𝟙 Y ⊗ₘ braid Z W) ⊗ₘ 𝟙 X) ≫ (assocInv Y W Z ⊗ₘ 𝟙 X) ≫ ((braid Y W ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 X) ≫ (assoc W Y Z ⊗ₘ 𝟙 X) ≫ ((𝟙 W ⊗ₘ braid Y Z) ⊗ₘ 𝟙 X) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X)) := ((triangleSlideRouteLastFlat_moves₁ X Y Z W).trans ((triangleSlideRouteLastFlat_moves₂ X Y Z W))).symm
    _ = _ := by bicategory

end BraidedMonoidalBicategory
end Cattrace
