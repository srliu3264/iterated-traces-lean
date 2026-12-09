import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence
import Cattrace.Bicategory.Monoidal.SlotUnitForms.LunitTensor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageUnit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideHelpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpNaturality

/-!
# L1 (the bundle jump), Stage III — frozen statement file (farm-out 2)

C4, C5, C6 proved by G2 (text protocol).

Frozen 08:05Z with C5 (`stageIII_merge`), C4 (`stageIII_lunitBundle`), C6 (`stageIII_tu_eq`). The definitions are copies of the JumpBundle v2 scratch
(`lean/.sandbox/G3/SlotUnitForms/JumpHex_L1pp.lean`, same names, same namespace); do not change a statement — report a
wrong orientation instead. C5 first; C4 goes with U1 (`lunitInvTensor_tensor`, LunitTensor); C6 is the tu path equality.

**Route for C5 (`stageIII_merge`).** `IsModif n n' θ θ'` unfolds to `x ◁ θ ≫ n'.hom = n.hom ≫ θ' ▷ y`. Both squares and
both moves are coherence of the monoidal bicategory around the one hexagon `hexRVar₁ (z₁⊗z₂) u t` whiskered by `U_T`
(below: inside `mergeUnder₂`, as `trWhisk (hexRVar₁ _ u t).symm _` after its `rebr`; above: the `trWhisk (hexRVar₁ …).symm`
atom of `s1tPostTail`).
1. Split at the hexagon: `θ = c₁ ≫ (hex⁻¹ whiskered) ≫ c₂`, `θ' = c₁' ≫ (hex⁻¹ whiskered) ≫ c₂'`.
2. Every coherence piece equals a `rebr` (ThreeFoldBraidCompat/Words.lean: `rebr_trans`, `rebr_compL`, `rebr_compR`,
   `rebr_whiskerL`, `rebr_whiskerR`, `rebr_eq_cell`; Jump.lean: `pentagonator_eq_rebr`, `assocUnit_eq_rebr`,
   `assocCounit_eq_rebr`, `assocNat_id_id_eq_rebr`, `braidNat_id_eq_rebr`, `tensorLeftComp_eq_rebr`,
   `tensorRightComp_eq_rebr`, `associator_eq_rebr`, `leftUnitor_eq_rebr`, `rightUnitor_eq_rebr`, `mapId_eq_rebr`,
   `hexRVar₁_eq_rebr_hexAt`, and the `assoc_*_eq_rebr` / `lunit_*_eq_rebr` families). The squares `sqLeft`, `sqMid`,
   `pentSq`, `pentSq'`, `pentSq''`, `sqIdLeft`, `sqIdRightZ`, the `S`-square inside `sqC3rest` and `sqEnd`'s
   `bundleRebr` are such pieces. The letters carrying `S` and `L•` (`tensorIdRight`, `assocNat S U U`,
   `assocInvNat S U U`, `blockInterchange S a`, `lunitInvNaturality a`, `lunitInvTensor`, `srcBottomPast`) are mates of
   each other: `assocInvNat_inv_eq` (TriangleCoherence), `srcBottomPast_eq_compNat` (SlotUnitForms.lean:538),
   `assoc_right_triangle'` (Jump), `assoc_left_triangle'` (JumpBundle).
3. **Risk**: `assocNat_id_id_eq_rebr` covers `assocNat (𝟙 _) v (𝟙 _)` (moving cell in the middle); `sqLeft t T X` uses
   `assocNat X (𝟙 t) (𝟙 T)` (first position): look for a first-position lemma, else prove one (`assocNat_natural`).
4. The hexagon block is the same letters on both sides at the bracketing `((z₁⊗z₂) ⊗ (u⊗t)) ⊗ T`; the modification of the
   trivial square `λ_ ≪≫ (ρ_).symm` by one move on both sides is whisker naturality.

**Proof route (as proved), C4 (`stageIII_lunitBundle`).** `stageIII_lunitBundle_core`: `pentMate₃ I u t T` whiskered by
`a_{I,u⊗t,T} ⊙ (U_I ⊗ a_{u,t,T})`, preceded by the inverse counits of `a_{I,u,t⊗T}`, `a_{I⊗u,t,T}` and the inverse
pentagonator, is the inverse counit of `a_{I,u⊗t,T}` (interchange, the composite adjunction cancels by
`compAdjunction_zigzag_cancel`, `π ⊙ π⁻¹` and the whiskered counit cancel). Then U1 (`lunitInvTensor_tensor`) trades the
move `trComp₂₁ (lunitInvTensor' u t).symm T` against `(lunitInvTensor (u⊗t) T).inv` of `sqLunitBundle`, and `bicategory`.

**Proof route (as proved), C5 (`stageIII_merge`).** Six `IsModif` steps composed by `IsModif.comp` (`c5_total`), the two
moves then identified with `stageIIIMergeTu`/`stageIIIMergeUt` by `simp` and `bicategory` (`c5_Tu_eq`, `c5_Ut_eq`):
(0) `sqAfterC4` re-associated to `compNat Σ Zn` with `Σ = compNat sqLunitBundle (S-letter square)` (`IsModif.associator`);
(1) `Zn` to the bookkeeping square before the hexagon, by the moves below/above written as formal cells
(`c5_cBotMove`, `c5_cTopMove`; `Cell.eval_unique`, `c5_P1`); (2) the hexagon step (`c5_hex_step`, whisker naturality of
the trivial square); (3) the slide (`c5_slide`): `Σ = N ≪≫ c5_Pi`-regrouping (`c5_Sigma_eq`), `c5_Pi` is the unit `c5_EJ`
followed by `c5_J⁻¹` (`c5_Pi_J`), one `whisker_exchange`; (4) the `W`-step: the square after the hexagon with the unit
absorbed is the `κ`-square of the carry followed by `c5_Q₂` (`Cell.eval_unique`, `c5_PW`); (5) `compNat N (compNat κ Q₂)`
re-associated to `sqEnd = compNat (srcBottomPast S a) c5_Q₂` (`c5_sqEnd_eq`, `srcBottomPast_eq_compNat`). The `S`-letters:
`c5_carry_mate`, `c5_Sigma_eq`, `c5_Pi_J` (`assocInvNat_inv_eq`, `assoc_left_triangle`). The pentagon squares `pentSq'`,
`pentSq''` are the cells `c5_cPentP`, `c5_cPentPP` (`c5_eval_*`, the `hom`-level `Cell.eval` calculus). Axioms: standard plus
`sorryAx` through the bookkeeping node (`threeFoldBraid_quasistrictBookkeeping`, `Cell.eval_unique`), which the statement's
`rebr`s already carry.

**Proof route (as proved), C6 (`stageIII_tu_eq`).** `jumpUnderStrand_eq` (the fourth move as the whiskered jump
`jumpUnderCellR`), `jumpUnderStrand_eq_jusUTail` (moves 2–7 of `jumpUnderStrand u (t⊗T) S` with the letter
`U_u ⊗ a_{z₁,z₂,t⊗T}` left aside), the generic exchange blocks `c6_block*`/`c6_cancel*` (moves on disjoint letters
commute, `whisker_exchange`), the bookkeeping cell `c6TailCell` for `rebr (wTailIII …) (wMergeSrc …)` (`c6_rebr_hom`,
`rebr_eq_cell`), then `bicategory`; `sorryAx` only through `rebr_eq_cell`.

-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

/-!
**Route for C6 (`stageIII_tu_eq`).** `totalMoveTu = stageIMoveTu ≫ stageIIMoveTu ≫ stageIIIMoveTu` is the strand side's
chain `tlComp₁₂ u (jumpUnderStrand t T S) ≪≫ (jumpUnderStrand u (t⊗T) S ▷ᵢ _ ≪≫ α_) ≪≫ _ ◁ᵢ mergeUnder₂` with its moves
in another order. Unfold `jumpUnderStrand_eq` (the scratch's statement of `jumpUnderStrand` as its seven moves: in the
library as `jumpUnderStrand`'s definition in NecklaceMoves.lean l.447), `tlComp₁₂`, `bicategoricalIsoComp` and the
`BicategoricalCoherence.*_iso` lemmas. Stage I's move is `tlComp₁₂ u` of moves 1–3 of `jumpUnderStrand t T S`; Stage II's
is move 4 under `u`, then `tlComp₁₂ u (lunitInvTensor t T)` with `middleTwoUnitorRev' u (t⊗T)` (moves 5 under `u`, 2 of
`jumpUnderStrand u (t⊗T) S`), then `tlComp₂₂ u (assocInvNat S U U).symm, tensorIdRight` with `assocNat (𝟙 u) S U` (moves 6
under `u`, 3), then move 4 (`jumpUnderCellR (t⊗T) u S`); Stage III's is moves 5–7 of `jumpUnderStrand u (t⊗T) S`
(`lunitInvTensor u (t⊗T)`, `assocInvNat S U_u U_{t⊗T}` with `tensorIdRight`, `assocUnit z₁ z₂ (u⊗(t⊗T))`) and the merge.
Differences from the chain: (i) move 2 of `jumpUnderStrand u (t⊗T) S` precedes move 6 of `jumpUnderStrand t T S` under
`u` — disjoint letters, `whisker_exchange`; (ii) the chain inserts the pair `U_u ⊗ (a_{z₁,z₂,t⊗T} ⊙ a•_{z₁,z₂,t⊗T})` as move
7 of `jumpUnderStrand t T S` (under `u`) before `jumpUnderStrand u (t⊗T) S`, while `stageIIIMergeTu` inserts it inside
`rebr (wTailIII …) (wMergeSrc …)` at the end — the pair commutes past moves 1–7 of `jumpUnderStrand u (t⊗T) S`
(they touch letters 1–3 only), `whisker_exchange` again, then `rebr` uniqueness (`rebr_eq_cell`, `tensorLeftComp_eq_rebr`,
`assocUnit_eq_rebr`) for the pair/`tensorLeftComp` bookkeeping; (iii) the rest is associators and unitors:
`bicategory`. Work on the flat form (`simp only [Iso.trans_hom, whiskerLeftIso_hom, …, Category.assoc]`), cut at the two
`jumpUnderCellR` atoms (the same on both sides), and compare the three coherence segments between them.
-/


/-- The crossing of the bundle `u ⊗ t` (after `a•_{u,t,T}`) rebracketed to the stacked block crossing: a `rebr` on the
block word `(u t)`. -/
def bundleRebr (z₁ z₂ u t : B) (Tw : Obj B) :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) ≫
        (crossUnder z₁ z₂ (u ⊗ t) Tw.eval ≫ assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval))) ≅
      crossBlock₂T z₁ z₂ u t Tw.eval :=
  rebr (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assocInv (.atom u) (.atom t) Tw)))
      (.comp (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t)) Tw)
        (.assoc (.atom u) (.atom t) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw)))))
    (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw
      (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t))))

/-- `a•_{u,t,T}` past the insertion of `S` (`srcBottomPast`), then the crossing of the bundle rebracketed to the stacked
block crossing (`bundleRebr`). -/
def bundleBook₂ (u t : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    assocInv u t Tw.eval ≫ ((srcIns ((u ⊗ t) ⊗ Tw.eval) S ≫ crossUnder z₁ z₂ (u ⊗ t) Tw.eval) ≫
        assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval))) ≅
      srcIns (u ⊗ (t ⊗ Tw.eval)) S ≫ crossBlock₂T z₁ z₂ u t Tw.eval :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (srcBottomPast S (assocInv u t Tw.eval))
      (crossUnder z₁ z₂ (u ⊗ t) Tw.eval ≫ assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval))) ≪⊗≫
    whiskerLeftIso (srcIns (u ⊗ (t ⊗ Tw.eval)) S) (bundleRebr z₁ z₂ u t Tw)

/-- Atoms 22–35 of `s1tPost`: the five braid letters merged under `⊗ U_T`, the hexagon `hexRVar₁ Z u t ⊗ U_T` backwards,
`tensorIdRight S u t ⊗ U_T`. -/
def s1tPostTail (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :=
    (α_ (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) (((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 T)) ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)).hom ▷ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ (α_ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 T) ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)).hom) ▷ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv (z₁ ⊗ z₂) u t) (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) T).hom) ▷ (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (α_ (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) (((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)) (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)).hom ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ (α_ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)).hom) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) (assoc u (z₁ ⊗ z₂) t) T).hom) ▷ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (α_ (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) (((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ ((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)) ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T)).hom ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ (α_ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T)).hom) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ (tensorRightComp ((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t) (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) T).hom) ▷ (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫
    (α_ (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) (((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t) ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T)) (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)).hom ≫
    (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ (α_ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t) ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 T) (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)).hom ≫
    (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ (tensorRightComp (((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t) ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t)) (assocInv u t (z₁ ⊗ z₂)) T).hom ≫
    (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ ((S ⊗ₘ 𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ (trWhisk (hexRVar₁ (z₁ ⊗ z₂) u t ≪≫ (((Iso.refl (assocInv (z₁ ⊗ z₂) u t) ▷ᵢ ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫ assoc u (z₁ ⊗ z₂) t ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ≫ assocInv u t (z₁ ⊗ z₂)) ≪≫ (α_ (assocInv (z₁ ⊗ z₂) u t) (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) (assoc u (z₁ ⊗ z₂) t ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ≫ assocInv u t (z₁ ⊗ z₂))).symm) ≪≫ (α_ (assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) (assoc u (z₁ ⊗ z₂) t) ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ≫ assocInv u t (z₁ ⊗ z₂))).symm) ≪≫ (α_ ((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t) (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) (assocInv u t (z₁ ⊗ z₂))).symm) ≪≫ Iso.refl ((((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t)) ≫ assoc u (z₁ ⊗ z₂) t) ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t)) ≫ assocInv u t (z₁ ⊗ z₂))) T).inv ≫
    (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ◁ (trWhisk (tensorIdRight S u t) T).hom ▷ (braid (z₁ ⊗ z₂) (u ⊗ t) ⊗ₘ 𝟙 T)

section SquareFamilies

variable (u t T : B)


end SquareFamilies

section StageIIPaste

variable (u t T z₁ z₂ : B)


/-- The tail squares riding along Stage II: the pentagon square of `a_{t,Z,T}` and the square of `U_t ⊗ a_{z₁,z₂,T}`. -/
abbrev sqTail := compNat (pentSq u t (z₁ ⊗ z₂) T) (slotKappa u t (assoc z₁ z₂ T)).symm

/-- The connector-only square of `a•_{u,t,Z} ⊗ U_T` with the tail. -/
abbrev sqRest :=
  compNat (sqIdLeft (assoc u (t ⊗ (z₁ ⊗ z₂)) T) (assocCounitWhisk u t (z₁ ⊗ z₂) T)) (sqTail u t T z₁ z₂)

end StageIIPaste

section SqOf

variable {X Y Z Z' : B}


/-- The square whose book is `e`: `e` whiskered by `a`, then the unit of `a ⊣ a•` cancelled. -/
def sqOf {s : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z')} {t : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z'}
    (e : s ≅ assocInv X Y Z ≫ (t ≫ assoc X Y Z')) : assoc X Y Z ≫ s ≅ t ≫ assoc X Y Z' :=
  whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (assocUnit X Y Z).symm _ ≪≫ λ_ _

end SqOf

section EndSquare

variable (u t : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)


/-- The square at the end of L1: the strand side's final word `ins_{u⊗(t⊗T)} S ⊙ crossBlock₂T` against the bundle's
`ins_{(u⊗t)⊗T} S ⊙ cross_{u⊗t}`, the square of `bundleBook₂`. -/
abbrev sqEnd : assoc u t Tw.eval ≫ (srcIns (u ⊗ (t ⊗ Tw.eval)) S ≫ crossBlock₂T z₁ z₂ u t Tw.eval) ≅
    (srcIns ((u ⊗ t) ⊗ Tw.eval) S ≫ crossUnder z₁ z₂ (u ⊗ t) Tw.eval) ≫ assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval)) :=
  sqOf (bundleBook₂ u t Tw S).symm

end EndSquare

section StageIIISquares

variable (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)


/-- The unit of `a_{I,u,t⊗T} ⊣ a•_{I,u,t⊗T}` as a square: `a•` below, nothing above. -/
def sqCounitI : (assoc (unitObj B ⊗ u) t T ≫ assoc (unitObj B) u (t ⊗ T)) ≫ assocInv (unitObj B) u (t ⊗ T) ≅
    𝟙 _ ≫ assoc (unitObj B ⊗ u) t T :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (assocUnit (unitObj B) u (t ⊗ T)).symm ≪≫ ρ_ _ ≪≫ (λ_ _).symm

/-- The `L•`-letter square of Stage III: `L•_{u⊗(t⊗T)}` below against `(L•_u ⊗ U_t) ⊗ U_T` above, the square
`sqLeft t T L•_u` moved along `lunitInvTensor u (t⊗T)` (the counit of `a_{I,u,t⊗T}` inserted). -/
def sqLunit : assoc u t T ≫ lunitInv (u ⊗ (t ⊗ T)) ≅
    ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ (assoc (unitObj B ⊗ u) t T ≫ assoc (unitObj B) u (t ⊗ T)) :=
  whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ (assocCounit (unitObj B) u (t ⊗ T)).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (lunitInvTensor u (t ⊗ T)).symm _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (sqLeft t T (lunitInv u)) _ ≪≫ α_ _ _ _

/-- `a•_{Z,u,t} ⊗ U_T` taken out of the vertical `(a•_{Z,u,t} ⊗ U_T) ⊙ a_{Z⊗u,t,T}` as a letter above. -/
def sqIdRightZ : ((assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 T) ≫ assoc ((z₁ ⊗ z₂) ⊗ u) t T) ≫ 𝟙 _ ≅
    (assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 T) ≫ assoc ((z₁ ⊗ z₂) ⊗ u) t T :=
  ρ_ _

/-- The naturality of `L•` at `a_{u,t,T}` as a square. -/
def sqLunitNat : assoc u t T ≫ lunitInv (u ⊗ (t ⊗ T)) ≅ lunitInv ((u ⊗ t) ⊗ T) ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T) :=
  lunitInvNaturality (assoc u t T)

/-- The counit of `a_{I,u⊗t,T} ⊣ a•_{I,u⊗t,T}` as a square: nothing below, `a•` above. -/
abbrev sqCounitUT : (𝟙 (unitObj B) ⊗ₘ assoc u t T) ≫ 𝟙 _ ≅
    assocInv (unitObj B) (u ⊗ t) T ≫ (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T)) :=
  sqIdLeft _ (assocCounit (unitObj B) (u ⊗ t) T).symm

/-- The bundle's `L•`-letter square: `L•_{u⊗(t⊗T)}` below against `L•_{u⊗t} ⊗ U_T` above, with the vertical
`a_{I,u⊗t,T} ⊙ (U_I ⊗ a_{u,t,T})` on the right: the naturality of `L•`, the counit, `lunitInvTensor (u⊗t) T`. -/
def sqLunitBundle : assoc u t T ≫ lunitInv (u ⊗ (t ⊗ T)) ≅
    (lunitInv (u ⊗ t) ⊗ₘ 𝟙 T) ≫ (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T)) :=
  whiskerLeftIso _ (ρ_ _).symm ≪≫ compNat (sqLunitNat u t T) (sqCounitUT u t T) ≪≫
    whiskerRightIso (lunitInvTensor (u ⊗ t) T).symm _

/-- The inner part of `sqC3after`: the `S`-square against `a_{u,t,T}` and `pentSq'' Z u t T`. -/
def sqC3rest : (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T)) ≫
      ((S ⊗ₘ 𝟙 (u ⊗ (t ⊗ T))) ≫ assocInv (z₁ ⊗ z₂) u (t ⊗ T)) ≅
    (((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 T) ≫ 𝟙 _) ≫ ((assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 T) ≫ assoc ((z₁ ⊗ z₂) ⊗ u) t T) :=
  compNat
    (squarePaste
      (whiskerLeftIso (assoc (unitObj B) (u ⊗ t) T) (tensorIdRight S (u ⊗ t) T).symm ≪≫
        (assocNat S (𝟙 (u ⊗ t)) (𝟙 T)).symm ≪≫
        whiskerRightIso (trWhisk (tensorIdRight S u t).symm T) (assoc (z₁ ⊗ z₂) (u ⊗ t) T))
      (blockInterchange S (assoc u t T)))
    (pentSq'' (z₁ ⊗ z₂) u t T ≪≫ (λ_ _).symm)

/-- The coherence squares after the `S`-letter: the braid letters, the pentagon squares, the unit, `κ`. -/
abbrev sqBraidRest (z₁ z₂ : B) :=
  compNat (sqLeft t T (braid (z₁ ⊗ z₂) u)) (compNat (pentSq' u (z₁ ⊗ z₂) t T)
    (compNat (sqMid u T (braid (z₁ ⊗ z₂) t)) (sqRest u t T z₁ z₂)))

/-- The square after C4: the bundle's `L•`-letter, `sqC3rest`, `a•_{Z,u,t} ⊗ U_T`, the coherence squares. -/
abbrev sqAfterC4 :=
  compNat (sqLunitBundle u t T) (compNat (sqC3rest u t T S) (compNat (sqIdRightZ u t T) (sqBraidRest u t T z₁ z₂)))

/-- Moves 5–7 of `jumpUnderStrand w T S` and its final coherence: `lunitInvTensor w T`, `a•_{I,w,T}` past
`(S ⊗ U_w) ⊗ U_T` (`assocInvNat`, `tensorIdRight`), the unit of `a_{z₁,z₂,w⊗T}`. -/
def jusTail (w : B) :=
  whiskerRightIso (lunitInvTensor w T)
      (((S ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 T) ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
    whiskerLeftIso (lunitInv (w ⊗ T))
      (whiskerRightIso ((assocInvNat S (𝟙 w) (𝟙 T)).symm ≪≫ whiskerRightIso (tensorIdRight S w T) (assocInv (z₁ ⊗ z₂) w T))
        ((braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T))) ≪⊗≫
    whiskerLeftIso (lunitInv (w ⊗ T)) (whiskerLeftIso (S ⊗ₘ 𝟙 (w ⊗ T))
      (whiskerRightIso (assocUnit z₁ z₂ (w ⊗ T))
        (assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)))) ≪⊗≫
    (Iso.refl ((lunitInv (w ⊗ T) ≫ (S ⊗ₘ 𝟙 (w ⊗ T)) ≫ assoc z₁ z₂ (w ⊗ T)) ≫ crossUnder z₁ z₂ w T))

/-- Conjugating a whiskered 2-cell by an invertible 2-cell on the left factor: `n⁻¹ ▷ h ; g ◁ θ ; n ▷ i = f ◁ θ`
(the interchange law and `n⁻¹ ; n = 𝟙`). -/
theorem whiskerLeft_conj_iso {C : Type*} [Bicategory C] {P R Z : C} {f g : P ⟶ R} (n : g ≅ f) {h i : R ⟶ Z}
    (θ : h ⟶ i) : n.inv ▷ h ≫ g ◁ θ ≫ n.hom ▷ i = f ◁ θ := by
  rw [whisker_exchange, inv_hom_whiskerRight_assoc]

/-- The unit of an adjoint equivalence inserted after an iso `P : p ≅ s ≫ q` has been undone: `𝟙 ◁ P⁻¹ ; η ▷ p` is `P⁻¹`
moved under `s` through the inverse counit (the left triangle identity). -/
theorem unit_whiskerRight_eq_counit_inv {C : Type*} [Bicategory C] {a b c : C} {s : a ⟶ b} {t : b ⟶ a}
    (η : 𝟙 a ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 b)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) {q : b ⟶ c} {p : a ⟶ c}
    (P : p ≅ s ≫ q) :
    𝟙 a ◁ P.inv ≫ η.hom ▷ p = 𝟙 _ ⊗≫ s ◁ ((λ_ q).inv ≫ ε.inv ▷ q ≫ (α_ t s q).hom ≫ t ◁ P.inv) ⊗≫ 𝟙 _ := by
  have tri' : η.hom ▷ s = (λ_ s).hom ≫ (ρ_ s).inv ≫ s ◁ ε.inv ≫ (α_ s t s).inv := by
    rw [← cancel_mono ((α_ s t s).hom ≫ s ◁ ε.hom), tri]
    simp
  rw [whisker_exchange]
  calc η.hom ▷ (s ≫ q) ≫ (s ≫ t) ◁ P.inv = 𝟙 _ ⊗≫ (η.hom ▷ s) ▷ q ⊗≫ (s ≫ t) ◁ P.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [tri']
        bicategory

/-- The composite zigzag of two adjoint equivalences `s₁ ⊣ t₁`, `s₂ ⊣ t₂` around a 2-cell `φ : s₁ ≫ s₂ ⟶ X`: inserting
`t₂ ≫ t₁ ≫ s₁ ≫ s₂` by the two inverse counits after `s₁ ≫ s₂`, applying `φ` to the inner copy and removing the outer copy
against `t₂ ≫ t₁` by the two inverse units is `φ` (the left triangle identity of the composite adjunction,
`compUnit₂_left_triangle`). -/
theorem compAdjunction_zigzag_cancel {C : Type*} [Bicategory C] {a b c : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c}
    {t₂ : c ⟶ b} (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c)
    (tri₁ : η₁.hom ▷ s₁ ≫ (α_ s₁ t₁ s₁).hom ≫ s₁ ◁ ε₁.hom = (λ_ s₁).hom ≫ (ρ_ s₁).inv)
    (tri₂ : η₂.hom ▷ s₂ ≫ (α_ s₂ t₂ s₂).hom ≫ s₂ ◁ ε₂.hom = (λ_ s₂).hom ≫ (ρ_ s₂).inv)
    {X : a ⟶ c} (φ : s₁ ≫ s₂ ⟶ X) :
    (s₁ ≫ s₂) ◁ (ε₂.inv ≫ t₂ ◁ ((λ_ s₂).inv ≫ ε₁.inv ▷ s₂ ≫ (α_ t₁ s₁ s₂).hom ≫ t₁ ◁ φ)) ⊗≫
        s₁ ◁ (η₂.inv ▷ (t₁ ≫ X)) ⊗≫ η₁.inv ▷ X = 𝟙 _ ⊗≫ φ ⊗≫ 𝟙 _ := by
  have tri := compUnit₂_left_triangle η₁ ε₁ η₂ ε₂ tri₁ tri₂
  have tri' : (s₁ ≫ s₂) ◁ (compCounit₂ ε₁ ε₂).inv ≫ (α_ _ _ _).inv ≫ (compUnit₂ η₁ η₂).inv ▷ (s₁ ≫ s₂) =
      (ρ_ (s₁ ≫ s₂)).hom ≫ (λ_ (s₁ ≫ s₂)).inv := by
    rw [← cancel_mono ((λ_ (s₁ ≫ s₂)).hom ≫ (ρ_ (s₁ ≫ s₂)).inv), Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id, ← tri, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_inv_hom]
  calc _ = 𝟙 _ ⊗≫ (s₁ ≫ s₂) ◁ (compCounit₂ ε₁ ε₂).inv ⊗≫
          (((s₁ ≫ s₂) ≫ (t₂ ≫ t₁)) ◁ φ ≫ (compUnit₂ η₁ η₂).inv ▷ X) ⊗≫ 𝟙 _ := by
        simp only [compCounit₂, compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
          Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ ((s₁ ≫ s₂) ◁ (compCounit₂ ε₁ ε₂).inv ≫ (α_ _ _ _).inv ≫ (compUnit₂ η₁ η₂).inv ▷ (s₁ ≫ s₂)) ⊗≫
          φ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = _ := by
        rw [tri']
        bicategory

/-- The core of C4: `pentMate₃ I u t T`, whiskered by `a_{I,u⊗t,T} ⊙ (U_I ⊗ a_{u,t,T})` and preceded by the inverse counits of
`a_{I,u,t⊗T}`, `a_{I⊗u,t,T}` and the inverse pentagonator inserted after `U_I ⊗ a_{u,t,T}`, is the inverse counit of
`a_{I,u⊗t,T}`: the counit insertions of `pentMate₁` commute past the inserted cells (interchange), the composite adjunction
`(a_{I⊗u,t,T} ⊙ a_{I,u,t⊗T}) ⊣ (a•_{I,u,t⊗T} ⊙ a•_{I⊗u,t,T})` cancels against its units (`compAdjunction_zigzag_cancel`), then
`π ⊙ π⁻¹` and the whiskered counit of `a_{I,u,t}` cancel. -/
theorem stageIII_lunitBundle_core :
    (𝟙 (unitObj B) ⊗ₘ assoc u t T) ◁
        ((assocCounit (unitObj B) u (t ⊗ T)).inv ≫ assocInv (unitObj B) u (t ⊗ T) ◁
          ((λ_ (assoc (unitObj B) u (t ⊗ T))).inv ≫
            (assocCounit (unitObj B ⊗ u) t T).inv ▷ assoc (unitObj B) u (t ⊗ T) ≫ (α_ _ _ _).hom ≫
            assocInv (unitObj B ⊗ u) t T ◁ (pentagonator (unitObj B) u t T).inv)) ⊗≫
      (pentMate₃ (unitObj B) u t T).hom ▷ (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T)) =
    𝟙 _ ⊗≫ (assocCounit (unitObj B) (u ⊗ t) T).inv ▷ (𝟙 (unitObj B) ⊗ₘ assoc u t T) ⊗≫ 𝟙 _ := by
  have hz := compAdjunction_zigzag_cancel (assocUnit (unitObj B ⊗ u) t T) (assocCounit (unitObj B ⊗ u) t T)
    (assocUnit (unitObj B) u (t ⊗ T)) (assocCounit (unitObj B) u (t ⊗ T))
    (assoc_left_triangle _ _ _) (assoc_left_triangle _ _ _) (pentagonator (unitObj B) u t T).inv
  calc _ = 𝟙 _ ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ assoc u t T) ◁
              ((assocCounit (unitObj B) u (t ⊗ T)).inv ≫ assocInv (unitObj B) u (t ⊗ T) ◁
                ((λ_ (assoc (unitObj B) u (t ⊗ T))).inv ≫
                  (assocCounit (unitObj B ⊗ u) t T).inv ▷ assoc (unitObj B) u (t ⊗ T) ≫ (α_ _ _ _).hom ≫
                  assocInv (unitObj B ⊗ u) t T ◁ (pentagonator (unitObj B) u t T).inv)) ≫
            (𝟙 (𝟙 (unitObj B) ⊗ₘ assoc u t T) ⊗≫
              (assocCounit (unitObj B) (u ⊗ t) T).inv ▷ (𝟙 (unitObj B) ⊗ₘ assoc u t T) ⊗≫
              assocInv (unitObj B) (u ⊗ t) T ◁
                ((whiskerRightEquivCounit (assocCounit (unitObj B) u t) T).inv ▷
                  (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
              (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ◁
                (pentagonator (unitObj B) u t T).hom ⊗≫
              𝟙 ((assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ≫
                (assoc (unitObj B ⊗ u) t T ≫ assoc (unitObj B) u (t ⊗ T)))) ▷
              (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T ≫
                (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
          (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ◁
            (assoc (unitObj B ⊗ u) t T ◁
                ((assocUnit (unitObj B) u (t ⊗ T)).inv ▷
                  (assocInv (unitObj B ⊗ u) t T ≫
                    (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
              (assocUnit (unitObj B ⊗ u) t T).inv ▷
                ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
          assocInv (unitObj B) (u ⊗ t) T ◁
            ((whiskerRightEquivCounit (assocCounit (unitObj B) u t) T).hom ▷
              (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫ 𝟙 _ := by
        simp only [pentMate₃, pentMate₁, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 (𝟙 (unitObj B) ⊗ₘ assoc u t T) ⊗≫
              (assocCounit (unitObj B) (u ⊗ t) T).inv ▷ (𝟙 (unitObj B) ⊗ₘ assoc u t T) ⊗≫
              assocInv (unitObj B) (u ⊗ t) T ◁
                ((whiskerRightEquivCounit (assocCounit (unitObj B) u t) T).inv ▷
                  (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
              (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ◁
                (pentagonator (unitObj B) u t T).hom ⊗≫
              𝟙 ((assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ≫
                (assoc (unitObj B ⊗ u) t T ≫ assoc (unitObj B) u (t ⊗ T)))) ▷ 𝟙 _ ⊗≫
          (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ◁
            ((assoc (unitObj B ⊗ u) t T ≫ assoc (unitObj B) u (t ⊗ T)) ◁
                ((assocCounit (unitObj B) u (t ⊗ T)).inv ≫ assocInv (unitObj B) u (t ⊗ T) ◁
                  ((λ_ (assoc (unitObj B) u (t ⊗ T))).inv ≫
                    (assocCounit (unitObj B ⊗ u) t T).inv ▷ assoc (unitObj B) u (t ⊗ T) ≫ (α_ _ _ _).hom ≫
                    assocInv (unitObj B ⊗ u) t T ◁ (pentagonator (unitObj B) u t T).inv)) ⊗≫
              assoc (unitObj B ⊗ u) t T ◁
                ((assocUnit (unitObj B) u (t ⊗ T)).inv ▷
                  (assocInv (unitObj B ⊗ u) t T ≫
                    (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
              (assocUnit (unitObj B ⊗ u) t T).inv ▷
                ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
          assocInv (unitObj B) (u ⊗ t) T ◁
            ((whiskerRightEquivCounit (assocCounit (unitObj B) u t) T).hom ▷
              (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit (unitObj B) (u ⊗ t) T).inv ▷ (𝟙 (unitObj B) ⊗ₘ assoc u t T) ⊗≫
          assocInv (unitObj B) (u ⊗ t) T ◁
            ((whiskerRightEquivCounit (assocCounit (unitObj B) u t) T).inv ▷
              (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
          (assocInv (unitObj B) (u ⊗ t) T ≫ (assocInv (unitObj B) u t ⊗ₘ 𝟙 T)) ◁
            ((pentagonator (unitObj B) u t T).hom ≫ (pentagonator (unitObj B) u t T).inv) ⊗≫
          assocInv (unitObj B) (u ⊗ t) T ◁
            ((whiskerRightEquivCounit (assocCounit (unitObj B) u t) T).hom ▷
              (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫ 𝟙 _ := by
        rw [hz]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit (unitObj B) (u ⊗ t) T).inv ▷ (𝟙 (unitObj B) ⊗ₘ assoc u t T) ⊗≫
          assocInv (unitObj B) (u ⊗ t) T ◁
            (((whiskerRightEquivCounit (assocCounit (unitObj B) u t) T).inv ≫
              (whiskerRightEquivCounit (assocCounit (unitObj B) u t) T).hom) ▷
              (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, whiskerLeft_id]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
        bicategory

/-- **(C4) Stage III, the bundle's `L•`-letter**: `(lunitInvTensor' u t).symm ⊗ U_T` on `((L•_u ⊗ U_t) ⊗ U_T) ⊙
(a_{I,u,t} ⊗ U_T)` turns `sqLunit` pasted with the pentagon square `π_{I,u,t,T}` into `sqLunitBundle`. This is U1
(`lunitInvTensor_tensor`, landed in `SlotUnitForms.LunitTensor`) in square form.
**Route.** Unfold `IsModif`, `compNat`, `sqLunit`, `sqLunitBundle`, `sqLeft`; the move `trComp₂₁ (lunitInvTensor' u t).symm T`
meets `(lunitInvTensor (u⊗t) T).inv` (inside `sqLunitBundle`): trade the pair for the coherence right-hand side of
`lunitInvTensor_tensor u t T` (whiskered); what remains relates `lunitInvTensor u (t⊗T)` and `assocCounit I u (t⊗T)`
(inside `sqLunit`), `lunitInvNaturality a`, `assocCounit I (u⊗t) T`, `pentagonator I u t T` and `sqLeft`'s
`assocNat (lunitInv u) U_t U_T`, `tensorIdRight (lunitInv u) t T`: mates (`assocInvNat_inv_eq`, `assoc_right_triangle'`,
`assoc_left_triangle'`), then `bicategory`. -/
theorem stageIII_lunitBundle :
    IsModif (compNat (sqLunit u t T) (ρ_ _ ≪≫ (pentagonator (unitObj B) u t T).symm)) (sqLunitBundle u t T)
      (ρ_ _).hom (trComp₂₁ (lunitInvTensor' u t).symm T).hom := by
  -- U1: the move meets `(lunitInvTensor (u ⊗ t) T).inv`; trade the pair for the coherence side of U1.
  have hU1 := congrArg Iso.hom (lunitInvTensor_tensor u t T)
  rw [Iso.trans_hom] at hU1
  unfold IsModif
  rw [(Iso.eq_comp_inv _).mpr hU1]
  simp only [sqLunitBundle, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_hom_inv_assoc, comp_whiskerRight]
  simp only [← Category.assoc]
  congr 1
  -- The unit of `a_{I⊗u,t,T}` after `π⁻¹` is the inverse counit under `a_{I⊗u,t,T}` (the left triangle identity).
  have hη := unit_whiskerRight_eq_counit_inv (assocUnit (unitObj B ⊗ u) t T) (assocCounit (unitObj B ⊗ u) t T)
    (assoc_left_triangle _ _ _) (pentagonator (unitObj B) u t T)
  -- The three pairs `assocNat`, `tensorIdRight`, `lunitInvTensor u (t⊗T)` conjugate the inserted cell: interchange.
  have hconj := whiskerLeft_conj_iso ((assocNat (lunitInv u) (𝟙 t) (𝟙 T)) ≪≫ whiskerLeftIso (assoc u t T) (tensorIdRight (lunitInv u) t T) ≪≫ whiskerLeftIso (assoc u t T) (lunitInvTensor u (t ⊗ T)))
    ((λ_ (assoc (unitObj B) u (t ⊗ T))).inv ≫ (assocCounit (unitObj B ⊗ u) t T).inv ▷ assoc (unitObj B) u (t ⊗ T) ≫ (α_ _ _ _).hom ≫ assocInv (unitObj B ⊗ u) t T ◁ (pentagonator (unitObj B) u t T).inv)
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, comp_whiskerRight,
    Category.assoc] at hconj
  have hcore := stageIII_lunitBundle_core u t T
  symm
  calc _ = 𝟙 _ ⊗≫ assoc u t T ◁ (lunitInv (u ⊗ (t ⊗ T)) ◁ (assocCounit (unitObj B) u (t ⊗ T)).inv) ⊗≫
          (assoc u t T ◁ (lunitInvTensor u (t ⊗ T)).inv) ▷ assoc (unitObj B) u (t ⊗ T) ⊗≫
          (assoc u t T ◁ (tensorIdRight (lunitInv u) t T).inv) ▷ assoc (unitObj B) u (t ⊗ T) ⊗≫
          (assocNat (lunitInv u) (𝟙 t) (𝟙 T)).inv ▷ assoc (unitObj B) u (t ⊗ T) ⊗≫
          ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ (𝟙 (((unitObj B ⊗ u) ⊗ t) ⊗ T) ◁ (pentagonator (unitObj B) u t T).inv ≫
            (assocUnit (unitObj B ⊗ u) t T).hom ▷ ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
          (assocNat (lunitInv u) (𝟙 t) (𝟙 T)).hom ▷ (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T)) ⊗≫
          (assoc u t T ◁ (tensorIdRight (lunitInv u) t T).hom) ▷ (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T)) ⊗≫
          (assoc u t T ◁ (lunitInvTensor u (t ⊗ T)).hom) ▷ (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T)) ⊗≫
          (lunitInvNaturality (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
          lunitInv ((u ⊗ t) ⊗ T) ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫ 𝟙 _ := by
        simp only [compNat, sqLunit, sqLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          bicategoricalIsoComp, Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc u t T ◁ (lunitInv (u ⊗ (t ⊗ T)) ◁ (assocCounit (unitObj B) u (t ⊗ T)).inv) ⊗≫
          ((assoc u t T ◁ (lunitInvTensor u (t ⊗ T)).inv) ▷ assoc (unitObj B) u (t ⊗ T) ≫
            (assoc u t T ◁ (tensorIdRight (lunitInv u) t T).inv) ▷ assoc (unitObj B) u (t ⊗ T) ≫
            (assocNat (lunitInv u) (𝟙 t) (𝟙 T)).inv ▷ assoc (unitObj B) u (t ⊗ T) ≫
            (((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B ⊗ u) t T) ◁ ((λ_ (assoc (unitObj B) u (t ⊗ T))).inv ≫ (assocCounit (unitObj B ⊗ u) t T).inv ▷ assoc (unitObj B) u (t ⊗ T) ≫ (α_ _ _ _).hom ≫ assocInv (unitObj B ⊗ u) t T ◁ (pentagonator (unitObj B) u t T).inv) ≫
            (assocNat (lunitInv u) (𝟙 t) (𝟙 T)).hom ▷ (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T)) ≫
            (assoc u t T ◁ (tensorIdRight (lunitInv u) t T).hom) ▷ (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T)) ≫
            (assoc u t T ◁ (lunitInvTensor u (t ⊗ T)).hom) ▷ (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
          (lunitInvNaturality (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫
          lunitInv ((u ⊗ t) ⊗ T) ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫ 𝟙 _ := by
        rw [hη]
        bicategory
    _ = 𝟙 _ ⊗≫ ((assoc u t T ≫ lunitInv (u ⊗ (t ⊗ T))) ◁ ((assocCounit (unitObj B) u (t ⊗ T)).inv ≫ assocInv (unitObj B) u (t ⊗ T) ◁ ((λ_ (assoc (unitObj B) u (t ⊗ T))).inv ≫ (assocCounit (unitObj B ⊗ u) t T).inv ▷ assoc (unitObj B) u (t ⊗ T) ≫ (α_ _ _ _).hom ≫ assocInv (unitObj B ⊗ u) t T ◁ (pentagonator (unitObj B) u t T).inv)) ≫ (lunitInvNaturality (assoc u t T)).hom ▷ (assocInv (unitObj B) u (t ⊗ T) ≫ (assocInv (unitObj B ⊗ u) t T ≫ (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T)))) ⊗≫
          lunitInv ((u ⊗ t) ⊗ T) ◁ ((pentMate₃ (unitObj B) u t T).hom ▷ (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫ 𝟙 _ := by
        rw [hconj]
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitInvNaturality (assoc u t T)).hom ▷ 𝟙 _ ⊗≫
          lunitInv ((u ⊗ t) ⊗ T) ◁ ((𝟙 (unitObj B) ⊗ₘ assoc u t T) ◁ ((assocCounit (unitObj B) u (t ⊗ T)).inv ≫ assocInv (unitObj B) u (t ⊗ T) ◁ ((λ_ (assoc (unitObj B) u (t ⊗ T))).inv ≫ (assocCounit (unitObj B ⊗ u) t T).inv ▷ assoc (unitObj B) u (t ⊗ T) ≫ (α_ _ _ _).hom ≫ assocInv (unitObj B ⊗ u) t T ◁ (pentagonator (unitObj B) u t T).inv)) ⊗≫ (pentMate₃ (unitObj B) u t T).hom ▷ (assoc (unitObj B) (u ⊗ t) T ≫ (𝟙 (unitObj B) ⊗ₘ assoc u t T))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
    _ = _ := by
        rw [hcore]
        simp only [compNat, sqLunitNat, sqCounitUT, sqIdLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory

end StageIIISquares

section C5Words

variable (z₁ z₂ u t : B) (Tw : Obj B)

/-- Tensor words of the merge (G2 worker, C5): `A = u ⊗ (t ⊗ T)`, `A' = (u ⊗ t) ⊗ T`, `Z' = z₁ ⊗ (z₂ ⊗ T)`. -/
abbrev c5_wA : Obj B := (Obj.atom u).tensor ((Obj.atom t).tensor Tw)
abbrev c5_wA' : Obj B := ((Obj.atom u).tensor (Obj.atom t)).tensor Tw
abbrev c5_wZ' : Obj B := (Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw)

/-- The right vertical of `n`'s `S`-square, `a_{Z,u⊗t,T} ⊙ (U_Z ⊗ a_{u,t,T})`. -/
abbrev c5_wY : Word (((oZ z₁ z₂).tensor ((Obj.atom u).tensor (Obj.atom t))).tensor Tw) ((oZ z₁ z₂).tensor (c5_wA u t Tw)) :=
  .comp (.assoc (oZ z₁ z₂) ((Obj.atom u).tensor (Obj.atom t)) Tw) (.whiskerL (oZ z₁ z₂) (.assoc (.atom u) (.atom t) Tw))

/-- The bottom chain after `S ⊗ U_A`, with its identities, as `sqAfterC4` nests it. -/
abbrev c5_wBot : Word ((oZ z₁ z₂).tensor (c5_wA u t Tw)) ((Obj.atom u).tensor ((Obj.atom t).tensor (c5_wZ' z₁ z₂ Tw))) :=
  .comp (.assocInv (oZ z₁ z₂) (.atom u) ((Obj.atom t).tensor Tw))
    (.comp (.id _) (.comp (.whiskerR (.braid (oZ z₁ z₂) (.atom u)) ((Obj.atom t).tensor Tw))
      (.comp (.comp (.assoc (.atom u) (oZ z₁ z₂) ((Obj.atom t).tensor Tw))
          (.whiskerL (.atom u) (.assocInv (oZ z₁ z₂) (.atom t) Tw)))
        (.comp (.whiskerL (.atom u) (.whiskerR (.braid (oZ z₁ z₂) (.atom t)) Tw))
          (.comp (.id _) (.comp (.whiskerL (.atom u) (.assoc (.atom t) (oZ z₁ z₂) Tw))
            (.whiskerL (.atom u) (.whiskerL (.atom t) (.assoc (.atom z₁) (.atom z₂) Tw)))))))))

/-- The top chain after `(S ⊗ (U_u ⊗ U_t)) ⊗ U_T`, with its identity, as `sqAfterC4` nests it. -/
abbrev c5_wTop : Word (((oZ z₁ z₂).tensor ((Obj.atom u).tensor (Obj.atom t))).tensor Tw)
    (((Obj.atom u).tensor (Obj.atom t)).tensor (c5_wZ' z₁ z₂ Tw)) :=
  .comp (.id _) (.comp (.whiskerR (.assocInv (oZ z₁ z₂) (.atom u) (.atom t)) Tw)
    (.comp (.whiskerR (.whiskerR (.braid (oZ z₁ z₂) (.atom u)) (.atom t)) Tw)
      (.comp (.whiskerR (.assoc (.atom u) (oZ z₁ z₂) (.atom t)) Tw)
        (.comp (.whiskerR (.whiskerL (.atom u) (.braid (oZ z₁ z₂) (.atom t))) Tw)
          (.comp (.whiskerR (.assocInv (.atom u) (.atom t) (oZ z₁ z₂)) Tw)
            (.comp (.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) Tw)
              (.whiskerL ((Obj.atom u).tensor (.atom t)) (.assoc (.atom z₁) (.atom z₂) Tw))))))))

/-- `a' = a_{u,t,Z'}`. -/
abbrev c5_wAp : Word (((Obj.atom u).tensor (Obj.atom t)).tensor (c5_wZ' z₁ z₂ Tw))
    ((Obj.atom u).tensor ((Obj.atom t).tensor (c5_wZ' z₁ z₂ Tw))) :=
  .assoc (.atom u) (.atom t) (c5_wZ' z₁ z₂ Tw)

/-- The bottom word before the hexagon: `a_{z₁,z₂,A}` and the first three letters of `crossBlock₂T`. -/
abbrev c5_wPre₁ : Word ((oZ z₁ z₂).tensor (c5_wA u t Tw)) (((oZ z₁ z₂).tensor ((Obj.atom u).tensor (Obj.atom t))).tensor Tw) :=
  .comp (.assoc (.atom z₁) (.atom z₂) (c5_wA u t Tw))
    (.comp (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assocInv (.atom u) (.atom t) Tw)))
      (.assocInv (.atom z₁) (.atom z₂) (c5_wA' u t Tw))) (.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) Tw))

/-- The hexagon's target word stacked by `T`, and the merged crossing stacked by `T`. -/
abbrev c5_wHexT : Word (((oZ z₁ z₂).tensor ((Obj.atom u).tensor (Obj.atom t))).tensor Tw)
    ((((Obj.atom u).tensor (Obj.atom t)).tensor (oZ z₁ z₂)).tensor Tw) :=
  .whiskerR (wHexR (oZ z₁ z₂) (.atom u) (.atom t)) Tw
abbrev c5_wBT : Word (((oZ z₁ z₂).tensor ((Obj.atom u).tensor (Obj.atom t))).tensor Tw)
    ((((Obj.atom u).tensor (Obj.atom t)).tensor (oZ z₁ z₂)).tensor Tw) :=
  .whiskerR (.braid (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t))) Tw

/-- The bottom word after the hexagon (the last three letters of `crossBlock₂T`) and the top word `R` after it. -/
abbrev c5_wPost₂ : Word ((((Obj.atom u).tensor (Obj.atom t)).tensor (oZ z₁ z₂)).tensor Tw)
    ((Obj.atom u).tensor ((Obj.atom t).tensor (c5_wZ' z₁ z₂ Tw))) :=
  .comp (.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) Tw)
    (.comp (.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor Tw))
      (.whiskerL (.atom u) (.whiskerL (.atom t) (.assoc (.atom z₁) (.atom z₂) Tw))))
abbrev c5_wR : Word ((((Obj.atom u).tensor (Obj.atom t)).tensor (oZ z₁ z₂)).tensor Tw)
    (((Obj.atom u).tensor (Obj.atom t)).tensor (c5_wZ' z₁ z₂ Tw)) :=
  .comp (.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) Tw)
    (.whiskerL ((Obj.atom u).tensor (.atom t)) (.assoc (.atom z₁) (.atom z₂) Tw))

end C5Words

section C5Cells

variable {P Q R S T U : Obj B}

/-- `compNat` on formal bookkeeping cells. -/
def c5_cellCompNat {x : Word P Q} {s₁ : Word Q R} {s₂ : Word R S} {t₁ : Word P T} {y₁ : Word T R} {t₂ : Word T U}
    {y : Word U S} (n₁ : Cell (x.comp s₁) (t₁.comp y₁)) (n₂ : Cell (y₁.comp s₂) (t₂.comp y)) :
    Cell (x.comp (s₁.comp s₂)) ((t₁.comp t₂).comp y) :=
  .trans (.symm (.compAssoc x s₁ s₂)) (.trans (.compR n₁ s₂) (.trans (.compAssoc t₁ y₁ s₂)
    (.trans (.compL t₁ n₂) (.symm (.compAssoc t₁ t₂ y)))))

theorem c5_cellCompNat_eval {x : Word P Q} {s₁ : Word Q R} {s₂ : Word R S} {t₁ : Word P T} {y₁ : Word T R}
    {t₂ : Word T U} {y : Word U S} (n₁ : Cell (x.comp s₁) (t₁.comp y₁)) (n₂ : Cell (y₁.comp s₂) (t₂.comp y)) :
    (c5_cellCompNat n₁ n₂).eval = compNat n₁.eval n₂.eval := rfl

/-- The trivial square `l ; r⁻¹` of a word, as a formal cell. -/
def c5_cellTriv (w : Word P Q) : Cell ((Word.id P).comp w) (w.comp (Word.id Q)) := .trans (.idComp w) (.symm (.compId w))

theorem c5_cellTriv_eval (w : Word P Q) : (c5_cellTriv w).eval = (λ_ w.eval ≪≫ (ρ_ w.eval).symm) := rfl

/-! `Cell.eval` at the level of `hom`/`inv` (all `rfl`). Pushing `.hom`/`.inv` through `Cell.eval` with these lemmas keeps
the implicit 1-cells in the form `Word.eval _`, so that the patterns match syntactically; the Iso-level lemmas
`Iso.trans_hom` etc. do not fire on `Cell.eval` terms (their implicit 1-cells are the `Word.eval`s, those of the
constituents are the 1-cells of `B`). Use the `_hom`/`_inv` lemmas first, then `c5_eval_symm` and the generators, then
`dsimp only [Word.eval, Obj.eval, trIso, tlIso]`. -/

theorem c5_eval_trans_hom {w₁ w₂ w₃ : Word P Q} (c : Cell w₁ w₂) (c' : Cell w₂ w₃) :
    (Cell.trans c c').eval.hom = c.eval.hom ≫ c'.eval.hom := rfl
theorem c5_eval_trans_inv {w₁ w₂ w₃ : Word P Q} (c : Cell w₁ w₂) (c' : Cell w₂ w₃) :
    (Cell.trans c c').eval.inv = c'.eval.inv ≫ c.eval.inv := rfl
theorem c5_eval_symm_hom {w₁ w₂ : Word P Q} (c : Cell w₁ w₂) : (Cell.symm c).eval.hom = c.eval.inv := rfl
theorem c5_eval_symm_inv {w₁ w₂ : Word P Q} (c : Cell w₁ w₂) : (Cell.symm c).eval.inv = c.eval.hom := rfl
theorem c5_eval_symm {w₁ w₂ : Word P Q} (c : Cell w₁ w₂) : (Cell.symm c).eval = c.eval.symm := rfl
theorem c5_eval_compL_hom (u : Word P Q) {w₁ w₂ : Word Q R} (c : Cell w₁ w₂) :
    (Cell.compL u c).eval.hom = u.eval ◁ c.eval.hom := rfl
theorem c5_eval_compL_inv (u : Word P Q) {w₁ w₂ : Word Q R} (c : Cell w₁ w₂) :
    (Cell.compL u c).eval.inv = u.eval ◁ c.eval.inv := rfl
theorem c5_eval_compR_hom {w₁ w₂ : Word P Q} (c : Cell w₁ w₂) (u : Word Q R) :
    (Cell.compR c u).eval.hom = c.eval.hom ▷ u.eval := rfl
theorem c5_eval_compR_inv {w₁ w₂ : Word P Q} (c : Cell w₁ w₂) (u : Word Q R) :
    (Cell.compR c u).eval.inv = c.eval.inv ▷ u.eval := rfl
theorem c5_eval_whiskerL (p : Obj B) {w₁ w₂ : Word P Q} (c : Cell w₁ w₂) :
    (Cell.whiskerL p c).eval = tlIso p.eval c.eval := rfl
theorem c5_eval_whiskerR {w₁ w₂ : Word P Q} (c : Cell w₁ w₂) (q : Obj B) :
    (Cell.whiskerR c q).eval = trIso c.eval q.eval := rfl
theorem c5_eval_idComp (w : Word P Q) : (Cell.idComp w).eval = λ_ w.eval := rfl
theorem c5_eval_compId (w : Word P Q) : (Cell.compId w).eval = ρ_ w.eval := rfl
theorem c5_eval_compAssoc (u : Word P Q) (v : Word Q R) (w : Word R S) :
    (Cell.compAssoc u v w).eval = α_ u.eval v.eval w.eval := rfl
theorem c5_eval_assocUnit (s t r : Obj B) :
    (Cell.assocUnit s t r).eval = MonoidalBicategory.assocUnit s.eval t.eval r.eval := rfl
theorem c5_eval_assocCounit (s t r : Obj B) :
    (Cell.assocCounit s t r).eval = MonoidalBicategory.assocCounit s.eval t.eval r.eval := rfl
theorem c5_eval_pentagon (s t r q : Obj B) :
    (Cell.pentagon s t r q).eval = MonoidalBicategory.pentagonator s.eval t.eval r.eval q.eval := rfl
theorem c5_eval_whiskerLId (p s : Obj B) : (Cell.whiskerLId p s).eval = (tensorFun B).mapId (p.eval, s.eval) := rfl
theorem c5_eval_whiskerRId (s q : Obj B) : (Cell.whiskerRId s q).eval = (tensorFun B).mapId (s.eval, q.eval) := rfl
theorem c5_eval_whiskerLComp (p : Obj B) (u : Word P Q) (v : Word Q R) :
    (Cell.whiskerLComp p u v).eval = tensorLeftComp p.eval u.eval v.eval := rfl
theorem c5_eval_whiskerRComp (u : Word P Q) (v : Word Q R) (q : Obj B) :
    (Cell.whiskerRComp u v q).eval = tensorRightComp u.eval v.eval q.eval := rfl

end C5Cells

omit [SyllepticMonoidalBicategory B] in
/-- A 2-cell satisfies the modification axiom between the trivial squares of its two 1-cells. -/
theorem c5_IsModif_triv {X Y : B} {w w' : X ⟶ Y} (θ : w ⟶ w') :
    IsModif (λ_ w ≪≫ (ρ_ w).symm) (λ_ w' ≪≫ (ρ_ w').symm) θ θ := by
  unfold IsModif; simp

omit [SyllepticMonoidalBicategory B] in
/-- **The slide**: a square `n` whose top edge is regrouped by `Pi : t₁ ≅ t₁' ≫ q`, composed with `m` along the vertical
`q ≫ y₁`, against `n` composed with the unit square `sqIdLeft y₁ η` and `m`, when `Pi` is the unit `η : 𝟙 ≅ p ≫ q`
followed by `J⁻¹ : t₁ ≫ p ≅ t₁'`. The move below is the unit `λ⁻¹`, the move above `J ▷ t₂` and an associator (one
`whisker_exchange` of `J` past `m`, then `J⁻¹ ; J` cancels). -/
theorem c5_slide {P Q R S T U V : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {p : T ⟶ V} {q : V ⟶ T} {t₁' : P ⟶ V} {t₂ : V ⟶ U} {y : U ⟶ S}
    (n : x ≫ s₁ ≅ t₁ ≫ y₁) (η : 𝟙 T ≅ p ≫ q) (J : t₁' ≅ t₁ ≫ p) (m : (q ≫ y₁) ≫ s₂ ≅ t₂ ≫ y)
    (Pi : t₁ ≅ t₁' ≫ q) (hPi : Pi.hom = (ρ_ t₁).inv ≫ t₁ ◁ η.hom ≫ (α_ t₁ p q).inv ≫ J.inv ▷ q) :
    IsModif (compNat (n ≪≫ whiskerRightIso Pi y₁ ≪≫ α_ t₁' q y₁) m) (compNat n (compNat (sqIdLeft y₁ η) m))
      (s₁ ◁ (λ_ s₂).inv) (J.hom ▷ t₂ ≫ (α_ t₁ p t₂).hom) := by
  unfold IsModif
  simp only [compNat_hom, sqIdLeft, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, hPi, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  symm
  calc _ = (α_ x s₁ s₂).inv ≫ n.hom ▷ s₂ ≫ (α_ t₁ y₁ s₂).hom ≫ t₁ ◁ (λ_ (y₁ ≫ s₂)).inv ≫
          t₁ ◁ η.hom ▷ (y₁ ≫ s₂) ≫ t₁ ◁ (α_ p q (y₁ ≫ s₂)).hom ≫ t₁ ◁ p ◁ (α_ q y₁ s₂).inv ≫
          (α_ t₁ p ((q ≫ y₁) ≫ s₂)).inv ≫ J.inv ▷ ((q ≫ y₁) ≫ s₂) ≫ t₁' ◁ m.hom ≫ J.hom ▷ (t₂ ≫ y) ≫
          (α_ (t₁ ≫ p) t₂ y).inv ≫ (α_ t₁ p t₂).hom ▷ y := by
        bicategory
    _ = (α_ x s₁ s₂).inv ≫ n.hom ▷ s₂ ≫ (α_ t₁ y₁ s₂).hom ≫ t₁ ◁ (λ_ (y₁ ≫ s₂)).inv ≫
          t₁ ◁ η.hom ▷ (y₁ ≫ s₂) ≫ t₁ ◁ (α_ p q (y₁ ≫ s₂)).hom ≫ t₁ ◁ p ◁ (α_ q y₁ s₂).inv ≫
          (α_ t₁ p ((q ≫ y₁) ≫ s₂)).inv ≫ J.inv ▷ ((q ≫ y₁) ≫ s₂) ≫ J.hom ▷ ((q ≫ y₁) ≫ s₂) ≫ (t₁ ≫ p) ◁ m.hom ≫
          (α_ (t₁ ≫ p) t₂ y).inv ≫ (α_ t₁ p t₂).hom ▷ y := by
        rw [whisker_exchange_assoc]
    _ = _ := by
        rw [inv_hom_whiskerRight_assoc]
        bicategory

section StageIIIMerge

variable (u t : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)


/-- The word of the tu-tail after C4, with `a•_{z₁,z₂,u⊗(t⊗T)}` in front: `cross_u` with its last letter
`U_u ⊗ a_{z₁,z₂,t⊗T}` and `U_u ⊗ cross_t` with its first letter `U_u ⊗ a•_{z₁,z₂,t⊗T}` both missing. -/
abbrev wTailIII (z₁ z₂ u t Tw : Obj B) :
    Word (z₁.tensor (z₂.tensor (u.tensor (t.tensor Tw)))) (u.tensor (t.tensor (z₁.tensor (z₂.tensor Tw)))) :=
  .comp (.assocInv z₁ z₂ (u.tensor (t.tensor Tw))) (.comp (.assocInv (z₁.tensor z₂) u (t.tensor Tw))
    (.comp (.whiskerR (.braid (z₁.tensor z₂) u) (t.tensor Tw)) (.comp (.assoc u (z₁.tensor z₂) (t.tensor Tw))
      (.comp (.whiskerL u (.assocInv (z₁.tensor z₂) t Tw)) (.comp (.whiskerL u (.whiskerR (.braid (z₁.tensor z₂) t) Tw))
        (.comp (.whiskerL u (.assoc t (z₁.tensor z₂) Tw)) (.whiskerL u (.whiskerL t (.assoc z₁ z₂ Tw)))))))))

/-- The source word of `mergeUnder₂`: `cross_{u,t⊗T} ⊙ (U_u ⊗ cross_{t,T})`. -/
abbrev wMergeSrc (z₁ z₂ u t Tw : Obj B) :=
  Word.comp (wCrossUnder z₁ z₂ u (t.tensor Tw)) (.whiskerL u (wCrossUnder z₁ z₂ t Tw))

/-- **C5's move below**: the unit of `a_{z₁,z₂,u⊗(t⊗T)}` (move 7 of `jumpUnderStrand u (t⊗T) S`), the coherence to the
source of `mergeUnder₂` (the pair `U_u ⊗ (a_{z₁,z₂,t⊗T} ⊙ a•_{z₁,z₂,t⊗T})` inserted, the `U_u ⊗ −` letters merged),
`mergeUnder₂`. -/
def stageIIIMergeTu :
    lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ ((S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval))) ≫ assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval)) ≫
        𝟙 _ ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
          (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
            (𝟙 u ⊗ₘ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval)) ≫ 𝟙 _ ≫ (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫
              (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)) ⟶
      srcIns (u ⊗ (t ⊗ Tw.eval)) S ≫ crossBlock₂T z₁ z₂ u t Tw.eval :=
  𝟙 _ ⊗≫ lunitInv (u ⊗ (t ⊗ Tw.eval)) ◁ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval))) ◁
    ((λ_ (assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval) ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
        assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval) ≫
        (𝟙 u ⊗ₘ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval)) ≫ (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫
        (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))).inv ≫
      (assocUnit z₁ z₂ (u ⊗ (t ⊗ Tw.eval))).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      assoc z₁ z₂ (u ⊗ (t ⊗ Tw.eval)) ◁
        ((rebr (wTailIII (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw)
            (wMergeSrc (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw)).hom ≫
          (mergeUnder₂ z₁ z₂ u t Tw).hom)) ⊗≫ 𝟙 _

/-- **C5's move above**: atoms 22–35 of `jumpUnderCellR T (u⊗t) S` (the braid letters merged, the hexagon backwards,
`tensorIdRight S u t ⊗ U_T`) under the tail, then moves 5–7 of `jumpUnderStrand (u⊗t) T S`. -/
def stageIIIMergeUt :
    (lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ≫ (((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 Tw.eval) ≫ 𝟙 _) ≫
        (assocInv (z₁ ⊗ z₂) u t ⊗ₘ 𝟙 Tw.eval) ≫ ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 Tw.eval) ≫
          (assoc u (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ⊗ₘ 𝟙 Tw.eval) ≫
            (assocInv u t (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval) ≫ assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫
              (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval) ⟶
      srcIns ((u ⊗ t) ⊗ Tw.eval) S ≫ crossUnder z₁ z₂ (u ⊗ t) Tw.eval :=
  𝟙 _ ⊗≫ s1tPostTail u t Tw.eval S ▷ (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval)) ⊗≫
    (jusTail Tw.eval S (u ⊗ t)).hom

/-! ### C5 scratch: helper lemmas (G2 worker) -/

/-- The unit `𝟙 ≅ G a• ⊙ G a` of `G = z₁ ⊗ (z₂ ⊗ −)` at the counit of `a_{u,t,T}`, through the unit constraints and
tensorators of `G`. -/
def c5_gUnit : 𝟙 (z₁ ⊗ (z₂ ⊗ (u ⊗ (t ⊗ Tw.eval)))) ≅
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc u t Tw.eval)) :=
  (tlWhisk z₁ ((tensorFun B).mapId (z₂, u ⊗ (t ⊗ Tw.eval))) ≪≫
      (tensorFun B).mapId (z₁, z₂ ⊗ (u ⊗ (t ⊗ Tw.eval)))).symm ≪≫
    (tlWhisk z₁ (tlWhisk z₂ (assocCounit u t Tw.eval))).symm ≪≫
    (tlComp₂₁ z₁ (tensorLeftComp z₂ (assocInv u t Tw.eval) (assoc u t Tw.eval))).symm

/-- The carry past `a` under `a•` is the carry past `a•` backwards, framed by the counit of `a` and `c5_gUnit`. -/
theorem c5_carry_mate :
    assocInv u t Tw.eval ◁ (srcBottomPast S (assoc u t Tw.eval)).hom =
      (α_ _ _ _).inv ≫ (assocCounit u t Tw.eval).hom ▷ srcIns (u ⊗ (t ⊗ Tw.eval)) S ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
        srcIns (u ⊗ (t ⊗ Tw.eval)) S ◁ (c5_gUnit u t Tw).hom ≫ (α_ _ _ _).inv ≫
        (srcBottomPast S (assocInv u t Tw.eval)).inv ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc u t Tw.eval)) ≫ (α_ _ _ _).hom := by
  have h := srcBottomPast_comp S (assocInv u t Tw.eval) (assoc u t Tw.eval)
  rw [srcBottomPast_conj S (assocCounit u t Tw.eval), srcBottomPast_id] at h
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    squarePaste_hom, whiskerLeft_comp, Category.assoc] at h'
  simp only [c5_gUnit, srcIns, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeft_comp, Category.assoc]
  rw [← cancel_epi (α_ (assocInv u t Tw.eval) (assoc u t Tw.eval) (srcIns (u ⊗ (t ⊗ Tw.eval)) S)).hom,
    ← cancel_mono ((α_ _ _ _).inv ≫ (srcBottomPast S (assocInv u t Tw.eval)).hom ▷
      (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc u t Tw.eval)) ≫ (α_ _ _ _).hom ≫
      srcIns (u ⊗ (t ⊗ Tw.eval)) S ◁ (tlComp₂₁ z₁ (tensorLeftComp z₂ (assocInv u t Tw.eval) (assoc u t Tw.eval))).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom, Category.comp_id]
  exact h'.symm

/-- The book of a square with the associators vertical (G3's `bookOf`). -/
def c5_bookOf {X Y Z Z' : B} {s : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z')} {t : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z'}
    (n : assoc X Y Z ≫ s ≅ t ≫ assoc X Y Z') : s ≅ assocInv X Y Z ≫ (t ≫ assoc X Y Z') :=
  (λ_ s).symm ≪≫ whiskerRightIso (assocCounit X Y Z).symm s ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assocInv X Y Z) n

/-- `sqOf` inverts `c5_bookOf` (the left triangle identity of `a ⊣ a•`). -/
theorem c5_sqOf_bookOf {X Y Z Z' : B} {s : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z')} {t : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z'}
    (n : assoc X Y Z ≫ s ≅ t ≫ assoc X Y Z') : sqOf (c5_bookOf n) = n := by
  ext
  simp only [c5_bookOf, sqOf, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  have T := assoc_left_triangle' X Y Z
  calc _ = ((ρ_ (assoc X Y Z)).inv ▷ s ≫ (assoc X Y Z ◁ (assocCounit X Y Z).inv ≫ (α_ _ _ _).inv ≫
        (assocUnit X Y Z).inv ▷ assoc X Y Z) ▷ s ≫ (λ_ (assoc X Y Z)).hom ▷ s) ≫ n.hom := by bicategory
    _ = n.hom := by rw [T]; simp

/-- A modification into a square given by its book, from the equation of books. -/
theorem c5_IsModif_of_book_eq {X Y Z Z' : B} {s s' : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z')}
    {t t' : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z'} (n : assoc X Y Z ≫ s ≅ t ≫ assoc X Y Z')
    (b' : s' ≅ assocInv X Y Z ≫ (t' ≫ assoc X Y Z')) {θ : s ⟶ s'} {θ' : t ⟶ t'}
    (h : (c5_bookOf n).hom ≫ assocInv X Y Z ◁ (θ' ▷ assoc X Y Z') = θ ≫ b'.hom) :
    IsModif n (sqOf b') θ θ' := by
  rw [← c5_sqOf_bookOf n]
  unfold IsModif sqOf
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, ← h, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

/-- `mergeUnder₂` for a general stacking word `Tw` (the `.atom r` case is `mergeUnder₂_rebrConj`). -/
theorem c5_mergeUnder₂_rebrConj :
    mergeUnder₂ z₁ z₂ u t Tw =
      rebrConj (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor Tw))
          (.whiskerL (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) Tw)))
        ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) Tw))).comp
            (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor Tw))).comp
          (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) Tw)).comp
          ((Word.whiskerR (Word.braid (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t))) Tw).comp
            ((Word.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) Tw).comp
              ((Word.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor Tw)).comp
                (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.assoc (.atom z₁) (.atom z₂) Tw)))))))
        (ctxIso ((((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) Tw))).comp
              (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor Tw))).comp
            (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) Tw)).comp
            (Word.whiskerR (Word.assocInv (oZ z₁ z₂) (.atom u) (.atom t)) Tw))
          (trW (hexW (oZ z₁ z₂) (.atom u) (.atom t)).symm Tw)
          ((Word.whiskerR (Word.assocInv (.atom u) (.atom t) (oZ z₁ z₂)) Tw).comp
            ((Word.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) Tw).comp
              ((Word.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor Tw)).comp
                (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.assoc (.atom z₁) (.atom z₂) Tw))))))) := by
  rw [mergeUnder₂]
  show rebr _ _ _ ≪≫ ctxIso (((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) Tw))).comp
      (Word.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor Tw))).comp
      (Word.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) Tw))
    (trW (hexRVar₁W (oZ z₁ z₂) (.atom u) (.atom t)).symm Tw)
    ((Word.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) Tw).comp
      ((Word.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor Tw)).comp
        (Word.whiskerL (.atom u) (Word.whiskerL (.atom t) (Word.assoc (.atom z₁) (.atom z₂) Tw))))) = _
  rw [hexRVar₁W_symm_rebrConj, rebrConj_trW, ctxIso_rebrConj]; erw [rebr_trans_rebrConj]
  rw [trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]

omit [SyllepticMonoidalBicategory B] in
/-- Pasting the connector square `sqIdLeft y η` with a vertical pasting `squarePaste σ τ`: the connector `η` and the
upper square `σ` move to the top edge, leaving `τ`. -/
theorem c5_compNat_sqIdLeft_squarePaste {P Q₀ R Y Y' Y'' : B} (y : P ⟶ R) {p : P ⟶ Q₀} {q : Q₀ ⟶ P}
    (η : 𝟙 P ≅ p ≫ q) {w'' : R ⟶ Y''} {w' : P ⟶ Y'} {w : Q₀ ⟶ Y} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    (σ : q ≫ w' ≅ w ≫ a') (τ : y ≫ w'' ≅ w' ≫ b') :
    compNat (sqIdLeft y η) (squarePaste σ τ) =
      whiskerLeftIso y (λ_ w'') ≪≫ τ ≪≫
        whiskerRightIso ((λ_ w').symm ≪≫ whiskerRightIso η w' ≪≫ α_ p q w' ≪≫ whiskerLeftIso p σ ≪≫
          (α_ p w a').symm) b' ≪≫ α_ (p ≫ w) a' b' := by
  ext
  simp only [compNat, sqIdLeft, squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc _ = y ◁ (λ_ w'').hom ≫ (λ_ (y ≫ w'')).inv ≫ η.hom ▷ (y ≫ w'') ≫ (p ≫ q) ◁ τ.hom ≫
        (α_ p q (w' ≫ b')).hom ≫ p ◁ ((α_ q w' b').inv ≫ σ.hom ▷ b' ≫ (α_ w a' b').hom) ≫
        (α_ p w (a' ≫ b')).inv := by bicategory
    _ = y ◁ (λ_ w'').hom ≫ (λ_ (y ≫ w'')).inv ≫ 𝟙 _ ◁ τ.hom ≫ η.hom ▷ (w' ≫ b') ≫
        (α_ p q (w' ≫ b')).hom ≫ p ◁ ((α_ q w' b').inv ≫ σ.hom ▷ b' ≫ (α_ w a' b').hom) ≫
        (α_ p w (a' ≫ b')).inv := by rw [whisker_exchange_assoc]
    _ = _ := by bicategory

omit [SyllepticMonoidalBicategory B] in
/-- Re-splitting the right-hand corner of the second square of a `compNat`. -/
theorem c5_compNat_resplit {P Q R S T U V : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {a' : U ⟶ V} {b' : V ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ (t₂ ≫ a') ≫ b') :
    compNat n (m ≪≫ α_ t₂ a' b') =
      compNat n m ≪≫ whiskerRightIso (α_ t₁ t₂ a').symm b' ≪≫ α_ (t₁ ≫ t₂) a' b' := by
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
    Category.assoc]
  bicategory

/-- `(trWhisk h.symm W).hom` is `(trWhisk h W).inv`. -/
theorem c5_trWhisk_symm_hom {Y Z : B} {a a' : Y ⟶ Z} (h : a ≅ a') (W : B) :
    (trWhisk h.symm W).hom = (trWhisk h W).inv := rfl

omit [SyllepticMonoidalBicategory B] in
/-- A letter `θ` on the suffix and its inverse, separated by an iso `e` of the prefix and its inverse, cancel. -/
theorem c5_cancel_pair {P Q R X₀ Y₀ : B} {f : P ⟶ Q} {g : Q ⟶ R} {f' : P ⟶ R} (e : f' ≅ f ≫ g) {X X' : R ⟶ X₀}
    (θ : X ≅ X') (a : X₀ ⟶ Y₀) :
    f ◁ g ◁ θ.inv ▷ a ≫ (α_ f g (X ≫ a)).inv ≫ e.inv ▷ (X ≫ a) ≫ (α_ f' X a).inv ≫ (f' ◁ θ.hom) ▷ a ≫
        e.hom ▷ X' ▷ a ≫ (α_ f g X').hom ▷ a =
      (α_ f g (X' ≫ a)).inv ≫ (α_ (f ≫ g) X' a).inv ≫ (α_ f g X').hom ▷ a := by
  calc _ = f ◁ g ◁ θ.inv ▷ a ≫ (α_ f g (X ≫ a)).inv ≫ e.inv ▷ (X ≫ a) ≫ f' ◁ (θ.hom ▷ a) ≫
        e.hom ▷ (X' ≫ a) ≫ (α_ (f ≫ g) X' a).inv ≫ (α_ f g X').hom ▷ a := by bicategory
    _ = f ◁ g ◁ θ.inv ▷ a ≫ (α_ f g (X ≫ a)).inv ≫ (f ≫ g) ◁ (θ.hom ▷ a) ≫
        (α_ (f ≫ g) X' a).inv ≫ (α_ f g X').hom ▷ a := by
      rw [← whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
    _ = _ := by
      rw [← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp,
        ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, whiskerLeft_id, Category.id_comp]

omit [SyllepticMonoidalBicategory B] in
/-- The zigzag of `ν : X' ⊙ a ≅ P` around the unit of `a ⊣ a'` is the counit inserted after `P` (left triangle). -/
theorem c5_nu_zigzag {Q R K M N : B} (f : Q ⟶ R) (g : R ⟶ K) {X' : K ⟶ M} {P : K ⟶ N} {a : M ⟶ N} {a' : N ⟶ M}
    (ν : X' ≫ a ≅ P) (η : 𝟙 M ≅ a ≫ a') (ε : a' ≫ a ≅ 𝟙 N)
    (hT : η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom = (λ_ a).hom ≫ (ρ_ a).inv) :
    f ◁ g ◁ ν.inv ≫ (α_ f g (X' ≫ a)).inv ≫ (α_ (f ≫ g) X' a).inv ≫ (α_ f g X').hom ▷ a ≫
        (f ◁ g ◁ (ρ_ X').inv) ▷ a ≫ (f ◁ g ◁ X' ◁ η.hom) ▷ a ≫ (f ◁ g ◁ (α_ X' a a').inv) ▷ a ≫
        (f ◁ g ◁ ν.hom ▷ a') ▷ a =
      f ◁ g ◁ (ρ_ P).inv ≫ f ◁ g ◁ P ◁ ε.inv ≫ f ◁ g ◁ (α_ P a' a).inv ≫ (α_ f g ((P ≫ a') ≫ a)).inv ≫
        (α_ (f ≫ g) (P ≫ a') a).inv ≫ (α_ f g (P ≫ a')).hom ▷ a := by
  have hη : η.hom ▷ a = (λ_ a).hom ≫ (ρ_ a).inv ≫ a ◁ ε.inv ≫ (α_ a a' a).inv := by
    rw [← cancel_mono ((α_ a a' a).hom ≫ a ◁ ε.hom), hT]; simp
  calc _ = f ◁ g ◁ (ν.inv ≫ X' ◁ (λ_ a).inv ≫ X' ◁ (η.hom ▷ a) ≫ X' ◁ (α_ a a' a).hom ≫
          (α_ X' a (a' ≫ a)).inv ≫ ν.hom ▷ (a' ≫ a) ≫ (α_ P a' a).inv) ≫
          (α_ f g ((P ≫ a') ≫ a)).inv ≫ (α_ (f ≫ g) (P ≫ a') a).inv ≫ (α_ f g (P ≫ a')).hom ▷ a := by
        bicategory
    _ = f ◁ g ◁ (ν.inv ≫ X' ◁ (λ_ a).inv ≫ X' ◁ ((λ_ a).hom ≫ (ρ_ a).inv ≫ a ◁ ε.inv ≫ (α_ a a' a).inv) ≫
          X' ◁ (α_ a a' a).hom ≫ (α_ X' a (a' ≫ a)).inv ≫ ν.hom ▷ (a' ≫ a) ≫ (α_ P a' a).inv) ≫
          (α_ f g ((P ≫ a') ≫ a)).inv ≫ (α_ (f ≫ g) (P ≫ a') a).inv ≫ (α_ f g (P ≫ a')).hom ▷ a := by
        rw [hη]
    _ = f ◁ g ◁ (ν.inv ≫ (ρ_ (X' ≫ a)).inv ≫ (X' ≫ a) ◁ ε.inv ≫ ν.hom ▷ (a' ≫ a) ≫ (α_ P a' a).inv) ≫
          (α_ f g ((P ≫ a') ≫ a)).inv ≫ (α_ (f ≫ g) (P ≫ a') a).inv ≫ (α_ f g (P ≫ a')).hom ▷ a := by
        bicategory
    _ = f ◁ g ◁ (ν.inv ≫ (ρ_ (X' ≫ a)).inv ≫ ν.hom ▷ 𝟙 N ≫ P ◁ ε.inv ≫ (α_ P a' a).inv) ≫
          (α_ f g ((P ≫ a') ≫ a)).inv ≫ (α_ (f ≫ g) (P ≫ a') a).inv ≫ (α_ f g (P ≫ a')).hom ▷ a := by
        rw [whisker_exchange_assoc]
    _ = _ := by
        rw [← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]
        bicategory

omit [SyllepticMonoidalBicategory B] in
/-- A counit inserted before and removed after a letter on the suffix cancels. -/
theorem c5_eps_cancel {A A' R : B} {a : A' ⟶ A} {a' : A ⟶ A'} (ε : a' ≫ a ≅ 𝟙 A) {Y Y' : A ⟶ R} (φ : Y ⟶ Y') :
    (λ_ Y).inv ≫ ε.inv ▷ Y ≫ (α_ a' a Y).hom ≫ a' ◁ a ◁ φ ≫ (α_ a' a Y').inv ≫ ε.hom ▷ Y' ≫ (λ_ Y').hom = φ := by
  calc _ = (λ_ Y).inv ≫ ε.inv ▷ Y ≫ (a' ≫ a) ◁ φ ≫ ε.hom ▷ Y' ≫ (λ_ Y').hom := by bicategory
    _ = (λ_ Y).inv ≫ 𝟙 A ◁ φ ≫ ε.inv ▷ Y' ≫ ε.hom ▷ Y' ≫ (λ_ Y').hom := by rw [← whisker_exchange_assoc]
    _ = _ := by simp

omit [SyllepticMonoidalBicategory B] in
/-- A letter `θ` and its inverse around an insertion `ψ` after it cancel. -/
theorem c5_tir_cancel {A R P : B} {Y Y' : A ⟶ R} (θ : Y ≅ Y') {p : R ⟶ P} {q : P ⟶ R} (ψ : 𝟙 R ⟶ p ≫ q) :
    θ.inv ≫ (ρ_ Y).inv ≫ Y ◁ ψ ≫ (α_ Y p q).inv ≫ (θ.hom ▷ p) ▷ q = (ρ_ Y').inv ≫ Y' ◁ ψ ≫ (α_ Y' p q).inv := by
  calc _ = θ.inv ≫ (ρ_ Y).inv ≫ Y ◁ ψ ≫ θ.hom ▷ (p ≫ q) ≫ (α_ Y' p q).inv := by bicategory
    _ = θ.inv ≫ (ρ_ Y).inv ≫ θ.hom ▷ 𝟙 R ≫ Y' ◁ ψ ≫ (α_ Y' p q).inv := by rw [whisker_exchange_assoc]
    _ = _ := by rw [← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The regrouping of the source insertion from `(u⊗t)⊗T` to the bundle `u ⊗ t` stacked by `T`, as `n` writes it:
`L•_{A'} ⊙ (S ⊗ U_{A'}) ≅ ((L•_{u⊗t} ⊗ U_T) ⊙ ((S ⊗ (U_u ⊗ U_t)) ⊗ U_T)) ⊙ a_{Z,u⊗t,T}` (the counit of `a_{I,u⊗t,T}`,
the `S`-letter square of `sqC3rest`, `lunitInvTensor (u⊗t) T`). -/
def c5_Pi : lunitInv ((u ⊗ t) ⊗ Tw.eval) ≫ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ≅
    ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ≫ ((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 Tw.eval)) ≫ assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval :=
  whiskerLeftIso (lunitInv ((u ⊗ t) ⊗ Tw.eval))
      ((λ_ _).symm ≪≫ whiskerRightIso (assocCounit (unitObj B) (u ⊗ t) Tw.eval).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv (unitObj B) (u ⊗ t) Tw.eval)
          (whiskerLeftIso (assoc (unitObj B) (u ⊗ t) Tw.eval) (tensorIdRight S (u ⊗ t) Tw.eval).symm ≪≫
            (assocNat S (𝟙 (u ⊗ t)) (𝟙 Tw.eval)).symm ≪≫
            whiskerRightIso (trWhisk (tensorIdRight S u t).symm Tw.eval) (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval))) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (lunitInvTensor (u ⊗ t) Tw.eval).symm
      (((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 Tw.eval) ≫ assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ≪≫
    (α_ _ _ _).symm

/-- `n`'s `S`-square (`sqLunitBundle` pasted with the `S`-letter square of `sqC3rest`) is the carry
`lunitInvNaturality a ⊙ blockInterchange S a` with its top edge regrouped by `c5_Pi`. -/
theorem c5_Sigma_eq :
    compNat (sqLunitBundle u t Tw.eval)
        (squarePaste
          (whiskerLeftIso (assoc (unitObj B) (u ⊗ t) Tw.eval) (tensorIdRight S (u ⊗ t) Tw.eval).symm ≪≫
            (assocNat S (𝟙 (u ⊗ t)) (𝟙 Tw.eval)).symm ≪≫
            whiskerRightIso (trWhisk (tensorIdRight S u t).symm Tw.eval) (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval))
          (blockInterchange S (assoc u t Tw.eval))) =
      compNat (lunitInvNaturality (assoc u t Tw.eval)) (blockInterchange S (assoc u t Tw.eval)) ≪≫
        whiskerRightIso (c5_Pi u t Tw S) (𝟙 (z₁ ⊗ z₂) ⊗ₘ assoc u t Tw.eval) ≪≫ α_ _ _ _ := by
  rw [sqLunitBundle, compNat_conj_upper, compNat_conj_lower, compNat_assoc, sqLunitNat,
    c5_compNat_sqIdLeft_squarePaste, compNat_conj_upper₂, ← Iso.trans_assoc (blockInterchange S (assoc u t Tw.eval)),
    c5_compNat_resplit, compNat_conj_lower₂]
  ext
  simp only [c5_Pi, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  bicategory

/-- The `S`-atoms of the move above after the hexagon (`tensorIdRight S u t ⊗ U_T`, `lunitInvTensor (u⊗t) T`,
`a•_{I,u⊗t,T}` past `(S ⊗ U_{u⊗t}) ⊗ U_T`, the unit of `a_{z₁,z₂,(u⊗t)⊗T}`), as an isomorphism of the prefix
`(L•_{u⊗t} ⊗ U_T) ⊙ ((S ⊗ (U_u ⊗ U_t)) ⊗ U_T)`. -/
def c5_J : (lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ≫ ((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 Tw.eval) ≅
    lunitInv ((u ⊗ t) ⊗ Tw.eval) ≫ ((S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ≫
      ((assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫
        assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)) :=
  whiskerLeftIso (lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) (trWhisk (tensorIdRight S u t) Tw.eval) ≪⊗≫
    whiskerRightIso (lunitInvTensor (u ⊗ t) Tw.eval) ((S ⊗ₘ 𝟙 (u ⊗ t)) ⊗ₘ 𝟙 Tw.eval) ≪⊗≫
    whiskerLeftIso (lunitInv ((u ⊗ t) ⊗ Tw.eval))
      ((assocInvNat S (𝟙 (u ⊗ t)) (𝟙 Tw.eval)).symm ≪≫
        whiskerRightIso (tensorIdRight S (u ⊗ t) Tw.eval) (assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)) ≪⊗≫
    whiskerLeftIso (lunitInv ((u ⊗ t) ⊗ Tw.eval)) (whiskerLeftIso (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval))
      (whiskerRightIso (assocUnit z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) (assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval))) ≪⊗≫
    Iso.refl _

/-- The coherence left over when `c5_Pi` is followed by `c5_J`: the unit of `a_{z₁,z₂,A'}` and the counit of
`a_{Z,u⊗t,T}` backwards. -/
def c5_EJ : 𝟙 ((z₁ ⊗ z₂) ⊗ ((u ⊗ t) ⊗ Tw.eval)) ≅
    ((assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫
        assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ≫ assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval :=
  assocUnit z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ (assocCounit (z₁ ⊗ z₂) (u ⊗ t) Tw.eval).symm ≪≫ (α_ _ _ _).symm

/-- **The `S`-letters of `n` and of the move above cancel**: `c5_Pi` followed by `c5_J` is the coherence `c5_EJ`
(the mate `assocInvNat_inv_eq` of `assocNat S U U`, and the cancellations). -/
theorem c5_Pi_J :
    c5_Pi u t Tw S ≪≫ whiskerRightIso (c5_J u t Tw S) (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (lunitInv ((u ⊗ t) ⊗ Tw.eval) ≫ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval))) (c5_EJ u t Tw) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [c5_Pi, c5_J, c5_EJ, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.refl_hom,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Category.id_comp, Category.comp_id,
    id_whiskerRight]
  rw [assocInvNat_inv_eq]
  simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, 
    BicategoricalCoherence.right'_iso, 
    c5_trWhisk_symm_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight]
  rw [reassoc_of% (c5_cancel_pair (lunitInvTensor (u ⊗ t) Tw.eval) (trWhisk (tensorIdRight S u t) Tw.eval)
    (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval))]
  rw [reassoc_of% (c5_nu_zigzag (lunitInv ((u ⊗ t) ⊗ Tw.eval)) (assocInv (unitObj B) (u ⊗ t) Tw.eval)
    (assocNat S (𝟙 (u ⊗ t)) (𝟙 Tw.eval)) (assocUnit (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)
    (assocCounit (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) (assoc_left_triangle (z₁ ⊗ z₂) (u ⊗ t) Tw.eval))]
  calc _ = lunitInv ((u ⊗ t) ⊗ Tw.eval) ◁ ((λ_ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval))).inv ≫
          (assocCounit (unitObj B) (u ⊗ t) Tw.eval).inv ▷ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ≫
          (α_ (assocInv (unitObj B) (u ⊗ t) Tw.eval) (assoc (unitObj B) (u ⊗ t) Tw.eval)
            (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval))).hom ≫
          assocInv (unitObj B) (u ⊗ t) Tw.eval ◁ assoc (unitObj B) (u ⊗ t) Tw.eval ◁
            ((tensorIdRight S (u ⊗ t) Tw.eval).inv ≫ (ρ_ (S ⊗ₘ (𝟙 (u ⊗ t) ⊗ₘ 𝟙 Tw.eval))).inv ≫
              (S ⊗ₘ (𝟙 (u ⊗ t) ⊗ₘ 𝟙 Tw.eval)) ◁ (assocCounit (z₁ ⊗ z₂) (u ⊗ t) Tw.eval).inv ≫
              (α_ (S ⊗ₘ (𝟙 (u ⊗ t) ⊗ₘ 𝟙 Tw.eval)) (assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)
                (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).inv) ≫
          (α_ (assocInv (unitObj B) (u ⊗ t) Tw.eval) (assoc (unitObj B) (u ⊗ t) Tw.eval)
            (((S ⊗ₘ (𝟙 (u ⊗ t) ⊗ₘ 𝟙 Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ≫
              assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).inv ≫
          (assocCounit (unitObj B) (u ⊗ t) Tw.eval).hom ▷
            (((S ⊗ₘ (𝟙 (u ⊗ t) ⊗ₘ 𝟙 Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ≫
              assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ≫
          (λ_ (((S ⊗ₘ (𝟙 (u ⊗ t) ⊗ₘ 𝟙 Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ≫
            assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).hom) ≫
        lunitInv ((u ⊗ t) ⊗ Tw.eval) ◁ (((tensorIdRight S (u ⊗ t) Tw.eval).hom ▷ assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ▷
          assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ≫
        lunitInv ((u ⊗ t) ⊗ Tw.eval) ◁ (((S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ◁ (λ_ (assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).inv) ▷
          assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ≫
        lunitInv ((u ⊗ t) ⊗ Tw.eval) ◁ (((S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ◁
          ((assocUnit z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)).hom ▷ assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)) ▷
          assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ≫
        (α_ (lunitInv ((u ⊗ t) ⊗ Tw.eval)) ((S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ≫
          ((assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫
            assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)) (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).inv := by
        bicategory
    _ = _ := by
        rw [c5_eps_cancel, ← whiskerLeft_comp_assoc]
        simp only [Category.assoc]
        rw [c5_tir_cancel]
        calc _ = lunitInv ((u ⊗ t) ⊗ Tw.eval) ◁ ((ρ_ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval))).inv ≫
                (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ◁ ((ρ_ (𝟙 ((z₁ ⊗ z₂) ⊗ ((u ⊗ t) ⊗ Tw.eval)))).inv ≫
                  𝟙 ((z₁ ⊗ z₂) ⊗ ((u ⊗ t) ⊗ Tw.eval)) ◁ (assocCounit (z₁ ⊗ z₂) (u ⊗ t) Tw.eval).inv ≫
                  (assocUnit z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)).hom ▷ (assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval ≫
                    assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ≫
                  (α_ (assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval))
                    (assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).inv) ≫
                (α_ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ((assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫
                  assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)
                  (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).inv) ≫
              (α_ (lunitInv ((u ⊗ t) ⊗ Tw.eval)) ((S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ≫
                ((assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫
                  assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)) (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).inv := by
              bicategory
          _ = lunitInv ((u ⊗ t) ⊗ Tw.eval) ◁ ((ρ_ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval))).inv ≫
                (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ◁ ((ρ_ (𝟙 ((z₁ ⊗ z₂) ⊗ ((u ⊗ t) ⊗ Tw.eval)))).inv ≫
                  (assocUnit z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)).hom ▷ 𝟙 ((z₁ ⊗ z₂) ⊗ ((u ⊗ t) ⊗ Tw.eval)) ≫
                  (assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ◁
                    (assocCounit (z₁ ⊗ z₂) (u ⊗ t) Tw.eval).inv ≫
                  (α_ (assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval))
                    (assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).inv) ≫
                (α_ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ((assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫
                  assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)
                  (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).inv) ≫
              (α_ (lunitInv ((u ⊗ t) ⊗ Tw.eval)) ((S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ≫
                ((assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫
                  assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)) (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)).inv := by
              rw [whisker_exchange_assoc]
          _ = _ := by bicategory

omit [SyllepticMonoidalBicategory B] in
/-- `f ◁ (η ▷ h)` through the associator. -/
theorem c5_whiskerLeft_whiskerRight {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    f ◁ (η ▷ h) = (α_ f g h).inv ≫ (f ◁ η) ▷ h ≫ (α_ f g' h).hom := by
  rw [associator_naturality_middle, Iso.inv_hom_id_assoc]

/-- The coherence square of the end: `G a ⊙ crossBlock₂T ≅ crossUnder ⊙ a'`, the bookkeeping between the two words. -/
noncomputable def c5_Q₂ : (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc u t Tw.eval)) ≫ crossBlock₂T z₁ z₂ u t Tw.eval ≅
    crossUnder z₁ z₂ (u ⊗ t) Tw.eval ≫ assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval)) :=
  rebr (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assoc (.atom u) (.atom t) Tw)))
      (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw
        (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t)))))
    (.comp (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t)) Tw)
      (.assoc (.atom u) (.atom t) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw))))

omit [SyllepticMonoidalBicategory B] in
/-- The counit inserted and removed around a whiskered composite cancels. -/
theorem c5_counit_cancel {A A' R₁ R₂ : B} {a : A' ⟶ A} {a' : A ⟶ A'} (ε : a' ≫ a ≅ 𝟙 A) (σ : A ⟶ R₁)
    (c : R₁ ⟶ R₂) :
    (λ_ (σ ≫ c)).inv ≫ ε.inv ▷ (σ ≫ c) ≫ (α_ a' a (σ ≫ c)).hom ≫ a' ◁ (α_ a σ c).inv ≫
        (α_ a' (a ≫ σ) c).inv ≫ (α_ a' a σ).inv ▷ c ≫ ε.hom ▷ σ ▷ c ≫ (λ_ σ).hom ▷ c = 𝟙 (σ ≫ c) := by
  calc _ = (λ_ (σ ≫ c)).inv ≫ (α_ (𝟙 A) σ c).inv ≫ ((ε.inv ≫ ε.hom) ▷ σ) ▷ c ≫ (λ_ σ).hom ▷ c := by
        bicategory
    _ = _ := by simp

/-- `c5_gUnit` as a formal bookkeeping cell. -/
def c5_gUnitCell : Cell (Word.id ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor ((Obj.atom u).tensor ((Obj.atom t).tensor Tw)))))
    ((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) Tw))).comp
      (Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assoc (.atom u) (.atom t) Tw)))) :=
  .trans (.symm (.trans (.whiskerL (.atom z₁) (.whiskerLId (.atom z₂) ((Obj.atom u).tensor ((Obj.atom t).tensor Tw))))
      (.whiskerLId (.atom z₁) ((Obj.atom z₂).tensor ((Obj.atom u).tensor ((Obj.atom t).tensor Tw))))))
    (.trans (.symm (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assocCounit (.atom u) (.atom t) Tw))))
      (.symm (.trans (.whiskerLComp (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) Tw))
          (Word.whiskerL (.atom z₂) (Word.assoc (.atom u) (.atom t) Tw)))
        (.whiskerL (.atom z₁) (.whiskerLComp (.atom z₂) (Word.assocInv (.atom u) (.atom t) Tw)
          (Word.assoc (.atom u) (.atom t) Tw))))))

theorem c5_gUnit_eq_cell : c5_gUnit u t Tw = (c5_gUnitCell u t Tw (z₁ := z₁) (z₂ := z₂)).eval := rfl

/-- The formal cell behind `(bundleRebr).symm` read through `c5_gUnit` and `c5_Q₂`. -/
noncomputable def c5_cellI : Cell (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw
      (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t))))
    ((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assocInv (.atom u) (.atom t) Tw))).comp
      ((wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t)) Tw).comp
        (Word.assoc (.atom u) (.atom t) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw))))) :=
  .trans (.symm (.idComp _)) (.trans (.compR (c5_gUnitCell u t Tw) _) (.trans (.compAssoc _ _ _)
    (.compL _ (threeFoldBraid_quasistrictBookkeeping
      (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assoc (.atom u) (.atom t) Tw)))
        (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw
          (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t)))))
      (.comp (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t)) Tw)
        (.assoc (.atom u) (.atom t) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw)))) rfl).some)))

/-- **The end bookkeeping**: `(bundleRebr).symm` is the `G`-unit of `a` followed by `c5_Q₂` (`Cell.eval_unique`). -/
theorem c5_bundleRebr_symm_eq :
    (bundleRebr z₁ z₂ u t Tw).symm =
      (λ_ (crossBlock₂T z₁ z₂ u t Tw.eval)).symm ≪≫ whiskerRightIso (c5_gUnit u t Tw) (crossBlock₂T z₁ z₂ u t Tw.eval) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) (c5_Q₂ u t Tw) := by
  rw [bundleRebr]
  exact Cell.eval_unique (.symm (threeFoldBraid_quasistrictBookkeeping
    (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assocInv (.atom u) (.atom t) Tw)))
      (.comp (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t)) Tw)
        (.assoc (.atom u) (.atom t) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw)))))
    (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw
      (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t)))) rfl).some) (c5_cellI u t Tw)

/-- **The end square in carry-normal form**: `sqEnd` is the carry `srcBottomPast S a` pasted with the coherence
square `c5_Q₂` (the mate `c5_carry_mate` and `Cell.eval_unique`). -/
theorem c5_sqEnd_eq : sqEnd u t Tw S = compNat (srcBottomPast S (assoc u t Tw.eval)) (c5_Q₂ u t Tw) := by
  rw [← c5_sqOf_bookOf (compNat (srcBottomPast S (assoc u t Tw.eval)) (c5_Q₂ u t Tw))]
  unfold sqEnd
  congr 1
  ext
  simp only [c5_bookOf, bundleBook₂, compNat_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, 
    Iso.refl_inv, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    whiskerLeft_comp, Category.assoc, Category.comp_id]
  rw [c5_whiskerLeft_whiskerRight (assocInv u t Tw.eval) (srcBottomPast S (assoc u t Tw.eval)).hom
    (crossBlock₂T z₁ z₂ u t Tw.eval), c5_carry_mate]
  simp only [srcIns, Category.assoc, comp_whiskerRight]
  rw [reassoc_of% (c5_counit_cancel (assocCounit u t Tw.eval)
    (lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval))) ≫ assoc z₁ z₂ (u ⊗ (t ⊗ Tw.eval)))
    (crossBlock₂T z₁ z₂ u t Tw.eval))]
  have hI := congrArg Iso.hom (c5_bundleRebr_symm_eq u t Tw (z₁ := z₁) (z₂ := z₂))
  simp only [Iso.symm_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at hI
  rw [hI]
  simp only [whiskerLeft_comp, Category.assoc, id_whiskerRight, whiskerLeft_id, Category.id_comp]
  set σA := lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval))) ≫ assoc z₁ z₂ (u ⊗ (t ⊗ Tw.eval)) with hσA
  set σA' := lunitInv ((u ⊗ t) ⊗ Tw.eval) ≫ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval)) ≫ assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)
    with hσA'
  calc _ = (ρ_ σA).inv ▷ crossBlock₂T z₁ z₂ u t Tw.eval ≫
        (σA ◁ (c5_gUnit u t Tw).hom) ▷ crossBlock₂T z₁ z₂ u t Tw.eval ≫
        (α_ σA (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc u t Tw.eval))).inv ▷
          crossBlock₂T z₁ z₂ u t Tw.eval ≫
        (α_ (σA ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval))) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc u t Tw.eval))
          (crossBlock₂T z₁ z₂ u t Tw.eval)).hom ≫
        (σA ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval))) ◁ (c5_Q₂ u t Tw).hom ≫
        (srcBottomPast S (assocInv u t Tw.eval)).inv ▷
          (crossUnder z₁ z₂ (u ⊗ t) Tw.eval ≫ assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval))) ≫
        (α_ (assocInv u t Tw.eval) σA' (crossUnder z₁ z₂ (u ⊗ t) Tw.eval ≫ assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval)))).hom ≫
        assocInv u t Tw.eval ◁ (α_ σA' (crossUnder z₁ z₂ (u ⊗ t) Tw.eval) (assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval)))).inv := by
        bicategory
    _ = (ρ_ σA).inv ▷ crossBlock₂T z₁ z₂ u t Tw.eval ≫
        (σA ◁ (c5_gUnit u t Tw).hom) ▷ crossBlock₂T z₁ z₂ u t Tw.eval ≫
        (α_ σA (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc u t Tw.eval))).inv ▷
          crossBlock₂T z₁ z₂ u t Tw.eval ≫
        (α_ (σA ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval))) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc u t Tw.eval))
          (crossBlock₂T z₁ z₂ u t Tw.eval)).hom ≫
        (srcBottomPast S (assocInv u t Tw.eval)).inv ▷
          ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc u t Tw.eval)) ≫ crossBlock₂T z₁ z₂ u t Tw.eval) ≫
        (assocInv u t Tw.eval ≫ σA') ◁ (c5_Q₂ u t Tw).hom ≫
        (α_ (assocInv u t Tw.eval) σA' (crossUnder z₁ z₂ (u ⊗ t) Tw.eval ≫ assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval)))).hom ≫
        assocInv u t Tw.eval ◁ (α_ σA' (crossUnder z₁ z₂ (u ⊗ t) Tw.eval) (assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval)))).inv := by
        rw [whisker_exchange_assoc]
    _ = _ := by bicategory

/-- The bookkeeping square before the hexagon: the right vertical `a_{Z,u⊗t,T} ⊙ (U_Z ⊗ a)` against the word
`a_{z₁,z₂,A} ⊙ (U ⊗ (U ⊗ a•)) ⊙ a•_{z₁,z₂,A'} ⊙ a•_{Z,u⊗t,T}`, nothing above. -/
noncomputable def c5_sq₁ :
    (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ assoc u t Tw.eval)) ≫
        (assoc z₁ z₂ (u ⊗ (t ⊗ Tw.eval)) ≫
          (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫
            assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)) ≅
      𝟙 _ ≫ 𝟙 _ :=
  rebr ((c5_wY z₁ z₂ u t Tw).comp (c5_wPre₁ z₁ z₂ u t Tw)) ((Word.id _).comp (Word.id _))

/-- The bookkeeping square after the hexagon: nothing below, the last three letters of `crossBlock₂T` against `R`. -/
noncomputable def c5_sq₂ :
    𝟙 _ ≫ (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (assoc u t ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
        (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))) ≅
      (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫ assoc u t (z₁ ⊗ (z₂ ⊗ Tw.eval)) :=
  rebr ((Word.id _).comp (c5_wPost₂ z₁ z₂ u t Tw)) ((c5_wR z₁ z₂ u t Tw).comp (c5_wAp z₁ z₂ u t Tw))

/-- The square before the hexagon step and the square after it. -/
noncomputable def c5_Qpre :=
  compNat (c5_sq₁ u t Tw) (compNat (λ_ ((c5_wHexT z₁ z₂ u t Tw).eval) ≪≫ (ρ_ _).symm) (c5_sq₂ u t Tw))
noncomputable def c5_Qpost :=
  compNat (c5_sq₁ u t Tw) (compNat (λ_ ((c5_wBT z₁ z₂ u t Tw).eval) ≪≫ (ρ_ _).symm) (c5_sq₂ u t Tw))

/-- **The hexagon step** on the bookkeeping squares. -/
theorem c5_hex_step :
    IsModif (c5_Qpre u t Tw) (c5_Qpost u t Tw)
      ((assoc z₁ z₂ (u ⊗ (t ⊗ Tw.eval)) ≫
          (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫
            assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)) ◁
        ((trWhisk (hexRVar₁ (z₁ ⊗ z₂) u t).symm Tw.eval).hom ▷
          (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (assoc u t ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
            (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))))))
      (𝟙 _ ◁ ((trWhisk (hexRVar₁ (z₁ ⊗ z₂) u t).symm Tw.eval).hom ▷
        (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval)))) :=
  IsModif.whiskerLeft (c5_sq₁ u t Tw)
    (IsModif.whiskerRight (c5_IsModif_triv (trWhisk (hexRVar₁ (z₁ ⊗ z₂) u t).symm Tw.eval).hom) (c5_sq₂ u t Tw))

/-! #### The coherence squares of `n` as formal bookkeeping cells -/

/-- `sqIdRightZ` is `r°`. -/
def c5_cIdRZ : Cell (((Word.whiskerR (Word.assocInv (oZ z₁ z₂) (.atom u) (.atom t)) Tw).comp
      (Word.assoc ((oZ z₁ z₂).tensor (.atom u)) (.atom t) Tw)).comp (Word.id _))
    ((Word.whiskerR (Word.assocInv (oZ z₁ z₂) (.atom u) (.atom t)) Tw).comp
      (Word.assoc ((oZ z₁ z₂).tensor (.atom u)) (.atom t) Tw)) :=
  .compId _

theorem c5_cIdRZ_eval : sqIdRightZ u t Tw.eval (z₁ := z₁) (z₂ := z₂) = (c5_cIdRZ u t Tw (z₁ := z₁) (z₂ := z₂)).eval := rfl

/-- `sqLeft t T b_{Z,u}` is the cell `assocNatL` backwards (the first-position naturality of `a`, with the unit
constraint). -/
theorem c5_cLeft_eval :
    sqLeft t Tw.eval (braid (z₁ ⊗ z₂) u) =
      (Cell.symm (Cell.assocNatL (Word.braid (oZ z₁ z₂) (.atom u)) (.atom t) Tw)).eval :=
  Iso.ext rfl

/-- `sqMid u T b_{Z,t}` is the cell `assocNatM` backwards. -/
theorem c5_cMid_eval :
    sqMid u Tw.eval (braid (z₁ ⊗ z₂) t) =
      (Cell.symm (Cell.assocNatM (.atom u) (Word.braid (oZ z₁ z₂) (.atom t)) Tw)).eval :=
  Iso.ext rfl

/-- `(slotKappa u t a_{z₁,z₂,T}).symm` is the cell `assocNatR` backwards. -/
theorem c5_cKappa_eval :
    (slotKappa u t (assoc z₁ z₂ Tw.eval)).symm =
      (Cell.symm (Cell.assocNatR (.atom u) (.atom t) (Word.assoc (.atom z₁) (.atom z₂) Tw))).eval :=
  Iso.ext rfl

/-- `pentSq u t Z T` is the associator and the pentagon cell. -/
def c5_cPent : Cell (((Word.whiskerR (Word.assoc (.atom u) (.atom t) (oZ z₁ z₂)) Tw).comp
      (Word.assoc (.atom u) ((Obj.atom t).tensor (oZ z₁ z₂)) Tw)).comp
      (Word.whiskerL (.atom u) (Word.assoc (.atom t) (oZ z₁ z₂) Tw)))
    ((Word.assoc ((Obj.atom u).tensor (.atom t)) (oZ z₁ z₂) Tw).comp (Word.assoc (.atom u) (.atom t) ((oZ z₁ z₂).tensor Tw))) :=
  .trans (.compAssoc _ _ _) (.pentagon (.atom u) (.atom t) (oZ z₁ z₂) Tw)

theorem c5_cPent_eval : pentSq u t (z₁ ⊗ z₂) Tw.eval = (c5_cPent u t Tw (z₁ := z₁) (z₂ := z₂)).eval := rfl

/-- `assocCounitWhisk u t Z T` as a cell: the unit constraint, the counit of `a` whiskered, the tensorator. -/
def c5_cCounitW : Cell (Word.id (((Obj.atom u).tensor ((Obj.atom t).tensor (oZ z₁ z₂))).tensor Tw))
    ((Word.whiskerR (Word.assocInv (.atom u) (.atom t) (oZ z₁ z₂)) Tw).comp
      (Word.whiskerR (Word.assoc (.atom u) (.atom t) (oZ z₁ z₂)) Tw)) :=
  .trans (.symm (.whiskerRId _ Tw)) (.trans (.whiskerR (.symm (.assocCounit (.atom u) (.atom t) (oZ z₁ z₂))) Tw)
    (.symm (.whiskerRComp _ _ Tw)))

theorem c5_cCounitW_eval : assocCounitWhisk u t (z₁ ⊗ z₂) Tw.eval = (c5_cCounitW u t Tw (z₁ := z₁) (z₂ := z₂)).eval := rfl

/-- `sqIdLeft (a_{u,t⊗Z,T}) (assocCounitWhisk u t Z T)` as a cell. -/
def c5_cIdLeft : Cell ((Word.assoc (.atom u) ((Obj.atom t).tensor (oZ z₁ z₂)) Tw).comp (Word.id _))
    ((Word.whiskerR (Word.assocInv (.atom u) (.atom t) (oZ z₁ z₂)) Tw).comp
      ((Word.whiskerR (Word.assoc (.atom u) (.atom t) (oZ z₁ z₂)) Tw).comp
        (Word.assoc (.atom u) ((Obj.atom t).tensor (oZ z₁ z₂)) Tw))) :=
  .trans (.compId _) (.trans (.symm (.idComp _)) (.trans (.compR (c5_cCounitW u t Tw) _) (.compAssoc _ _ _)))

theorem c5_cIdLeft_eval :
    sqIdLeft (assoc u (t ⊗ (z₁ ⊗ z₂)) Tw.eval) (assocCounitWhisk u t (z₁ ⊗ z₂) Tw.eval) =
      (c5_cIdLeft u t Tw (z₁ := z₁) (z₂ := z₂)).eval :=
  rfl

/-- `whiskerRightEquivCounit (assocCounit X Y Z) W` as a cell. -/
def c5_cCounitR (X Y Z W : Obj B) : Cell ((Word.whiskerR (Word.assocInv X Y Z) W).comp (Word.whiskerR (Word.assoc X Y Z) W))
    (Word.id ((X.tensor (Y.tensor Z)).tensor W)) :=
  .trans (.whiskerRComp _ _ W) (.trans (.whiskerR (.assocCounit X Y Z) W) (.whiskerRId _ W))

/-- `pentSq'' X Y Z W` as a cell: the counit of `a` whiskered, the pentagon, the unit of `a`. -/
def c5_cPentPP (X Y Z W : Obj B) :
    Cell (((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))).comp (Word.assocInv X Y (Z.tensor W)))
      ((Word.whiskerR (Word.assocInv X Y Z) W).comp (Word.assoc (X.tensor Y) Z W)) :=
  .trans (.symm (.idComp _)) (.trans (.compR (.symm (c5_cCounitR X Y Z W)) _) (.trans (.compAssoc _ _ _)
    (.compL _ (.trans (.symm (.compAssoc _ _ _)) (.trans (.compR (.pentagon X Y Z W) _) (.trans (.compAssoc _ _ _)
      (.trans (.compL _ (.symm (.assocUnit X Y (Z.tensor W)))) (.compId _))))))))

theorem c5_cPentPP_eval (X Y Z W : Obj B) :
    pentSq'' X.eval Y.eval Z.eval W.eval = (c5_cPentPP X Y Z W).eval := by
  symm; ext
  show Iso.hom (c5_cPentPP X Y Z W).eval = _
  simp only [c5_cPentPP, c5_cCounitR, c5_eval_trans_hom, c5_eval_trans_inv, c5_eval_symm_hom, c5_eval_compL_hom,
    c5_eval_compR_hom]
  simp only [c5_eval_whiskerR, c5_eval_idComp, c5_eval_compId, c5_eval_compAssoc, c5_eval_assocUnit,
    c5_eval_assocCounit, c5_eval_pentagon, c5_eval_whiskerRId, c5_eval_whiskerRComp]
  dsimp only [Word.eval, Obj.eval, trIso]
  simp only [pentSq'', whiskerRightEquivCounit, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, 
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.right_iso, Category.assoc, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- `whiskerLeftEquivCounit X (assocUnit Y Z W).symm` as a cell. -/
def c5_cCounitL (X Y Z W : Obj B) : Cell ((Word.whiskerL X (Word.assoc Y Z W)).comp (Word.whiskerL X (Word.assocInv Y Z W)))
    (Word.id (X.tensor ((Y.tensor Z).tensor W))) :=
  .trans (.whiskerLComp X _ _) (.trans (.whiskerL X (.symm (.assocUnit Y Z W))) (.whiskerLId X _))

/-- `pentMate₂ X Y Z W` as a cell. -/
def c5_cPentM (X Y Z W : Obj B) :
    Cell ((Word.assoc X Y (Z.tensor W)).comp (Word.whiskerL X (Word.assocInv Y Z W)))
      ((Word.assocInv (X.tensor Y) Z W).comp ((Word.whiskerR (Word.assoc X Y Z) W).comp (Word.assoc X (Y.tensor Z) W))) :=
  .trans (.symm (.idComp _)) (.trans (.compR (.symm (.assocCounit (X.tensor Y) Z W)) _) (.trans (.compAssoc _ _ _)
    (.compL _ (.trans (.symm (.compAssoc _ _ _)) (.trans (.compR (.symm (.pentagon X Y Z W)) _)
      (.trans (.compAssoc _ _ _) (.compL _ (.trans (.compAssoc _ _ _)
        (.trans (.compL _ (c5_cCounitL X Y Z W)) (.compId _))))))))))

/-- `pentSq' X Y Z W` as a cell. -/
def c5_cPentP (X Y Z W : Obj B) :
    Cell ((Word.assoc (X.tensor Y) Z W).comp ((Word.assoc X Y (Z.tensor W)).comp (Word.whiskerL X (Word.assocInv Y Z W))))
      ((Word.whiskerR (Word.assoc X Y Z) W).comp (Word.assoc X (Y.tensor Z) W)) :=
  .trans (.compL _ (c5_cPentM X Y Z W)) (.trans (.symm (.compAssoc _ _ _))
    (.trans (.compR (.symm (.assocUnit (X.tensor Y) Z W)) _) (.idComp _)))

theorem c5_cPentP_eval (X Y Z W : Obj B) :
    pentSq' X.eval Y.eval Z.eval W.eval = (c5_cPentP X Y Z W).eval := by
  symm; ext
  show Iso.hom (c5_cPentP X Y Z W).eval = _
  simp only [c5_cPentP, c5_cPentM, c5_cCounitL, c5_eval_trans_hom, c5_eval_symm_hom, c5_eval_compL_hom,
    c5_eval_compR_hom]
  simp only [c5_eval_symm, c5_eval_whiskerL, c5_eval_idComp, c5_eval_compId, c5_eval_compAssoc, c5_eval_assocUnit,
    c5_eval_assocCounit, c5_eval_pentagon, c5_eval_whiskerLId, c5_eval_whiskerLComp]
  dsimp only [Word.eval, Obj.eval, tlIso]
  simp only [pentSq', pentMate₂, whiskerLeftEquivCounit, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right_iso, Category.assoc, Category.comp_id,
    whiskerLeft_comp]
  bicategory

theorem c5_cPentPP_eval' :
    pentSq'' (z₁ ⊗ z₂) u t Tw.eval = (c5_cPentPP (oZ z₁ z₂) (.atom u) (.atom t) Tw).eval :=
  c5_cPentPP_eval (oZ z₁ z₂) (.atom u) (.atom t) Tw

theorem c5_cPentP_eval' :
    pentSq' u (z₁ ⊗ z₂) t Tw.eval = (c5_cPentP (.atom u) (oZ z₁ z₂) (.atom t) Tw).eval :=
  c5_cPentP_eval (.atom u) (oZ z₁ z₂) (.atom t) Tw

/-- The coherence square `Zn` of `n` after its `S`-square, as a formal cell. -/
def c5_cZn : Cell ((c5_wY z₁ z₂ u t Tw).comp (c5_wBot z₁ z₂ u t Tw)) ((c5_wTop z₁ z₂ u t Tw).comp (c5_wAp z₁ z₂ u t Tw)) :=
  c5_cellCompNat (.trans (c5_cPentPP (oZ z₁ z₂) (.atom u) (.atom t) Tw) (.symm (.idComp _)))
    (c5_cellCompNat (c5_cIdRZ u t Tw)
      (c5_cellCompNat (.symm (.assocNatL (Word.braid (oZ z₁ z₂) (.atom u)) (.atom t) Tw))
        (c5_cellCompNat (c5_cPentP (.atom u) (oZ z₁ z₂) (.atom t) Tw)
          (c5_cellCompNat (.symm (.assocNatM (.atom u) (Word.braid (oZ z₁ z₂) (.atom t)) Tw))
            (c5_cellCompNat (c5_cIdLeft u t Tw)
              (c5_cellCompNat (c5_cPent u t Tw)
                (.symm (.assocNatR (.atom u) (.atom t) (Word.assoc (.atom z₁) (.atom z₂) Tw)))))))))

theorem c5_Zn_eq :
    compNat (pentSq'' (z₁ ⊗ z₂) u t Tw.eval ≪≫ (λ_ _).symm) (compNat (sqIdRightZ u t Tw.eval)
      (sqBraidRest u t Tw.eval z₁ z₂)) = (c5_cZn u t Tw (z₁ := z₁) (z₂ := z₂)).eval := by
  unfold sqBraidRest sqRest sqTail
  rw [c5_cPentPP_eval', c5_cIdRZ_eval, c5_cLeft_eval, c5_cPentP_eval', c5_cMid_eval, c5_cIdLeft_eval, c5_cPent_eval,
    c5_cKappa_eval]
  rfl


/-! ### C5: the word-level steps (G2 worker) -/

/-- The seven-letter tail of `wTailIII` after `a•_{z₁,z₂,A}`: `c5_wBot` without its identities, right-nested. -/
abbrev c5_wTail7 : Word ((oZ z₁ z₂).tensor (c5_wA u t Tw)) ((Obj.atom u).tensor ((Obj.atom t).tensor (c5_wZ' z₁ z₂ Tw))) :=
  .comp (.assocInv (oZ z₁ z₂) (.atom u) ((Obj.atom t).tensor Tw))
    (.comp (.whiskerR (.braid (oZ z₁ z₂) (.atom u)) ((Obj.atom t).tensor Tw))
      (.comp (.assoc (.atom u) (oZ z₁ z₂) ((Obj.atom t).tensor Tw))
        (.comp (.whiskerL (.atom u) (.assocInv (oZ z₁ z₂) (.atom t) Tw))
          (.comp (.whiskerL (.atom u) (.whiskerR (.braid (oZ z₁ z₂) (.atom t)) Tw))
            (.comp (.whiskerL (.atom u) (.assoc (.atom t) (oZ z₁ z₂) Tw))
              (.whiskerL (.atom u) (.whiskerL (.atom t) (.assoc (.atom z₁) (.atom z₂) Tw))))))))

/-- `c5_wBot` to `c5_wTail7`: the two identities removed, one re-association. -/
def c5_cBot₀ : Cell (c5_wBot z₁ z₂ u t Tw) (c5_wTail7 u t Tw) :=
  .compL _ (.trans (.idComp _) (.compL _ (.trans (.compAssoc _ _ _)
    (.compL _ (.compL _ (.compL _ (.idComp _)))))))

/-- **The move below, as a cell**: the unit of `a_{z₁,z₂,A}`, the two `rebr`s of `stageIIIMergeTu` (the bookkeeping cells
behind `rebr (wTailIII …) (wMergeSrc …)` and the `rebr` of `mergeUnder₂`), the re-association to
`c5_wPre₁ ⊙ (c5_wHexT ⊙ c5_wPost₂)`. -/
noncomputable def c5_cBotMove :
    Cell (c5_wBot z₁ z₂ u t Tw) ((c5_wPre₁ z₁ z₂ u t Tw).comp ((c5_wHexT z₁ z₂ u t Tw).comp (c5_wPost₂ z₁ z₂ u t Tw))) :=
  .trans (c5_cBot₀ u t Tw) (.trans (.symm (.idComp _))
    (.trans (.compR (.assocUnit (.atom z₁) (.atom z₂) (c5_wA u t Tw)) _)
      (.trans (.compAssoc _ _ _)
        (.trans (.compL (.assoc (.atom z₁) (.atom z₂) (c5_wA u t Tw))
          (.trans (threeFoldBraid_quasistrictBookkeeping (wTailIII (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw)
              (wMergeSrc (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw) rfl).some
            (threeFoldBraid_quasistrictBookkeeping (wMergeSrc (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw)
              (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw (wHexR (oZ z₁ z₂) (.atom u) (.atom t))) rfl).some))
          (.symm (.compAssoc _ _ _))))))

/-- One merging step of the move above: `(f ⊗ T) ⊙ ((g ⊗ T) ⊙ X)` to `((f ⊙ g) ⊗ T) ⊙ X`. -/
def c5_cMergeR {P Q R : Obj B} (f : Word P Q) (g : Word Q R) (T : Obj B) {Y : Obj B} (X : Word (R.tensor T) Y) :
    Cell ((Word.whiskerR f T).comp ((Word.whiskerR g T).comp X)) ((Word.whiskerR (f.comp g) T).comp X) :=
  .trans (.symm (.compAssoc _ _ _)) (.compR (.whiskerRComp f g T) X)

/-- The five hexagon letters, left-nested (`s1tPostTail` merges them so). -/
abbrev c5_wHexL : Word ((oZ z₁ z₂).tensor ((Obj.atom u).tensor (Obj.atom t))) (((Obj.atom u).tensor (Obj.atom t)).tensor (oZ z₁ z₂)) :=
  .comp (.comp (.comp (.comp (.assocInv (oZ z₁ z₂) (.atom u) (.atom t)) (.whiskerR (.braid (oZ z₁ z₂) (.atom u)) (.atom t)))
    (.assoc (.atom u) (oZ z₁ z₂) (.atom t))) (.whiskerL (.atom u) (.braid (oZ z₁ z₂) (.atom t))))
    (.assocInv (.atom u) (.atom t) (oZ z₁ z₂))

/-- The re-bracketing `rb` inside the hexagon atom of `s1tPostTail`, as a cell `wHexR → c5_wHexL`. -/
def c5_cRb : Cell (wHexR (oZ z₁ z₂) (.atom u) (.atom t)) (c5_wHexL u t) :=
  .trans (.trans (.trans (.trans (.compR (.refl _) _) (.symm (.compAssoc _ _ _))) (.symm (.compAssoc _ _ _)))
    (.symm (.compAssoc _ _ _))) (.refl _)

/-- **The move above, as a cell**: the four `tensorRightComp`s of `s1tPostTail` (left-nested), then `rb` backwards. -/
def c5_cTopMove : Cell (c5_wTop z₁ z₂ u t Tw) ((Word.id _).comp ((c5_wHexT z₁ z₂ u t Tw).comp (c5_wR z₁ z₂ u t Tw))) :=
  .compL (Word.id _)
    (.trans (c5_cMergeR (Word.assocInv (oZ z₁ z₂) (.atom u) (.atom t)) (Word.whiskerR (Word.braid (oZ z₁ z₂) (.atom u)) (.atom t)) Tw _)
      (.trans (c5_cMergeR ((Word.assocInv (oZ z₁ z₂) (.atom u) (.atom t)).comp
            (Word.whiskerR (Word.braid (oZ z₁ z₂) (.atom u)) (.atom t))) (Word.assoc (.atom u) (oZ z₁ z₂) (.atom t)) Tw _)
        (.trans (c5_cMergeR (((Word.assocInv (oZ z₁ z₂) (.atom u) (.atom t)).comp
              (Word.whiskerR (Word.braid (oZ z₁ z₂) (.atom u)) (.atom t))).comp (Word.assoc (.atom u) (oZ z₁ z₂) (.atom t)))
            (Word.whiskerL (.atom u) (Word.braid (oZ z₁ z₂) (.atom t))) Tw _)
          (.trans (c5_cMergeR ((((Word.assocInv (oZ z₁ z₂) (.atom u) (.atom t)).comp
                (Word.whiskerR (Word.braid (oZ z₁ z₂) (.atom u)) (.atom t))).comp (Word.assoc (.atom u) (oZ z₁ z₂) (.atom t))).comp
                (Word.whiskerL (.atom u) (Word.braid (oZ z₁ z₂) (.atom t)))) (Word.assocInv (.atom u) (.atom t) (oZ z₁ z₂)) Tw _)
            (.compR (.whiskerR (.symm (c5_cRb u t)) Tw) _)))))

/-- `c5_Qpre` as a cell. -/
noncomputable def c5_QpreCell :
    Cell ((c5_wY z₁ z₂ u t Tw).comp ((c5_wPre₁ z₁ z₂ u t Tw).comp ((c5_wHexT z₁ z₂ u t Tw).comp (c5_wPost₂ z₁ z₂ u t Tw))))
      (((Word.id _).comp ((c5_wHexT z₁ z₂ u t Tw).comp (c5_wR z₁ z₂ u t Tw))).comp (c5_wAp z₁ z₂ u t Tw)) :=
  c5_cellCompNat
    (threeFoldBraid_quasistrictBookkeeping ((c5_wY z₁ z₂ u t Tw).comp (c5_wPre₁ z₁ z₂ u t Tw))
      ((Word.id _).comp (Word.id _)) rfl).some
    (c5_cellCompNat (c5_cellTriv (c5_wHexT z₁ z₂ u t Tw))
      (threeFoldBraid_quasistrictBookkeeping ((Word.id _).comp (c5_wPost₂ z₁ z₂ u t Tw))
        ((c5_wR z₁ z₂ u t Tw).comp (c5_wAp z₁ z₂ u t Tw)) rfl).some)

theorem c5_QpreCell_eval : (c5_QpreCell u t Tw (z₁ := z₁) (z₂ := z₂)).eval = c5_Qpre u t Tw := rfl

/-- **P1**: the coherence squares of `n` after its `S`-square go to the bookkeeping square before the hexagon by the
moves below and above (`Cell.eval_unique`). -/
theorem c5_P1 :
    IsModif (compNat (pentSq'' (z₁ ⊗ z₂) u t Tw.eval ≪≫ (λ_ _).symm) (compNat (sqIdRightZ u t Tw.eval)
        (sqBraidRest u t Tw.eval z₁ z₂))) (c5_Qpre u t Tw)
      (c5_cBotMove u t Tw).eval.hom (c5_cTopMove u t Tw (z₁ := z₁) (z₂ := z₂)).eval.hom := by
  rw [c5_Zn_eq]
  have h := congrArg Iso.hom (Cell.eval_unique
    (.trans (.compL (c5_wY z₁ z₂ u t Tw) (c5_cBotMove u t Tw)) (c5_QpreCell u t Tw))
    (.trans (c5_cZn u t Tw) (.compR (c5_cTopMove u t Tw) (c5_wAp z₁ z₂ u t Tw))))
  simp only [c5_eval_trans_hom, c5_eval_compL_hom, c5_eval_compR_hom, c5_QpreCell_eval] at h
  exact h

/-- `U_Z ⊗ a_{u,t,T}` as a word. -/
abbrev c5_wGa : Word ((oZ z₁ z₂).tensor (c5_wA' u t Tw)) ((oZ z₁ z₂).tensor (c5_wA u t Tw)) :=
  .whiskerL (oZ z₁ z₂) (.assoc (.atom u) (.atom t) Tw)

/-- The prefix `p = (a_{z₁,z₂,A'} ⊙ a•_{z₁,z₂,A'}) ⊙ a•_{Z,u⊗t,T}` of `c5_EJ`, as a word. -/
abbrev c5_wP : Word ((oZ z₁ z₂).tensor (c5_wA' u t Tw)) (((oZ z₁ z₂).tensor ((Obj.atom u).tensor (Obj.atom t))).tensor Tw) :=
  .comp (.comp (.assoc (.atom z₁) (.atom z₂) (c5_wA' u t Tw)) (.assocInv (.atom z₁) (.atom z₂) (c5_wA' u t Tw)))
    (.assocInv (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) Tw)

/-- `c5_EJ` as a cell. -/
def c5_cEJ : Cell (Word.id ((oZ z₁ z₂).tensor (c5_wA' u t Tw)))
    ((c5_wP u t Tw).comp (.assoc (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) Tw)) :=
  .trans (.assocUnit (.atom z₁) (.atom z₂) (c5_wA' u t Tw)) (.trans (.symm (.compId _))
    (.trans (.compL _ (.symm (.assocCounit (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)) Tw))) (.symm (.compAssoc _ _ _))))

theorem c5_cEJ_eval : c5_EJ u t Tw = (c5_cEJ u t Tw (z₁ := z₁) (z₂ := z₂)).eval := rfl

/-- `sqIdLeft (U_Z ⊗ a) c5_EJ` as a cell. -/
def c5_cIdLeftEJ : Cell ((c5_wGa u t Tw).comp (Word.id _))
    ((c5_wP u t Tw).comp ((c5_wY z₁ z₂ u t Tw))) :=
  .trans (.compId _) (.trans (.symm (.idComp _)) (.trans (.compR (c5_cEJ u t Tw) _) (.compAssoc _ _ _)))

theorem c5_cIdLeftEJ_eval :
    sqIdLeft (𝟙 (z₁ ⊗ z₂) ⊗ₘ assoc u t Tw.eval) (c5_EJ u t Tw) = (c5_cIdLeftEJ u t Tw (z₁ := z₁) (z₂ := z₂)).eval := rfl

/-- `c5_Qpost` as a cell. -/
noncomputable def c5_QpostCell :
    Cell ((c5_wY z₁ z₂ u t Tw).comp ((c5_wPre₁ z₁ z₂ u t Tw).comp ((c5_wBT z₁ z₂ u t Tw).comp (c5_wPost₂ z₁ z₂ u t Tw))))
      (((Word.id _).comp ((c5_wBT z₁ z₂ u t Tw).comp (c5_wR z₁ z₂ u t Tw))).comp (c5_wAp z₁ z₂ u t Tw)) :=
  c5_cellCompNat
    (threeFoldBraid_quasistrictBookkeeping ((c5_wY z₁ z₂ u t Tw).comp (c5_wPre₁ z₁ z₂ u t Tw))
      ((Word.id _).comp (Word.id _)) rfl).some
    (c5_cellCompNat (c5_cellTriv (c5_wBT z₁ z₂ u t Tw))
      (threeFoldBraid_quasistrictBookkeeping ((Word.id _).comp (c5_wPost₂ z₁ z₂ u t Tw))
        ((c5_wR z₁ z₂ u t Tw).comp (c5_wAp z₁ z₂ u t Tw)) rfl).some)

theorem c5_QpostCell_eval : (c5_QpostCell u t Tw (z₁ := z₁) (z₂ := z₂)).eval = c5_Qpost u t Tw := rfl

/-- `slotKappa z₁ z₂ a` is the cell `assocNatR`. -/
theorem c5_cKappa_eval' :
    slotKappa z₁ z₂ (assoc u t Tw.eval) =
      (Cell.assocNatR (.atom z₁) (.atom z₂) (Word.assoc (.atom u) (.atom t) Tw)).eval :=
  Iso.ext rfl

/-- `c5_Q₂` as a cell. -/
noncomputable def c5_Q₂Cell :
    Cell ((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assoc (.atom u) (.atom t) Tw))).comp
        (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw (.braid (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)))))
      ((wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t)) Tw).comp (c5_wAp z₁ z₂ u t Tw)) :=
  (threeFoldBraid_quasistrictBookkeeping
    ((Word.whiskerL (.atom z₁) (Word.whiskerL (.atom z₂) (Word.assoc (.atom u) (.atom t) Tw))).comp
        (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw (.braid (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t)))))
    ((wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t)) Tw).comp (c5_wAp z₁ z₂ u t Tw)) rfl).some

theorem c5_Q₂Cell_eval : (c5_Q₂Cell u t Tw (z₁ := z₁) (z₂ := z₂)).eval = c5_Q₂ u t Tw := rfl

/-- The move below of the `W`-step: the identity removed, one re-association (`𝟙 ⊙ (c5_wPre₁ ⊙ (c5_wBT ⊙ c5_wPost₂))`
to `a_{z₁,z₂,A} ⊙ crossBlock₂T`). -/
def c5_cPhi : Cell ((Word.id _).comp ((c5_wPre₁ z₁ z₂ u t Tw).comp ((c5_wBT z₁ z₂ u t Tw).comp (c5_wPost₂ z₁ z₂ u t Tw))))
    ((Word.assoc (.atom z₁) (.atom z₂) (c5_wA u t Tw)).comp
      (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw (.braid (oZ z₁ z₂) ((Obj.atom u).tensor (.atom t))))) :=
  .trans (.idComp _) (.compAssoc _ _ _)

/-- The move above of the `W`-step: `p ⊙ (𝟙 ⊙ (c5_wBT ⊙ c5_wR))` to `a_{z₁,z₂,A'} ⊙ crossUnder`. -/
def c5_cPhi' : Cell ((c5_wP u t Tw).comp ((Word.id _).comp ((c5_wBT z₁ z₂ u t Tw).comp (c5_wR z₁ z₂ u t Tw))))
    ((Word.assoc (.atom z₁) (.atom z₂) (c5_wA' u t Tw)).comp
      (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t)) Tw)) :=
  .trans (.compL _ (.idComp _)) (.trans (.compAssoc _ _ _) (.compAssoc _ _ _))

/-- **The `W`-step**: the bookkeeping square after the hexagon, with the unit `c5_EJ` absorbed on the left, is the
`κ`-square of the carry followed by `c5_Q₂` (`Cell.eval_unique`). -/
theorem c5_PW :
    IsModif (compNat (sqIdLeft (𝟙 (z₁ ⊗ z₂) ⊗ₘ assoc u t Tw.eval) (c5_EJ u t Tw)) (c5_Qpost u t Tw))
      (compNat (slotKappa z₁ z₂ (assoc u t Tw.eval)) (c5_Q₂ u t Tw))
      (c5_cPhi u t Tw).eval.hom (c5_cPhi' u t Tw).eval.hom := by
  have h := congrArg Iso.hom (Cell.eval_unique
    (.trans (.compL (c5_wGa u t Tw) (c5_cPhi u t Tw)) (c5_cellCompNat (.assocNatR _ _ _) (c5_Q₂Cell u t Tw)))
    (.trans (c5_cellCompNat (c5_cIdLeftEJ u t Tw) (c5_QpostCell u t Tw)) (.compR (c5_cPhi' u t Tw) (c5_wAp z₁ z₂ u t Tw))))
  simp only [c5_eval_trans_hom, c5_eval_compL_hom, c5_eval_compR_hom, c5_cellCompNat_eval, c5_QpostCell_eval,
    c5_Q₂Cell_eval, ← c5_cIdLeftEJ_eval, ← c5_cKappa_eval'] at h
  exact h


/-! ### C5: the assembly (G2 worker) -/

/-- The `S`-letter square of `sqC3rest` (`squarePaste` of the `S`-letter against `a_{I,u⊗t,T}` with `blockInterchange`). -/
abbrev c5_P₀ :=
  squarePaste
    (whiskerLeftIso (assoc (unitObj B) (u ⊗ t) Tw.eval) (tensorIdRight S (u ⊗ t) Tw.eval).symm ≪≫
      (assocNat S (𝟙 (u ⊗ t)) (𝟙 Tw.eval)).symm ≪≫
      whiskerRightIso (trWhisk (tensorIdRight S u t).symm Tw.eval) (assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval))
    (blockInterchange S (assoc u t Tw.eval))

/-- `Σ`: `n`'s `S`-square, `sqLunitBundle` pasted with `c5_P₀`. -/
abbrev c5_Sigma := compNat (sqLunitBundle u t Tw.eval) (c5_P₀ u t Tw S)

/-- `N`: the carry `lunitInvNaturality a ⊙ blockInterchange S a` (`srcBottomPast S a` without its `κ`). -/
abbrev c5_N := compNat (lunitInvNaturality (assoc u t Tw.eval)) (blockInterchange S (assoc u t Tw.eval))

/-- The coherence squares of `n` after `Σ`. -/
abbrev c5_Zn :=
  compNat (pentSq'' (z₁ ⊗ z₂) u t Tw.eval ≪≫ (λ_ _).symm) (compNat (sqIdRightZ u t Tw.eval) (sqBraidRest u t Tw.eval z₁ z₂))

/-- `c5_J` rebracketed to `(L•_{A'} ⊙ (S ⊗ U_{A'})) ⊙ p`. -/
def c5_J' : (lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ≫ ((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 Tw.eval) ≅
    (lunitInv ((u ⊗ t) ⊗ Tw.eval) ≫ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval))) ≫
      ((assoc z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) :=
  c5_J u t Tw S ≪≫ (α_ _ _ _).symm

/-- `c5_Pi` in the form the slide needs: the unit `c5_EJ`, then `c5_J'` backwards. -/
theorem c5_Pi_hom :
    (c5_Pi u t Tw S).hom =
      (ρ_ _).inv ≫ (lunitInv ((u ⊗ t) ⊗ Tw.eval) ≫ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval))) ◁ (c5_EJ u t Tw).hom ≫
        (α_ _ _ _).inv ≫ (c5_J' u t Tw S).inv ▷ assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval := by
  have h := congrArg Iso.hom (c5_Pi_J u t Tw S)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right'_iso,
    Category.assoc, Category.id_comp, Category.comp_id] at h
  rw [← cancel_mono ((c5_J u t Tw S).hom ▷ assoc (z₁ ⊗ z₂) (u ⊗ t) Tw.eval), h]
  simp only [c5_J', Iso.trans_inv, Iso.symm_inv, comp_whiskerRight, Category.assoc, 
    inv_hom_whiskerRight, Category.comp_id]
  bicategory

/-- **Step 0**: `sqAfterC4` re-associated to `compNat Σ Zn`. -/
theorem c5_step0 :
    IsModif (sqAfterC4 u t Tw.eval S) (compNat (c5_Sigma u t Tw S) (c5_Zn u t Tw))
      (lunitInv (u ⊗ (t ⊗ Tw.eval)) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv)
      ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) :=
  (IsModif.whiskerLeft (sqLunitBundle u t Tw.eval) (IsModif.associator (c5_P₀ u t Tw S) _ _)).comp
    (IsModif.associator_inv _ _ _)

/-- **Step 3** (the slide): `compNat Σ Qpost` to `compNat N (compNat (sqIdLeft (U_Z ⊗ a) c5_EJ) Qpost)`. -/
theorem c5_step3 :
    IsModif (compNat (c5_Sigma u t Tw S) (c5_Qpost u t Tw))
      (compNat (c5_N u t Tw S) (compNat (sqIdLeft (𝟙 (z₁ ⊗ z₂) ⊗ₘ assoc u t Tw.eval) (c5_EJ u t Tw)) (c5_Qpost u t Tw)))
      ((lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval)))) ◁ (λ_ _).inv)
      ((c5_J' u t Tw S).hom ▷ _ ≫ (α_ _ _ _).hom) := by
  have h := c5_slide (c5_N u t Tw S) (c5_EJ u t Tw) (c5_J' u t Tw S) (c5_Qpost u t Tw) (c5_Pi u t Tw S)
    (c5_Pi_hom u t Tw S)
  rw [← c5_Sigma_eq] at h
  exact h

/-- **Step 5**: `compNat N (compNat κ Q₂)` re-associated to `sqEnd`. -/
theorem c5_step5 :
    IsModif (compNat (c5_N u t Tw S) (compNat (slotKappa z₁ z₂ (assoc u t Tw.eval)) (c5_Q₂ u t Tw))) (sqEnd u t Tw S)
      ((α_ _ _ _).hom ≫ lunitInv (u ⊗ (t ⊗ Tw.eval)) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv)
      ((α_ _ _ _).hom ≫ lunitInv ((u ⊗ t) ⊗ Tw.eval) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv) := by
  rw [c5_sqEnd_eq, srcBottomPast_eq_compNat]
  exact (IsModif.associator _ _ _).comp
    ((IsModif.whiskerLeft (lunitInvNaturality (assoc u t Tw.eval)) (IsModif.associator_inv _ _ _)).comp
      (IsModif.associator_inv _ _ _))

/-- **The composite of the six steps.** -/
theorem c5_total :
    IsModif (sqAfterC4 u t Tw.eval S) (sqEnd u t Tw S)
      ((lunitInv (u ⊗ (t ⊗ Tw.eval)) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫
        (lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval)))) ◁ (c5_cBotMove u t Tw).eval.hom ≫
        (lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval)))) ◁
          ((assoc z₁ z₂ (u ⊗ (t ⊗ Tw.eval)) ≫
            (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫
              assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)) ◁
          ((trWhisk (hexRVar₁ (z₁ ⊗ z₂) u t).symm Tw.eval).hom ▷
            (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (assoc u t ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
              (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))))) ≫
        (lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval)))) ◁ (λ_ _).inv ≫
        (lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval)))) ◁ (c5_cPhi u t Tw).eval.hom ≫
        ((α_ _ _ _).hom ≫ lunitInv (u ⊗ (t ⊗ Tw.eval)) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv))
      (((lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫
        ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ≫ ((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 Tw.eval)) ◁ (c5_cTopMove u t Tw).eval.hom ≫
        ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ≫ ((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 Tw.eval)) ◁
          (𝟙 _ ◁ ((trWhisk (hexRVar₁ (z₁ ⊗ z₂) u t).symm Tw.eval).hom ▷
            (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval)))) ≫
        ((c5_J' u t Tw S).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
        (lunitInv ((u ⊗ t) ⊗ Tw.eval) ≫ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval))) ◁ (c5_cPhi' u t Tw).eval.hom ≫
        ((α_ _ _ _).hom ≫ lunitInv ((u ⊗ t) ⊗ Tw.eval) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv)) :=
  (c5_step0 u t Tw S).comp ((IsModif.whiskerLeft (c5_Sigma u t Tw S) (c5_P1 u t Tw)).comp
    ((IsModif.whiskerLeft (c5_Sigma u t Tw S) (c5_hex_step u t Tw)).comp ((c5_step3 u t Tw S).comp
      ((IsModif.whiskerLeft (c5_N u t Tw S) (c5_PW u t Tw)).comp (c5_step5 u t Tw S)))))


/-- `(h₁ ≪≫ h₂) ⊗ U_Q` backwards is the two factors backwards (`trIso_trans_hom` on the inverse). -/
theorem c5_trIso_trans_inv {X Y : B} {f g k : X ⟶ Y} (a : f ≅ g) (b : g ≅ k) (Q : B) :
    (trIso (a ≪≫ b) Q).inv = (trIso b Q).inv ≫ (trIso a Q).inv := by
  rw [show (trIso (a ≪≫ b) Q).inv = (trIso (b.symm ≪≫ a.symm) Q).hom from rfl, trIso_trans_hom]; rfl

/-- `(h₁ ≪≫ h₂) ⊗ U_Q` backwards, for `trWhisk`. -/
theorem c5_trWhisk_trans_inv {X Y : B} {f g k : X ⟶ Y} (a : f ≅ g) (b : g ≅ k) (Q : B) :
    (trWhisk (a ≪≫ b) Q).inv = (trWhisk b Q).inv ≫ (trWhisk a Q).inv :=
  c5_trIso_trans_inv a b Q

/-- The 2-cell of `mergeUnder₂`, with the implicit 1-cells of the two factors as they are (so that it rewrites). -/
theorem c5_mergeUnder₂_hom :
    (mergeUnder₂ z₁ z₂ u t Tw).hom =
      (rebr (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor Tw))
          (.whiskerL (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) Tw)))
        (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw
          (wHexR ((Obj.atom z₁).tensor (.atom z₂)) (.atom u) (.atom t)))).hom ≫
      (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫
          assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval) ◁
        ((trWhisk (hexRVar₁ (z₁ ⊗ z₂) u t).symm Tw.eval).hom ▷
          (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (assoc u t ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
            (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))))) := rfl

/-- **The move below of `stageIII_merge` is the composite of the steps.** -/
theorem c5_Tu_eq :
    stageIIIMergeTu u t Tw S =
      (lunitInv (u ⊗ (t ⊗ Tw.eval)) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫
        (lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval)))) ◁ (c5_cBotMove u t Tw).eval.hom ≫
        (lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval)))) ◁
          ((assoc z₁ z₂ (u ⊗ (t ⊗ Tw.eval)) ≫
            (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫
              assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)) ◁
          ((trWhisk (hexRVar₁ (z₁ ⊗ z₂) u t).symm Tw.eval).hom ▷
            (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (assoc u t ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
              (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))))) ≫
        (lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval)))) ◁ (λ_ _).inv ≫
        (lunitInv (u ⊗ (t ⊗ Tw.eval)) ≫ (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ Tw.eval)))) ◁ (c5_cPhi u t Tw).eval.hom ≫
        ((α_ _ _ _).hom ≫ lunitInv (u ⊗ (t ⊗ Tw.eval)) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv) := by
  simp only [stageIIIMergeTu, c5_mergeUnder₂_hom, bicategoricalComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, 
    Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
    c5_cBotMove, c5_cBot₀, c5_cPhi, c5_eval_trans_hom, c5_eval_symm_hom, c5_eval_compL_hom,
    c5_eval_compR_hom]
  simp only [c5_eval_idComp, c5_eval_compAssoc, c5_eval_assocUnit]
  dsimp only [Word.eval, Obj.eval]
  bicategory

/-- **The move above of `stageIII_merge` is the composite of the steps.** -/
theorem c5_Ut_eq :
    stageIIIMergeUt u t Tw S =
      ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫
        ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ≫ ((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 Tw.eval)) ◁ (c5_cTopMove u t Tw).eval.hom ≫
        ((lunitInv (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ≫ ((S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ⊗ₘ 𝟙 Tw.eval)) ◁
          (𝟙 _ ◁ ((trWhisk (hexRVar₁ (z₁ ⊗ z₂) u t).symm Tw.eval).hom ▷
            (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 (u ⊗ t) ⊗ₘ assoc z₁ z₂ Tw.eval)))) ≫
        ((c5_J' u t Tw S).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
        (lunitInv ((u ⊗ t) ⊗ Tw.eval) ≫ (S ⊗ₘ 𝟙 ((u ⊗ t) ⊗ Tw.eval))) ◁ (c5_cPhi' u t Tw).eval.hom ≫
        ((α_ _ _ _).hom ≫ lunitInv ((u ⊗ t) ⊗ Tw.eval) ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv) := by
  simp only [stageIIIMergeUt, s1tPostTail, jusTail, c5_J', c5_J, bicategoricalComp, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
    comp_whiskerRight, c5_cTopMove, c5_cMergeR, c5_cPhi', c5_eval_trans_hom, c5_eval_symm_hom, c5_eval_compL_hom,
    c5_eval_compR_hom]
  simp only [c5_eval_idComp, c5_eval_compAssoc, c5_eval_whiskerRComp, c5_eval_whiskerR, c5_eval_symm]
  rw [c5_trWhisk_trans_inv (hexRVar₁ (z₁ ⊗ z₂) u t)]
  dsimp only [Word.eval, Obj.eval]
  bicategory

/-- **(C5) Stage III, the merge.** Below: `mergeUnder₂` (its `rebr` and `hexRVar₁ Z u t ⊗ U_T` backwards) after the unit
of `a_{z₁,z₂,u⊗(t⊗T)}`. Above: the braid letters merged under `⊗ U_T`, the same hexagon backwards, `tensorIdRight`,
then `lunitInvTensor (u⊗t) T`, `a•_{I,u⊗t,T}` past the `S`-letter, the unit of `a_{z₁,z₂,(u⊗t)⊗T}`. Both squares are
coherence around the one hexagon: see the route in `JumpStageIII_stmt.lean`. -/
theorem stageIII_merge :
    IsModif (sqAfterC4 u t Tw.eval S) (sqEnd u t Tw S) (stageIIIMergeTu u t Tw S) (stageIIIMergeUt u t Tw S) :=
  IsModif.congr_cell (c5_total u t Tw S) (c5_Tu_eq u t Tw S).symm (c5_Ut_eq u t Tw S).symm

end StageIIIMerge

section StageI

variable (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)


/-- The move below of Stage I, as printed from the pasting. -/
def stageIMoveTu :=
  (tlWhisk u (tensorLeftComp₃ t (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm ≪≫
            (tensorLeftComp₃ u (𝟙 t ⊗ₘ lunitInv T) (𝟙 t ⊗ₘ (S ⊗ₘ 𝟙 T)) (𝟙 t ⊗ₘ assoc z₁ z₂ T)).symm).hom ≫
          (tlComp₁₂ u (middleTwoUnitorRev' t T)).hom ▷ ((𝟙 u ⊗ₘ (𝟙 t ⊗ₘ (S ⊗ₘ 𝟙 T))) ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ T))) ≫
          (α_ _ _ _).hom ≫ (𝟙 u ⊗ₘ (runitInv t ⊗ₘ 𝟙 T)) ◁ (α_ _ _ _).inv ≫
          (𝟙 u ⊗ₘ (runitInv t ⊗ₘ 𝟙 T)) ◁ ((tlComp₂₂ u (assocNat (𝟙 t) S (𝟙 T)).symm).hom ▷ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ T))) ≫
          (𝟙 u ⊗ₘ (runitInv t ⊗ₘ 𝟙 T)) ◁ (α_ _ _ _).hom

end StageI

section StageIIPaste

variable (u t T z₁ z₂ : B)


/-- The move below of Stage II, as printed from the pasting. -/
def stageIIMoveTu (S : unitObj B ⟶ z₁ ⊗ z₂) :=
  (α_ (𝟙 u ⊗ₘ runitInv t ⊗ₘ 𝟙 T) (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T) ((𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) T) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ T))).inv ≫ (ρ_ ((𝟙 u ⊗ₘ runitInv t ⊗ₘ 𝟙 T) ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T))).inv ▷ ((𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) T) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ ((𝟙 u ⊗ₘ runitInv t ⊗ₘ 𝟙 T) ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S) ⊗ₘ 𝟙 T)) (𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ T)) ((𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) T) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ T))).hom ≫ (tlComp₂₃ u (jumpUnderCellR T t S)).hom ▷ (𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) T) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ (𝟙 u ⊗ₘ lunitInv t ⊗ₘ 𝟙 T) (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T)).inv ▷ (𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) T) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ T)) ≫ (tlComp₁₂ u (lunitInvTensor t T) ≪≫ middleTwoUnitorRev' u (t ⊗ T) ▷ᵢ (𝟙 u ⊗ₘ assocInv (unitObj B) t T) ≪≫ α_ (runitInv u ⊗ₘ 𝟙 (t ⊗ T)) (assoc u (unitObj B) (t ⊗ T)) (𝟙 u ⊗ₘ assocInv (unitObj B) t T)).hom ▷ (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ▷ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ (𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) T) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ (runitInv u ⊗ₘ 𝟙 (t ⊗ T)) (assoc u (unitObj B) (t ⊗ T) ≫ (𝟙 u ⊗ₘ assocInv (unitObj B) t T)) (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)).hom ▷ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ (𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) T) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ T)) ≫ ((runitInv u ⊗ₘ 𝟙 (t ⊗ T)) ◁ (α_ (assoc u (unitObj B) (t ⊗ T)) (𝟙 u ⊗ₘ assocInv (unitObj B) t T) (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≪≫ assoc u (unitObj B) (t ⊗ T) ◁ᵢ tlComp₂₂ u ((assocInvNat S (𝟙 t) (𝟙 T)).symm ≪≫ tensorIdRight S t T ▷ᵢ assocInv (z₁ ⊗ z₂) t T) ≪≫ (α_ (assoc u (unitObj B) (t ⊗ T)) (𝟙 u ⊗ₘ S ⊗ₘ 𝟙 (t ⊗ T)) (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t T)).symm ≪≫ (assocNat (𝟙 u) S (𝟙 (t ⊗ T))).symm ▷ᵢ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t T) ≪≫ α_ ((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 (t ⊗ T)) (assoc u (z₁ ⊗ z₂) (t ⊗ T)) (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t T)).hom) ▷ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ (𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) T) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ T)) ≫ (α_ (runitInv u ⊗ₘ 𝟙 (t ⊗ T)) ((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 (t ⊗ T)) (assoc u (z₁ ⊗ z₂) (t ⊗ T) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t T))).inv ▷ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ (𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) T) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ T)) ≫ (jumpUnderCellR (t ⊗ T) u S).hom ▷ (assoc u (z₁ ⊗ z₂) (t ⊗ T) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t T)) ▷ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 T) ▷ (𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) T) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ T))

end StageIIPaste

section StageIIIPaste

variable (u t : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)


/-- The move below of Stage III, as printed from the pasting: the associators of the re-bracketing, step A
(`lunitInvTensor u (t⊗T)`), step B, C3's move, the unitors of the split, C4's move, C5's move (`stageIIIMergeTu`). -/
def stageIIIMoveTu :=
  (α_
            (((lunitInv u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                ((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval))) ≫
              assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval))
            (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval)
            (𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
              (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
        (α_ ((lunitInv u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫ ((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)))
              (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval))
              ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                  (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
          (α_ (lunitInv u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)))
                ((assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                  (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                    𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                      (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
            (lunitInv u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ◁
                (α_ ((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ Tw.eval)) (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval))
                    ((assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                      (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                        𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                          (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
              (lunitInvTensor u (t ⊗ Tw.eval)).hom ▷
                  (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                    (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                      (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                        (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                          𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                            (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫
                (α_ (lunitInv (u ⊗ t ⊗ Tw.eval)) (assocInv (unitObj B) u (t ⊗ Tw.eval))
                      (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                        (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                          (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                            (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                              𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                                (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
                  lunitInv (u ⊗ t ⊗ Tw.eval) ◁
                      (α_ (assocInv (unitObj B) u (t ⊗ Tw.eval)) ((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ Tw.eval))
                          ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                            (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                              (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                                  (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).inv ≫
                    lunitInv (u ⊗ t ⊗ Tw.eval) ◁
                        (ρ_ (assocInv (unitObj B) u (t ⊗ Tw.eval) ≫ ((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ Tw.eval)))).inv ▷
                          ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                            (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                              (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                                  (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫
                      lunitInv (u ⊗ t ⊗ Tw.eval) ◁
                          (α_ (assocInv (unitObj B) u (t ⊗ Tw.eval) ≫ ((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ Tw.eval)))
                              (𝟙 (((z₁ ⊗ z₂) ⊗ u) ⊗ t ⊗ Tw.eval))
                              ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                                (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                                  (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                    𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                                      (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
                        lunitInv (u ⊗ t ⊗ Tw.eval) ◁
                            ((assocInvNat S (𝟙 u) (𝟙 (t ⊗ Tw.eval))).symm ≪≫
                                  tensorIdRight S u (t ⊗ Tw.eval) ▷ᵢ assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval)).hom ▷
                              (𝟙 (((z₁ ⊗ z₂) ⊗ u) ⊗ t ⊗ Tw.eval) ≫
                                (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                                  (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                                    (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                      𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                                        (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫
                          lunitInv (u ⊗ t ⊗ Tw.eval) ◁
                              (λ_ ((S ⊗ₘ 𝟙 (u ⊗ t ⊗ Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval))).inv ▷
                                (𝟙 (((z₁ ⊗ z₂) ⊗ u) ⊗ t ⊗ Tw.eval) ≫
                                  (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                                    (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                                      (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                        𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                                          (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫ (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫
                            lunitInv (u ⊗ t ⊗ Tw.eval) ◁
                                (α_ (𝟙 (unitObj B ⊗ u ⊗ t ⊗ Tw.eval))
                                    ((S ⊗ₘ 𝟙 (u ⊗ t ⊗ Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval))
                                    (𝟙 (((z₁ ⊗ z₂) ⊗ u) ⊗ t ⊗ Tw.eval) ≫
                                      (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                                        (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                                          (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                            𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                                              (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫
                                                (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
                              (α_ (lunitInv (u ⊗ t ⊗ Tw.eval)) (𝟙 (unitObj B ⊗ u ⊗ t ⊗ Tw.eval))
                                    (((S ⊗ₘ 𝟙 (u ⊗ t ⊗ Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval)) ≫
                                      𝟙 (((z₁ ⊗ z₂) ⊗ u) ⊗ t ⊗ Tw.eval) ≫
                                        (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                                          (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                                            (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                              𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                                                (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫
                                                  (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).inv ≫
                                (ρ_ (lunitInv (u ⊗ t ⊗ Tw.eval))).hom ▷
                                    (((S ⊗ₘ 𝟙 (u ⊗ t ⊗ Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval)) ≫
                                      𝟙 (((z₁ ⊗ z₂) ⊗ u) ⊗ t ⊗ Tw.eval) ≫
                                        (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫
                                          (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval)) ≫
                                            (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫
                                              𝟙 (u ⊗ (t ⊗ z₁ ⊗ z₂) ⊗ Tw.eval) ≫
                                                (𝟙 u ⊗ₘ assoc t (z₁ ⊗ z₂) Tw.eval) ≫
                                                  (𝟙 u ⊗ₘ 𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫
                                  stageIIIMergeTu u t Tw S

end StageIIIPaste

end
end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section C6HelpersMonoidal

section C6Helpers

variable (W : B)

/-- `map₂ (𝟙 ×ₘ e.hom)` is `(tlWhisk W e).hom` (definitional). -/
theorem map₂_id_prod_iso_hom {Y Z : B} {x y : Y ⟶ Z} (e : x ≅ y) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ e.hom) = (tlWhisk W e).hom := rfl

/-- `map₂ (𝟙 ×ₘ e.inv)` is `(tlWhisk W e).inv` (definitional). -/
theorem map₂_id_prod_iso_inv {Y Z : B} {x y : Y ⟶ Z} (e : x ≅ y) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ e.inv) = (tlWhisk W e).inv := rfl

/-- `trComp₂₁ (Iso.refl) W ≪≫ trComp₁₃ h W` (the generated form of a whiskered three-cell rewriting) is `trComp₂₃ h W`. -/
theorem trComp₂₁_refl_trans_trComp₁₃ {Y Z Z₁' Z₂' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'}
    {c' : Z₂' ⟶ V} (h : a ≫ b ≅ a' ≫ b' ≫ c') :
    trComp₂₁ (Iso.refl (a ≫ b)) W ≪≫ trComp₁₃ h W = trComp₂₃ h W := by
  ext
  simp only [trComp₂₁, trComp₁₃, trComp₂₃, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)


/-- `U_W ⊗ −` on a whiskered-right isomorphism, through the tensorators. -/
theorem tlWhisk_whiskerRightIso {X' Y' Z : B} {x x' : X' ⟶ Y'} (e : x ≅ x') (y : Y' ⟶ Z) :
    tlWhisk W (whiskerRightIso e y) =
      (tensorLeftComp W x y).symm ≪≫ whiskerRightIso (tlWhisk W e) (𝟙 W ⊗ₘ y) ≪≫ tensorLeftComp W x' y := by
  ext; simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact map₂_id_prod_whiskerRight W e.hom y

/-- `U_W ⊗ −` on a whiskered-left isomorphism, through the tensorators. -/
theorem tlWhisk_whiskerLeftIso {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z} (e : y ≅ y') :
    tlWhisk W (whiskerLeftIso x e) =
      (tensorLeftComp W x y).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ x) (tlWhisk W e) ≪≫ tensorLeftComp W x y' := by
  ext; simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact map₂_id_prod_whiskerLeft W x e.hom

/-- `U_W ⊗ −` on the associator of `B`, through the tensorators. -/
theorem tlWhisk_associator {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    tlWhisk W (α_ f g h) =
      (tensorLeftComp W (f ≫ g) h).symm ≪≫ whiskerRightIso (tensorLeftComp W f g).symm (𝟙 W ⊗ₘ h) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ f) (tensorLeftComp W g h) ≪≫ tensorLeftComp W f (g ≫ h) := by
  ext; simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact map₂_id_prod_associator_hom W f g h

/-- `U_W ⊗ −` on the left unitor of `B`, through the tensorator and the unit constraint. -/
theorem tlWhisk_leftUnitor {Y Z : B} (f : Y ⟶ Z) :
    tlWhisk W (λ_ f) =
      (tensorLeftComp W (𝟙 Y) f).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (W, Y)) (𝟙 W ⊗ₘ f) ≪≫
        λ_ (𝟙 W ⊗ₘ f) := by
  ext; simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact map₂_id_prod_leftUnitor_hom W f

end C6Helpers

end C6HelpersMonoidal

end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section


/-- `jumpUnderStrand w T S` with its fourth move written as the whiskered jump `jumpUnderCellR T w S`. -/
theorem jumpUnderStrand_eq (w T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpUnderStrand w T S =
      (tensorLeftComp₃ w (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm ≪⊗≫
        whiskerRightIso (middleTwoUnitorRev' w T) ((𝟙 w ⊗ₘ (S ⊗ₘ 𝟙 T)) ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
        whiskerLeftIso (runitInv w ⊗ₘ 𝟙 T)
          (whiskerRightIso (assocNat (𝟙 w) S (𝟙 T)).symm (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
        whiskerRightIso (jumpUnderCellR T w S) (assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
        whiskerRightIso (lunitInvTensor w T)
          (((S ⊗ₘ 𝟙 w) ⊗ₘ 𝟙 T) ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫
            (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
        whiskerLeftIso (lunitInv (w ⊗ T))
          (whiskerRightIso
            ((assocInvNat S (𝟙 w) (𝟙 T)).symm ≪≫
              whiskerRightIso (tensorIdRight S w T) (assocInv (z₁ ⊗ z₂) w T))
            ((braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ T))) ≪⊗≫
        whiskerLeftIso (lunitInv (w ⊗ T)) (whiskerLeftIso (S ⊗ₘ 𝟙 (w ⊗ T))
          (whiskerRightIso (assocUnit z₁ z₂ (w ⊗ T))
            (assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫
              (𝟙 w ⊗ₘ assoc z₁ z₂ T)))) ≪⊗≫
        Iso.refl _ := by
  rw [jumpUnderStrand, trComp₂₁_refl_trans_trComp₁₃, trComp₂₃_jumpUnderCell]

section C6Blocks

variable {C : Type*} [Bicategory C]

/-- Block A: a 2-cell `X` on the tail letter commutes with a move `m ; τ` on the first letter and the associator that
regroups its two result letters. -/
theorem c6_blockA {o₀ o₁ o₂ o₃ : C} {a₁ b₁₂ : o₀ ⟶ o₁} {b₁ : o₀ ⟶ o₂} {b₂ : o₂ ⟶ o₁} {M N : o₁ ⟶ o₃}
    (m : a₁ ⟶ b₁₂) (τ : b₁₂ ⟶ b₁ ≫ b₂) (X : M ⟶ N) {w : o₀ ⟶ o₃} (rest : b₁ ≫ b₂ ≫ N ⟶ w) :
    m ▷ M ≫ τ ▷ M ≫ (α_ b₁ b₂ M).hom ≫ b₁ ◁ b₂ ◁ X ≫ rest =
      a₁ ◁ X ≫ m ▷ N ≫ τ ▷ N ≫ (α_ b₁ b₂ N).hom ≫ rest := by
  rw [whisker_exchange_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]

/-- Block B1: a 2-cell `X` on the last letter passes a two-to-three move `τ₁ ; j ; τ₂ ; τ₃` on the letters before it. -/
theorem c6_blockB1 {o₀ o₁ o₂ o₃ o₄ o₅ : C} {b₁ : o₀ ⟶ o₁} {c₁ : o₁ ⟶ o₂} {bc d : o₀ ⟶ o₂} {d₁ : o₀ ⟶ o₃}
    {d₂₃ : o₃ ⟶ o₂} {d₂ : o₃ ⟶ o₄} {d₃ : o₄ ⟶ o₂} {n m : o₂ ⟶ o₅}
    (X : n ⟶ m) (τ₁ : b₁ ≫ c₁ ⟶ bc) (j : bc ⟶ d) (τ₂ : d ⟶ d₁ ≫ d₂₃) (τ₃ : d₂₃ ⟶ d₂ ≫ d₃)
    {w : o₀ ⟶ o₅} (rest : d₁ ≫ d₂ ≫ d₃ ≫ m ⟶ w) :
    b₁ ◁ c₁ ◁ X ≫ (α_ b₁ c₁ m).inv ≫ τ₁ ▷ m ≫ j ▷ m ≫ τ₂ ▷ m ≫ (α_ d₁ d₂₃ m).hom ≫ d₁ ◁ (τ₃ ▷ m) ≫
        d₁ ◁ (α_ d₂ d₃ m).hom ≫ rest =
      (α_ b₁ c₁ n).inv ≫ τ₁ ▷ n ≫ j ▷ n ≫ τ₂ ▷ n ≫ (α_ d₁ d₂₃ n).hom ≫ d₁ ◁ (τ₃ ▷ n) ≫ d₁ ◁ (α_ d₂ d₃ n).hom ≫
        d₁ ◁ d₂ ◁ d₃ ◁ X ≫ rest := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc]
  congr 5
  rw [← whiskerLeft_comp_assoc, whisker_exchange, whiskerLeft_comp_assoc]
  congr 1
  rw [← whiskerLeft_comp_assoc, associator_naturality_right, whiskerLeft_comp_assoc]

/-- Block B2: a merge `Z` of the second letter with the tail passes a one-to-two move on the first letter and cancels
against its inverse. -/
theorem c6_blockB2 {o₀ o₁ o₂ o₃ : C} {d₁ e₁₂ : o₀ ⟶ o₁} {e₁ : o₀ ⟶ o₂} {e₂ : o₂ ⟶ o₁} {p q : o₁ ⟶ o₃}
    (Z : p ≅ q) (l : d₁ ⟶ e₁₂) (τ : e₁₂ ⟶ e₁ ≫ e₂) {w : o₀ ⟶ o₃} (rest : e₁ ≫ e₂ ≫ p ⟶ w) :
    d₁ ◁ Z.hom ≫ l ▷ q ≫ τ ▷ q ≫ (α_ e₁ e₂ q).hom ≫ e₁ ◁ e₂ ◁ Z.inv ≫ rest =
      l ▷ p ≫ τ ▷ p ≫ (α_ e₁ e₂ p).hom ≫ rest := by
  rw [whisker_exchange_assoc, whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp]

/-- Block B3: the merges `Ψ = d₃ ◁ X ; Y` of the tail letters pass the one-to-two move `l ; τ` on the first letter and the
two-to-two move `θ₁ ; θ₂ ; θ₃ ; θ₄` on the second and third letters. -/
theorem c6_blockB3 {o₀ o₁ o₂ o₃ o₄ o₅ o₆ : C} {d₁ e₁₂ : o₀ ⟶ o₁} {e₁ : o₀ ⟶ o₂} {e₂ : o₂ ⟶ o₁} {d₂ : o₁ ⟶ o₃}
    {d₃ : o₃ ⟶ o₄} {n m : o₄ ⟶ o₅} {m' : o₃ ⟶ o₅} {ed gg : o₂ ⟶ o₃} {g₁' g₁ : o₂ ⟶ o₆} {g₂ : o₆ ⟶ o₃}
    (X : n ⟶ m) (Y : d₃ ≫ m ⟶ m') (l : d₁ ⟶ e₁₂) (τ : e₁₂ ⟶ e₁ ≫ e₂) (θ₁ : e₂ ≫ d₂ ⟶ ed) (θ₂ : ed ⟶ gg)
    (θ₃ : gg ⟶ g₁' ≫ g₂) (θ₄ : g₁' ≫ g₂ ⟶ g₁ ≫ g₂) {w : o₀ ⟶ o₅} (rest : e₁ ≫ g₁ ≫ g₂ ≫ m' ⟶ w) :
    d₁ ◁ d₂ ◁ d₃ ◁ X ≫ d₁ ◁ d₂ ◁ Y ≫ l ▷ (d₂ ≫ m') ≫ τ ▷ (d₂ ≫ m') ≫ (α_ e₁ e₂ (d₂ ≫ m')).hom ≫
        e₁ ◁ (α_ e₂ d₂ m').inv ≫ e₁ ◁ (θ₁ ▷ m') ≫ e₁ ◁ (θ₂ ▷ m') ≫ e₁ ◁ (θ₃ ▷ m') ≫ e₁ ◁ (θ₄ ▷ m') ≫
        e₁ ◁ (α_ g₁ g₂ m').hom ≫ rest =
      l ▷ (d₂ ≫ d₃ ≫ n) ≫ τ ▷ (d₂ ≫ d₃ ≫ n) ≫ (α_ e₁ e₂ (d₂ ≫ d₃ ≫ n)).hom ≫ e₁ ◁ (α_ e₂ d₂ (d₃ ≫ n)).inv ≫
        e₁ ◁ (θ₁ ▷ (d₃ ≫ n)) ≫ e₁ ◁ (θ₂ ▷ (d₃ ≫ n)) ≫ e₁ ◁ (θ₃ ▷ (d₃ ≫ n)) ≫ e₁ ◁ (θ₄ ▷ (d₃ ≫ n)) ≫
        e₁ ◁ (α_ g₁ g₂ (d₃ ≫ n)).hom ≫ e₁ ◁ g₁ ◁ g₂ ◁ (d₃ ◁ X ≫ Y) ≫ rest := by
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]
  congr 3
  simp only [← whiskerLeft_comp_assoc]
  congr 2
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, associator_naturality_right]

/-- Two nested left whiskerings of an isomorphism and its inverse cancel. -/
theorem c6_cancel₂ {o₀ o₁ o₂ o₃ : C} (f : o₀ ⟶ o₁) (g : o₁ ⟶ o₂) {h h' : o₂ ⟶ o₃} (e : h ≅ h')
    {w : o₀ ⟶ o₃} (rest : f ≫ g ≫ h ⟶ w) : f ◁ g ◁ e.hom ≫ f ◁ g ◁ e.inv ≫ rest = rest := by
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id,
    Category.id_comp]

/-- A left-then-right whiskered isomorphism and its inverse around the inverse associator cancel. -/
theorem c6_cancel₃ {o₀ o₁ o₂ o₃ : C} (f : o₀ ⟶ o₁) {g g' : o₁ ⟶ o₂} (e : g ≅ g') (h : o₂ ⟶ o₃)
    {w : o₀ ⟶ o₃} (rest : (f ≫ g) ≫ h ⟶ w) :
    f ◁ (e.hom ▷ h) ≫ (α_ f g' h).inv ≫ (f ◁ e.inv) ▷ h ≫ rest = (α_ f g h).inv ≫ rest := by
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, id_whiskerRight, Category.id_comp]


/-- Block B5: the tail bookkeeping `φ₁ ; … ; φ₈` under the two head letters passes the move `ju` on the head letters. -/
theorem c6_blockB5 {o₀ o₁ o₂ o₃ o₄ : C} {e₁ : o₀ ⟶ o₁} {g₁ : o₁ ⟶ o₂} {s : o₀ ⟶ o₂} {T₀ T₁ T₂ T₃ T₄ T₅ T₆ T₇ : o₂ ⟶ o₄}
    {p : o₂ ⟶ o₃} {c : o₃ ⟶ o₄} (φ₁ : T₀ ⟶ T₁) (φ₂ : T₁ ⟶ T₂) (φ₃ : T₂ ⟶ T₃) (φ₄ : T₃ ⟶ T₄) (φ₅ : T₄ ⟶ T₅)
    (φ₆ : T₅ ⟶ T₆) (φ₇ : T₆ ⟶ T₇) (φ₈ : T₇ ⟶ p ≫ c) (ju : e₁ ≫ g₁ ⟶ s) {w : o₀ ⟶ o₄} (rest : (s ≫ p) ≫ c ⟶ w) :
    e₁ ◁ g₁ ◁ φ₁ ≫ e₁ ◁ g₁ ◁ φ₂ ≫ e₁ ◁ g₁ ◁ φ₃ ≫ e₁ ◁ g₁ ◁ φ₄ ≫ e₁ ◁ g₁ ◁ φ₅ ≫ e₁ ◁ g₁ ◁ φ₆ ≫ e₁ ◁ g₁ ◁ φ₇ ≫
        e₁ ◁ g₁ ◁ φ₈ ≫ e₁ ◁ (α_ g₁ p c).inv ≫ (α_ e₁ (g₁ ≫ p) c).inv ≫ (α_ e₁ g₁ p).inv ▷ c ≫ (ju ▷ p) ▷ c ≫ rest =
      (α_ e₁ g₁ T₀).inv ≫ ju ▷ T₀ ≫ s ◁ (φ₁ ≫ φ₂ ≫ φ₃ ≫ φ₄ ≫ φ₅ ≫ φ₆ ≫ φ₇ ≫ φ₈) ≫ (α_ s p c).inv ≫ rest := by
  calc _ = (α_ e₁ g₁ T₀).inv ≫ ((e₁ ≫ g₁) ◁ (φ₁ ≫ φ₂ ≫ φ₃ ≫ φ₄ ≫ φ₅ ≫ φ₆ ≫ φ₇ ≫ φ₈) ≫ ju ▷ (p ≫ c)) ≫
          (α_ s p c).inv ≫ rest := by
        bicategory
    _ = _ := by rw [whisker_exchange, Category.assoc]

/-- Block B6: the one-to-two move `m` on the first letter after the two-to-two move `θ₁ ; … ; θ₄` on the second and
third letters (the LHS has `m` first). -/
theorem c6_blockB6 {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ : C} {e₁ : o₀ ⟶ o₁} {f₁ : o₀ ⟶ o₂} {f₂ : o₂ ⟶ o₁} {e₂ : o₁ ⟶ o₃}
    {d₂ : o₃ ⟶ o₄} {ed gg : o₁ ⟶ o₄} {g₁' g₁ : o₁ ⟶ o₅} {g₂ : o₅ ⟶ o₄} {d₃ : o₄ ⟶ o₆} {r : o₆ ⟶ o₇}
    (m : e₁ ⟶ f₁ ≫ f₂) (θ₁ : e₂ ≫ d₂ ⟶ ed) (θ₂ : ed ⟶ gg) (θ₃ : gg ⟶ g₁' ≫ g₂) (θ₄ : g₁' ≫ g₂ ⟶ g₁ ≫ g₂)
    {w : o₀ ⟶ o₇} (rest : ((f₁ ≫ (f₂ ≫ g₁) ≫ g₂) ≫ d₃) ≫ r ⟶ w) :
    m ▷ e₂ ▷ d₂ ▷ d₃ ▷ r ≫ (α_ f₁ f₂ e₂).hom ▷ d₂ ▷ d₃ ▷ r ≫ (α_ f₁ (f₂ ≫ e₂) d₂).hom ▷ d₃ ▷ r ≫
        (f₁ ◁ (α_ f₂ e₂ d₂).hom) ▷ d₃ ▷ r ≫ (f₁ ◁ f₂ ◁ θ₁) ▷ d₃ ▷ r ≫ (f₁ ◁ f₂ ◁ θ₂) ▷ d₃ ▷ r ≫
        (f₁ ◁ f₂ ◁ θ₃) ▷ d₃ ▷ r ≫ (f₁ ◁ f₂ ◁ θ₄) ▷ d₃ ▷ r ≫ (f₁ ◁ (α_ f₂ g₁ g₂).inv) ▷ d₃ ▷ r ≫ rest =
      𝟙 _ ⊗≫ e₁ ◁ ((α_ e₂ d₂ (d₃ ≫ r)).inv ≫ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄) ▷ (d₃ ≫ r) ≫ (α_ g₁ g₂ (d₃ ≫ r)).hom) ⊗≫
        m ▷ (g₁ ≫ g₂ ≫ d₃ ≫ r) ⊗≫ rest := by
  calc _ = 𝟙 _ ⊗≫ (m ▷ (e₂ ≫ d₂ ≫ d₃ ≫ r) ≫
          (f₁ ≫ f₂) ◁ ((α_ e₂ d₂ (d₃ ≫ r)).inv ≫ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄) ▷ (d₃ ≫ r) ≫ (α_ g₁ g₂ (d₃ ≫ r)).hom)) ⊗≫
          rest := by
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

end C6Blocks


section C6UChain

variable (u t T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- Moves 2–7 of `jumpUnderStrand u (t ⊗ T) S` on the two letters `U_u ⊗ L•_{t⊗T}`, `U_u ⊗ (S ⊗ U_{t⊗T})`, the letter
`U_u ⊗ a_{z₁,z₂,t⊗T}` left aside. -/
def jusUTail :
    (𝟙 u ⊗ₘ lunitInv (t ⊗ T)) ≫ (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 (t ⊗ T))) ≅
      srcIns (u ⊗ (t ⊗ T)) S ≫
        (assocInv z₁ z₂ (u ⊗ (t ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) u (t ⊗ T) ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ T)) ≫
          assoc u (z₁ ⊗ z₂) (t ⊗ T)) :=
  whiskerRightIso (middleTwoUnitorRev' u (t ⊗ T)) (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 (t ⊗ T))) ≪⊗≫
    whiskerLeftIso (runitInv u ⊗ₘ 𝟙 (t ⊗ T)) (assocNat (𝟙 u) S (𝟙 (t ⊗ T))).symm ≪⊗≫
    whiskerRightIso (jumpUnderCellR (t ⊗ T) u S) (assoc u (z₁ ⊗ z₂) (t ⊗ T)) ≪⊗≫
    whiskerRightIso (lunitInvTensor u (t ⊗ T))
      (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 (t ⊗ T)) ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ T)) ≫ assoc u (z₁ ⊗ z₂) (t ⊗ T)) ≪⊗≫
    whiskerLeftIso (lunitInv (u ⊗ (t ⊗ T)))
      (whiskerRightIso
        ((assocInvNat S (𝟙 u) (𝟙 (t ⊗ T))).symm ≪≫
          whiskerRightIso (tensorIdRight S u (t ⊗ T)) (assocInv (z₁ ⊗ z₂) u (t ⊗ T)))
        ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ T)) ≫ assoc u (z₁ ⊗ z₂) (t ⊗ T))) ≪⊗≫
    whiskerLeftIso (lunitInv (u ⊗ (t ⊗ T))) (whiskerLeftIso (S ⊗ₘ 𝟙 (u ⊗ (t ⊗ T)))
      (whiskerRightIso (assocUnit z₁ z₂ (u ⊗ (t ⊗ T)))
        (assocInv (z₁ ⊗ z₂) u (t ⊗ T) ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ T)) ≫ assoc u (z₁ ⊗ z₂) (t ⊗ T)))) ≪⊗≫
    Iso.refl _

/-- `jumpUnderStrand u (t ⊗ T) S` is the split of `U_u ⊗ srcIns` into its three letters, then `jusUTail` beside the
third letter `U_u ⊗ a_{z₁,z₂,t⊗T}`. -/
theorem jumpUnderStrand_eq_jusUTail :
    jumpUnderStrand u (t ⊗ T) S =
      (tensorLeftComp₃ u (lunitInv (t ⊗ T)) (S ⊗ₘ 𝟙 (t ⊗ T)) (assoc z₁ z₂ (t ⊗ T))).symm ≪⊗≫
        whiskerRightIso (jusUTail u t T S) (𝟙 u ⊗ₘ assoc z₁ z₂ (t ⊗ T)) ≪⊗≫ Iso.refl _ := by
  rw [jumpUnderStrand_eq]
  ext
  simp only [jusUTail, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end C6UChain

section C6TailCell

variable (z₁ z₂ u t : B) (Tw : Obj B)

/-- The bookkeeping cell from the tu-tail word `wTailIII` to the source word of `mergeUnder₂`, in the order the strand
side produces it: the three `U_u ⊗ −` letters after `a_{u,Z,t⊗T}` merged from the right, the pair
`U_u ⊗ (a_{z₁,z₂,t⊗T} ⊙ a•_{z₁,z₂,t⊗T})` inserted (`λ⁻¹`, `ι⁻¹`, the unit of `a`, the tensorator), the fifth letter
merged, then the re-association to `cross_{u,t⊗T} ⊙ (U_u ⊗ cross_{t,T})`. -/
def c6TailCell :
    Cell (wTailIII (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw) (wMergeSrc (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw) :=
  let Z : Obj B := (Obj.atom z₁).tensor (.atom z₂)
  let tT : Obj B := (Obj.atom t).tensor Tw
  let G₂' : Word (Z.tensor tT) ((Z.tensor (.atom t)).tensor Tw) := .assocInv Z (.atom t) Tw
  let D₃' : Word ((Z.tensor (.atom t)).tensor Tw) (((Obj.atom t).tensor Z).tensor Tw) := .whiskerR (.braid Z (.atom t)) Tw
  let C₂' : Word (((Obj.atom t).tensor Z).tensor Tw) ((Obj.atom t).tensor (Z.tensor Tw)) := .assoc (.atom t) Z Tw
  let A₃' : Word ((Obj.atom t).tensor (Z.tensor Tw)) ((Obj.atom t).tensor ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw))) :=
    .whiskerL (.atom t) (.assoc (.atom z₁) (.atom z₂) Tw)
  let Pt : Word (Z.tensor tT) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor tT)) := .assoc (.atom z₁) (.atom z₂) tT
  let Pti : Word ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor tT)) (Z.tensor tT) := .assocInv (.atom z₁) (.atom z₂) tT
  let X : Word (Z.tensor tT) _ := G₂'.comp (D₃'.comp (C₂'.comp A₃'))
  let W_t : Word ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor tT)) _ := Pti.comp X
  let Qi := Word.assocInv (.atom z₁) (.atom z₂) ((Obj.atom u).tensor tT)
  let K₂ := Word.assocInv Z (.atom u) tT
  let I₃ := Word.whiskerR (.braid Z (.atom u)) tT
  let H₂ := Word.assoc (.atom u) Z tT
  let Pw := Word.whiskerL (.atom u) Pt
  let tail : Cell (Word.whiskerL (.atom u) G₂' |>.comp ((Word.whiskerL (.atom u) D₃').comp
      ((Word.whiskerL (.atom u) C₂').comp (Word.whiskerL (.atom u) A₃'))))
      (Pw.comp (Word.whiskerL (.atom u) W_t)) :=
    .trans (.compL _ (.compL _ (.whiskerLComp (.atom u) C₂' A₃')))
      (.trans (.compL _ (.whiskerLComp (.atom u) D₃' (C₂'.comp A₃')))
        (.trans (.whiskerLComp (.atom u) G₂' (D₃'.comp (C₂'.comp A₃')))
          (.trans (.symm (.idComp _))
            (.trans (.compR (.symm (.whiskerLId (.atom u) (Z.tensor tT))) _)
              (.trans (.compR (.whiskerL (.atom u) (.assocUnit (.atom z₁) (.atom z₂) tT)) _)
                (.trans (.compR (.symm (.whiskerLComp (.atom u) Pt Pti)) _)
                  (.trans (.compAssoc _ _ _)
                    (.compL _ (.whiskerLComp (.atom u) Pti X)))))))))
  .trans (.compL Qi (.compL K₂ (.compL I₃ (.compL H₂ tail))))
    (.trans (.compL Qi (.compL K₂ (.compL I₃ (.symm (.compAssoc H₂ Pw (Word.whiskerL (.atom u) W_t))))))
      (.trans (.compL Qi (.compL K₂ (.symm (.compAssoc I₃ (H₂.comp Pw) _))))
        (.trans (.compL Qi (.symm (.compAssoc K₂ (I₃.comp (H₂.comp Pw)) _)))
          (.symm (.compAssoc Qi (K₂.comp (I₃.comp (H₂.comp Pw))) _)))))


/-- The bookkeeping cell `rebr wTailIII wMergeSrc` of `stageIIIMergeTu`, written out (`c6TailCell`, definitionally). -/
theorem c6_rebr_hom (z₁ z₂ u t : B) (Tw : Obj B) :
    (rebr (wTailIII (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw) (wMergeSrc (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw)).hom =
      assocInv z₁ z₂ (u ⊗ (t ⊗ Tw.eval)) ◁ assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval) ◁ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ◁ assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ◁
          ((𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval) ◁ (𝟙 u ⊗ₘ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval)) ◁ (tensorLeftComp u (assoc t (z₁ ⊗ z₂) Tw.eval) (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)).hom ≫
            (𝟙 u ⊗ₘ assocInv (z₁ ⊗ z₂) t Tw.eval) ◁ (tensorLeftComp u (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) (assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
            (tensorLeftComp u (assocInv (z₁ ⊗ z₂) t Tw.eval) ((braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).hom ≫
            (λ_ (𝟙 u ⊗ₘ (assocInv (z₁ ⊗ z₂) t Tw.eval ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))).inv ≫
            ((tensorFun B).mapId (u, (z₁ ⊗ z₂) ⊗ (t ⊗ Tw.eval))).inv ▷ (𝟙 u ⊗ₘ (assocInv (z₁ ⊗ z₂) t Tw.eval ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))) ≫
            (tlIso u (assocUnit z₁ z₂ (t ⊗ Tw.eval))).hom ▷ (𝟙 u ⊗ₘ (assocInv (z₁ ⊗ z₂) t Tw.eval ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))) ≫
            (tensorLeftComp u (assoc z₁ z₂ (t ⊗ Tw.eval)) (assocInv z₁ z₂ (t ⊗ Tw.eval))).inv ▷ (𝟙 u ⊗ₘ (assocInv (z₁ ⊗ z₂) t Tw.eval ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))) ≫
            (α_ (𝟙 u ⊗ₘ assoc z₁ z₂ (t ⊗ Tw.eval)) (𝟙 u ⊗ₘ assocInv z₁ z₂ (t ⊗ Tw.eval)) (𝟙 u ⊗ₘ (assocInv (z₁ ⊗ z₂) t Tw.eval ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))).hom ≫
            (𝟙 u ⊗ₘ assoc z₁ z₂ (t ⊗ Tw.eval)) ◁ (tensorLeftComp u (assocInv z₁ z₂ (t ⊗ Tw.eval)) (assocInv (z₁ ⊗ z₂) t Tw.eval ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval))).hom) ≫
        assocInv z₁ z₂ (u ⊗ (t ⊗ Tw.eval)) ◁ assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval) ◁ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ◁ (α_ (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval)) (𝟙 u ⊗ₘ assoc z₁ z₂ (t ⊗ Tw.eval)) (𝟙 u ⊗ₘ (assocInv z₁ z₂ (t ⊗ Tw.eval) ≫ assocInv (z₁ ⊗ z₂) t Tw.eval ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))).inv ≫
        assocInv z₁ z₂ (u ⊗ (t ⊗ Tw.eval)) ◁ assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval) ◁ (α_ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) (assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assoc z₁ z₂ (t ⊗ Tw.eval))) (𝟙 u ⊗ₘ (assocInv z₁ z₂ (t ⊗ Tw.eval) ≫ assocInv (z₁ ⊗ z₂) t Tw.eval ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))).inv ≫
        assocInv z₁ z₂ (u ⊗ (t ⊗ Tw.eval)) ◁ (α_ (assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval)) ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫ assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assoc z₁ z₂ (t ⊗ Tw.eval))) (𝟙 u ⊗ₘ (assocInv z₁ z₂ (t ⊗ Tw.eval) ≫ assocInv (z₁ ⊗ z₂) t Tw.eval ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))).inv ≫
        (α_ (assocInv z₁ z₂ (u ⊗ (t ⊗ Tw.eval))) (assocInv (z₁ ⊗ z₂) u (t ⊗ Tw.eval) ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 (t ⊗ Tw.eval)) ≫ assoc u (z₁ ⊗ z₂) (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ assoc z₁ z₂ (t ⊗ Tw.eval))) (𝟙 u ⊗ₘ (assocInv z₁ z₂ (t ⊗ Tw.eval) ≫ assocInv (z₁ ⊗ z₂) t Tw.eval ≫ (braid (z₁ ⊗ z₂) t ⊗ₘ 𝟙 Tw.eval) ≫ assoc t (z₁ ⊗ z₂) Tw.eval ≫ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))).inv := by
  erw [rebr_eq_cell (c6TailCell z₁ z₂ u t Tw)]
  rfl

end C6TailCell




section Total

variable (u t : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)


/-- The move below of the whole modification: Stages I, II, III. -/
abbrev totalMoveTu := stageIMoveTu u t Tw.eval S ≫ stageIIMoveTu u t Tw.eval z₁ z₂ S ≫ stageIIIMoveTu u t Tw S

set_option maxHeartbeats 1000000 in
/-- **(C6) The move below is the strand side's chain.** The stages' moves are the moves of
`tlComp₁₂ u (jumpUnderStrand t T S)` and `jumpUnderStrand u (t⊗T) S` in another order: the moves on disjoint letters
are exchanged (`whisker_exchange`), the pair `U_u ⊗ (a_{z₁,z₂,t⊗T} ⊙ a•_{z₁,z₂,t⊗T})` (move 7 of
`jumpUnderStrand t T S` under `u`) is inserted late (`stageIIIMergeTu`) instead of early; the rest is `bicategory`. -/
theorem stageIII_tu_eq :
    totalMoveTu u t Tw S =
      (tlComp₁₂ u (jumpUnderStrand t Tw.eval S) ≪≫
        (whiskerRightIso (jumpUnderStrand u (t ⊗ Tw.eval) S) _ ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso (srcIns (u ⊗ (t ⊗ Tw.eval)) S) (mergeUnder₂ z₁ z₂ u t Tw)).hom := by
  rw [jumpUnderStrand_eq, jumpUnderStrand_eq_jusUTail]
  simp only [totalMoveTu, stageIMoveTu, stageIIMoveTu, stageIIIMoveTu, stageIIIMergeTu,
    tlComp₁₂, tlComp₂₂, tlComp₂₃, tensorLeftComp₃, bicategoricalIsoComp, bicategoricalComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, Iso.trans_assoc, tlWhisk_trans, tlWhisk_symm, tlWhisk_refl, tlWhisk_whiskerLeftIso,
    tlWhisk_whiskerRightIso, tlWhisk_associator, tlWhisk_leftUnitor]
  rw [c6_rebr_hom]
  simp only [tlIso, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Category.assoc, Category.id_comp,
    Category.comp_id, id_whiskerRight, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_whiskerRight_assoc]
  -- (a) the split of `U_u ⊗ (A₂ ⊙ A₃)` before the move on the first letter
  rw [c6_blockA]
  -- (b) the merge of `C₂, A₃` past the `jumpUnderCellR` block
  rw [c6_blockB1]
  -- (c) the merge of `D₂` with the tail passes `lunitInvTensor` and cancels
  rw [c6_blockB2]
  -- (d) the cancelling tensorator pairs of the pair insertion and of the split of `U_u ⊗ srcIns`
  rw [c6_cancel₂, c6_cancel₂, c6_cancel₃]
  -- (e) the tail merges past `lunitInvTensor` and the `assocInvNat` block
  rw [c6_blockB3]
  -- (f) the whole tail bookkeeping past the moves of `u`
  rw [c6_blockB5]
  -- the LHS: the move `MTU_u` after the `assocInvNat` block
  rw [c6_blockB6]
  simp only [jusUTail, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight,
    whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Total

end

end BraidedMonoidalBicategory
end Cattrace
