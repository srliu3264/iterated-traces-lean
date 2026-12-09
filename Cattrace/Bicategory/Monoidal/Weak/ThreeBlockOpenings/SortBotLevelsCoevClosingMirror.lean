import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeelMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPassiveMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvCubesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevClosingUnitMirror
import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevClosing

/-!
# MIRROR — The letter brick B1 of the core identity (G1, step (E)): `pextMirror` at a prefix extended by the `S`-closing word

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of cb's
`SortBotLevelsCoevClosing` (1c5c6a5f), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; (B1) the letter brick of the core identity: `pext` at a prefix extended by the `S`-closing word).
The Lean text is authoritative; the paragraph below is cb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv; statement frozen, proof by G2 hand cb). `pextMirror Φ C`
(`SortBotLevelsCoevPext`) at the prefix `Φ₁ ⊙ (a_{Y,A₁,A₂} ⊗ U_W) ⊙ ((U_Y ⊗ E) ⊗ U_W) ⊙ (R_Y ⊗ U_W)` in terms of the two-factor front
`pextF₂ C Φ₁` (`SortBotLevelsCoevPeel`): on one side the two front pieces `L•_Y ⊗ U_W` and `(C ⊗ U_Y) ⊗ U_W` pass the three letters one at a
time (`k9MirrorGen`, `k10MirrorGen`, `k11MirrorGen`, as `nestedCoevLHSMirror` does), on the other the letters are read in the slot `U_{A⊗A'} ⊗ (−)` at the carried
block (`Conv`'s `slotToCarriedGenMirror⁻¹`) and merged into the prefix (`tensorLeftComp₃`, `tensorLeftComp`). The letter `R_Y` needs the unit loop
(G3's `UnitLoopWeak`: `runitNat_lunitInv_eq_weak`, `leftTwoUnitor_rightTwoUnitor_loop_weak`, …; the proof imports
`Cattrace.Bicategory.Monoidal.Weak.UnitLoopWeak`). TO BE PROVED.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]


variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Bricks

variable {A A' : B} (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `passFront_comp_slot` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The pass through `h ⊙ k` from the pass through `k`** (`passFrontMirror_comp` with `passFrontMirror C k` given as a chain `Ψ`, the front
read at `X ⊗ Q` (`frontMergeMirror`) and a slot cell `ψ` under the carried prefix): `h` passes `Ψ`, the front passes `h` (`passFrontMirror C h`),
`ψ` is read under `U ⊗ h`, and the two slot letters merge (`tensorLeftComp`). -/
theorem passFrontMirror_comp_slot {X₀ X Z Q : B} (h : X₀ ⟶ Q ⊗ X) (k : Q ⊗ X ⟶ Q ⊗ Z) {k' : Q ⊗ (X ⊗ (A' ⊗ A)) ⟶ Q ⊗ (Z ⊗ (A' ⊗ A))} (Ψ : k ≫ (𝟙 Q ⊗ₘ runitInv Z) ≫ (𝟙 Q ⊗ₘ (𝟙 Z ⊗ₘ C)) ⟶ (𝟙 Q ⊗ₘ runitInv X) ≫ (𝟙 Q ⊗ₘ (𝟙 X ⊗ₘ C)) ≫ k') (ψ : assoc Q X (A' ⊗ A) ≫ k' ⟶ (k ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc Q Z (A' ⊗ A)) (hk : (passFrontMirror C k).hom = 𝟙 _ ⊗≫ Ψ ⊗≫ (frontMergeMirror C X Q).hom ▷ k' ⊗≫ runitInv (Q ⊗ X) ◁ ((𝟙 (Q ⊗ X) ⊗ₘ C) ◁ ψ) ⊗≫ 𝟙 _) :
    (passFrontMirror C (h ≫ k)).hom =
      𝟙 _ ⊗≫
      h ◁ Ψ ⊗≫
      (passFrontMirror C h).hom ▷ k' ⊗≫
      runitInv X₀ ◁ ((𝟙 X₀ ⊗ₘ C) ◁ ((h ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ψ)) ⊗≫
      runitInv X₀ ◁ ((𝟙 X₀ ⊗ₘ C) ◁ ((tensorRightComp h k (A' ⊗ A)).hom ▷ assoc Q Z (A' ⊗ A))) ⊗≫
      𝟙 _ := by
  rw [passFrontMirror_comp, hk, passFrontMirror_hom C h]
  calc _ = 𝟙 _ ⊗≫
        h ◁ Ψ ⊗≫
        h ◁ ((frontMergeMirror C X Q).hom ▷ k') ⊗≫
        ((h ≫ runitInv (Q ⊗ X) ≫ (𝟙 (Q ⊗ X) ⊗ₘ C)) ◁ ψ ≫ (passCoreMirror C h).hom ▷ ((k ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc Q Z (A' ⊗ A))) ⊗≫
        runitInv X₀ ◁ ((𝟙 X₀ ⊗ₘ C) ◁ ((tensorRightComp h k (A' ⊗ A)).hom ▷ assoc Q Z (A' ⊗ A))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          h ◁ Ψ ⊗≫
          h ◁ ((frontMergeMirror C X Q).hom ▷ k') ⊗≫
          ((passCoreMirror C h).hom ▷ (assoc Q X (A' ⊗ A) ≫ k') ≫ (runitInv X₀ ≫ (𝟙 X₀ ⊗ₘ C) ≫ (h ⊗ₘ 𝟙 (A' ⊗ A))) ◁ ψ) ⊗≫
          runitInv X₀ ◁ ((𝟙 X₀ ⊗ₘ C) ◁ ((tensorRightComp h k (A' ⊗ A)).hom ▷ assoc Q Z (A' ⊗ A))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end Bricks

section Letters

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A) (E : A₂ ⊗ A₁ ⟶ unitObj B)

set_option maxHeartbeats 1000000 in
/-- Mirror of `passFront_closing_letters` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The front passes the three letters of the `S`-closing word**: `passFrontMirror C (a ⊗ U ⊙ (U ⊗ E) ⊗ U ⊙ R ⊗ U)` letter by letter —
per letter `x ⊗ U_W` the naturality of `L•` at `x` in the slot (`k2MirrorGen W x`) and the interchange of `C` with `x` in the slot (`k3MirrorGen C x W`),
then the front read at the block `(Y ⊗ A₁) ⊗ A₂` (`frontMergeMirror`), `a_{A⊗A',−,W}` past the three slot letters (`k8MirrorGen`) and the slot letters
merged (`tensorLeftComp`). By `passFrontMirror_comp_slot` twice and `passFrontMirror_tensorRight` at each letter. -/
theorem passFrontMirror_closing_letters :
    (passFrontMirror C ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y))).hom =
      𝟙 _ ⊗≫
      (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k2MirrorGen W (lunit Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv (unitObj B ⊗ Y)) ◁ (k3MirrorGen W C (lunit Y)).hom)) ⊗≫
      (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ (((k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 (unitObj B ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ◁ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom) ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
      ((k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom) ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
      (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
      runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ◁ ((k8MirrorGen W (assocInv A₂ A₁ Y) (A' ⊗ A)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ((k8MirrorGen W (E ⊗ₘ 𝟙 Y) (A' ⊗ A)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (k8MirrorGen W (lunit Y) (A' ⊗ A)).hom) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ((tensorRightComp (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A)) ⊗≫ (tensorRightComp (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A))) ⊗≫
      𝟙 _ := by
  -- the letters `R_Y ⊗ U_W` and `(U_Y ⊗ E) ⊗ U_W ⊙ R_Y ⊗ U_W`
  have h23 :=
      passFrontMirror_comp_slot C (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y) (𝟙 _ ⊗≫ (k2MirrorGen W (lunit Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv (unitObj B ⊗ Y)) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ runitInv (unitObj B ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) (k8MirrorGen W (lunit Y) (A' ⊗ A)).hom (by rw [passFrontMirror_tensorRight]; bicategory)
  rw [passFrontMirror_tensorRight] at h23
  -- the third letter `a_{Y,A₁,A₂} ⊗ U_W`
  have h123 :=
      passFrontMirror_comp_slot C (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (𝟙 _ ⊗≫ (k2MirrorGen W (lunit Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv (unitObj B ⊗ Y)) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ runitInv (unitObj B ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (𝟙 _ ⊗≫ (k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 (unitObj B ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ◁ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ runitInv (unitObj B ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B ⊗ Y) ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A)))) ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ≫ (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) (𝟙 _ ⊗≫ (k8MirrorGen W (E ⊗ₘ 𝟙 Y) (A' ⊗ A)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (k8MirrorGen W (lunit Y) (A' ⊗ A)).hom ⊗≫ (tensorRightComp (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A) ⊗≫ 𝟙 _ : assoc W ((A₂ ⊗ A₁) ⊗ Y) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W Y (A' ⊗ A)) (by rw [h23]; bicategory)
  rw [h123, passFrontMirror_tensorRight]
  bicategory

end Letters


section FrontConv

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A)

set_option maxHeartbeats 1000000 in
/-- Mirror of `frontConv₂_hom_split` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`frontConv₂Mirror` split into its `L•`-part and its `C`-part**: the two `runitInvTensor`s (at `(Y, A₁)` under `A₂` and at `(Y ⊗ A₁, A₂)`,
lifted) on the front `L•`, then the two `k16Gen`s (lifted) on the front `C ⊗ U` — the slot `(−) ⊗ U_W` carrying the pasting `frontStepMirror` to the
pasting of the lifts (`tensorRight_map₂_whiskerLeft/Right_weak`, `tensorLeft_map₂_associator`). -/
theorem frontConv₂Mirror_hom_split :
    (frontConv₂Mirror C (Y := Y) (A₁ := A₁) (A₂ := A₂) (W := W)).hom =
      𝟙 _ ⊗≫
      (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
      (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
      𝟙 _ := by
  have hraw : (frontConv₂Mirror C (Y := Y) (A₁ := A₁) (A₂ := A₂) (W := W)).hom = 𝟙 _ ⊗≫ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y))) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫ 𝟙 _ := by
    simp only [frontConv₂Mirror, frontStepMirror, lunitInvTensorLiftMirror, leftStrandLift, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rw [map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_associator, tensorLeft_map₂_whiskerLeft_weak]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  rw [hraw]
  calc _ = 𝟙 _ ⊗≫
        ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
        ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y))) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))))) ⊗≫
        (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          ((lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))))) ≫ ((𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B))) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
          𝟙 _ := by rw [whisker_exchange]
    _ = _ := by bicategory

end FrontConv

section CSide

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A) (E : A₂ ⊗ A₁ ⟶ unitObj B)

set_option maxHeartbeats 2000000 in
/-- Mirror of `closing_slot_identity_C` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(C) The slot conversion `σ` is natural along the block `C`**: `C ⊗ U_Y` passing the three slot letters at `I` (`k3MirrorGen`), then `σ⁻¹` at
`A ⊗ A'`, equals `σ⁻¹` at `I`, `C ⊗ U_Y` passing the three closing letters as boxes (`k9MirrorGen`, `k10MirrorGen`, `k11MirrorGen`) and the passed box read in
`pextMirror`'s form (`k16Gen C Y A₁` under `A₂`, `k16Gen C (Y ⊗ A₁) A₂`, both lifted) — the three cubes `rtuLiftCellMirror_cube`, `k16LiftCellMirror_cube`,
`pentLiftCellMirror_cube` at `u = C`, the intermediate `assocInvNatLast` lifts cancelling. -/
theorem closing_slot_identity_C_mirror :
    (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (slotConvCarriedMirror (A' ⊗ A) E).inv ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) =
      𝟙 _ ⊗≫
      (slotConvCarriedMirror (unitObj B) E).inv ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
      ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫
      ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
      ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
      (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ ((leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
      (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
      𝟙 _ := by
  have e3 : ∀ {X X' : B} (f : X ⟶ X'), leftStrandLift (blockInterchange f C).symm W = k3MirrorGen W C f := fun _ => rfl
  have hR : (𝟙 _ ⊗≫ (rtuLiftCellMirror (unitObj B) Y W).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) = 𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv (unitObj B) Y (unitObj B)) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (leftStrandLift (assocInvNatLast (unitObj B) Y C).symm W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ C))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ⊗≫ 𝟙 _ := by
    have h := rtuLiftCellMirror_cube (u := C) (P := Y) (R' := W)
    rw [e3] at h
    exact h
  have hE : (𝟙 _ ⊗≫ (k16LiftCellMirror (unitObj B) Y E W).hom ▷ (𝟙 W ⊗ₘ (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ◁ (leftStrandLift (assocInvNatLast (unitObj B) Y C).symm W).hom ⊗≫ (k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ assocInv (unitObj B) Y (A' ⊗ A)) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ assocInv (unitObj B) Y (A' ⊗ A))) = 𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (unitObj B)) ◁ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ⊗≫ (leftStrandLift (assocInvNatLast (A₂ ⊗ A₁) Y C).symm W).hom ▷ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ (𝟙 Y ⊗ₘ C))) ◁ (k16LiftCellMirror (A' ⊗ A) Y E W).hom ⊗≫ 𝟙 _ := by
    have h := k16LiftCellMirror_cube (u := C) (P := Y) (S := A₂) (S' := A₁) (R' := W) (eS := E)
    rw [e3, ← k10MirrorGen_eq_lift] at h
    exact h
  have hP : (𝟙 _ ⊗≫ (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ⊗≫ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ (leftStrandLift (assocInvNatLast (A₂ ⊗ A₁) Y C).symm W).hom ⊗≫ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ ((leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)))) ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A))) = 𝟙 _ ⊗≫ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ⊗≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (pentLiftCellMirror (A' ⊗ A) Y A₁ A₂ W).hom ⊗≫ 𝟙 _ := by
    have h := pentLiftCellMirror_cube (u := C) (P := Y) (S := A₂) (S' := A₁) (R' := W)
    rw [e3, ← k11MirrorGen_eq_lift_last] at h
    exact h
  symm
  simp only [slotConvCarriedMirror_inv]
  calc _ = 𝟙 _ ⊗≫
        (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
        ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((k16LiftCellMirror (unitObj B) Y E W).hom ▷ ((𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
        ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (𝟙 _ ⊗≫ (rtuLiftCellMirror (unitObj B) Y W).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
        ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
        ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
        (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ ((leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
        (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((k16LiftCellMirror (unitObj B) Y E W).hom ▷ ((𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv (unitObj B) Y (unitObj B)) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (leftStrandLift (assocInvNatLast (unitObj B) Y C).symm W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ C))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ ((leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          𝟙 _ := by rw [hR]
    _ = 𝟙 _ ⊗≫
          (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((k16LiftCellMirror (unitObj B) Y E W).hom ▷ ((𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ assocInv (unitObj B) Y (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ ((leftStrandLift (assocInvNatLast (unitObj B) Y C).symm W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ (((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 Y ⊗ₘ C)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ≫ (k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ ((leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ (((𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)))) ◁ (k3MirrorGen W C (lunit Y)).hom ≫ (k16LiftCellMirror (unitObj B) Y E W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ ((leftStrandLift (assocInvNatLast (unitObj B) Y C).symm W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ assocInv (unitObj B) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ≫ ((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A))))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ ((leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange (k16LiftCellMirror (unitObj B) Y E W).hom (k3MirrorGen W C (lunit Y)).hom, whisker_exchange (k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom (rtuLiftCellMirror (A' ⊗ A) Y W).hom]
    _ = 𝟙 _ ⊗≫
          (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ (((𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((𝟙 _ ⊗≫ (k16LiftCellMirror (unitObj B) Y E W).hom ▷ (𝟙 W ⊗ₘ (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ◁ (leftStrandLift (assocInvNatLast (unitObj B) Y C).symm W).hom ⊗≫ (k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ assocInv (unitObj B) Y (A' ⊗ A)) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ assocInv (unitObj B) Y (A' ⊗ A))) ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ (((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A))))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ ((leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ (((𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (unitObj B)) ◁ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ⊗≫ (leftStrandLift (assocInvNatLast (A₂ ⊗ A₁) Y C).symm W).hom ▷ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ (𝟙 Y ⊗ₘ C))) ◁ (k16LiftCellMirror (A' ⊗ A) Y E W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ assocInv (unitObj B) Y (A' ⊗ A))) ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ (((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A))))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ ((leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          𝟙 _ := by rw [hE]
    _ = 𝟙 _ ⊗≫
          ((pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (unitObj B))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((leftStrandLift (assocInvNatLast (A₂ ⊗ A₁) Y C).symm W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ (((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ (𝟙 Y ⊗ₘ C)))) ◁ (𝟙 _ ⊗≫ (k16LiftCellMirror (A' ⊗ A) Y E W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ≫ (k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ≫ (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((leftStrandLift (assocInvNatLast (A₂ ⊗ A₁) Y C).symm W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ≫ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A)))) ◁ (𝟙 _ ⊗≫ (k16LiftCellMirror (A' ⊗ A) Y E W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))), whisker_exchange (k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom (𝟙 _ ⊗≫ (k16LiftCellMirror (A' ⊗ A) Y E W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))]
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((leftStrandLift (assocInvNatLast (A₂ ⊗ A₁) Y C).symm W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          (((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ (𝟙 _ ⊗≫ (k16LiftCellMirror (A' ⊗ A) Y E W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ≫ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((leftStrandLift (assocInvNatLast (A₂ ⊗ A₁) Y C).symm W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          ((𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ≫ ((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ (𝟙 _ ⊗≫ (k16LiftCellMirror (A' ⊗ A) Y E W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))))) ⊗≫
          𝟙 _ := by rw [whisker_exchange (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ (𝟙 _ ⊗≫ (k16LiftCellMirror (A' ⊗ A) Y E W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))))]
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          (𝟙 _ ⊗≫ (pentLiftCellMirror (unitObj B) Y A₁ A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ⊗≫ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ (leftStrandLift (assocInvNatLast (A₂ ⊗ A₁) Y C).symm W).hom ⊗≫ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ ((leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)))) ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A))) ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ (𝟙 _ ⊗≫ (k16LiftCellMirror (A' ⊗ A) Y E W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          (𝟙 _ ⊗≫ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ⊗≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (pentLiftCellMirror (A' ⊗ A) Y A₁ A₂ W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A))) ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ (𝟙 _ ⊗≫ (k16LiftCellMirror (A' ⊗ A) Y E W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv (A₂ ⊗ A₁) Y (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          𝟙 _ := by rw [hP]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- Mirror of `closing_slot_identity_C'` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(C), solved for `σ`**: `σ` at `I`, then `C ⊗ U_Y` passing the slot letters, equals `C ⊗ U_Y` passing the closing letters as boxes, the
passed box read in `pextMirror`'s form, then `σ` at `A ⊗ A'` (`closing_slot_identity_C_mirror` with the two `σ`s moved across). -/
theorem closing_slot_identity_C_mirror' :
    (𝟙 _ ⊗≫ (slotConvCarriedMirror (unitObj B) E).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) =
      𝟙 _ ⊗≫
      ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫
      ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
      ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
      (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
      (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (slotConvCarriedMirror (A' ⊗ A) E).hom ⊗≫
      𝟙 _ := by
  have h := closing_slot_identity_C_mirror C E (Y := Y) (W := W)
  calc _ = 𝟙 _ ⊗≫
        (slotConvCarriedMirror (unitObj B) E).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
        (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫
        (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
        (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
        (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ ((slotConvCarriedMirror (A' ⊗ A) E).inv ≫ (slotConvCarriedMirror (A' ⊗ A) E).hom) ⊗≫
        𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫
          (slotConvCarriedMirror (unitObj B) E).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (slotConvCarriedMirror (A' ⊗ A) E).inv ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (slotConvCarriedMirror (A' ⊗ A) E).hom ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((slotConvCarriedMirror (unitObj B) E).hom ≫ (slotConvCarriedMirror (unitObj B) E).inv) ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (slotConvCarriedMirror (A' ⊗ A) E).hom ⊗≫
          𝟙 _ := by
        rw [h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end CSide

section LSide

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A) (E : A₂ ⊗ A₁ ⟶ unitObj B)



/-- Mirror of `pext_closing_letter_E` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The letter `U_Y ⊗ E` on the `L•` side** ((W1) `runitInvTensorMirror_natural_right`, lifted): `runitInvTensor Y I` then `k2MirrorGen W (U_Y ⊗ E)` is
`k10MirrorGen E L•_Y W`, `runitInvTensor Y (A₁ ⊗ A₂)` lifted, and `E` carried through `a_{I,Y,−}` (lifted). -/
theorem pext_closing_letter_E_mirror :
    (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (lunitInvTensorLiftMirror Y (unitObj B) W).hom ⊗≫ (k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ runitInv Y)) ⟶ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) =
      𝟙 _ ⊗≫
      (k10MirrorGen W E (runitInv Y)).hom ⊗≫
      (lunitInvTensorLiftMirror Y (A₂ ⊗ A₁) W).hom ▷ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⊗≫
      (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ◁ (((tensorLeftComp W (assoc (A₂ ⊗ A₁) Y (unitObj B)) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)) ≫ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ⊗≫
      𝟙 _ := by
  have hW :=
      congrArg (fun θ => (tensorLeftComp W (E ⊗ₘ 𝟙 Y) (𝟙 (unitObj B) ⊗ₘ runitInv Y)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (tensorLeftComp W (runitInv ((A₂ ⊗ A₁) ⊗ Y)) (((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Y (unitObj B))).inv ≫ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ◁ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv) (lunitInvTensorMirror_natural_right Y E)
  repeat rw [map₂_prod_id_comp_mirror] at hW
  repeat rw [tensorLeft_map₂_whiskerLeft_weak] at hW
  repeat rw [tensorLeft_map₂_whiskerRight_weak] at hW
  repeat rw [tensorLeft_map₂_associator] at hW
  repeat rw [tensorLeft_map₂_associator_inv] at hW
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id, whiskerLeft_hom_inv] at hW
  -- the cells in clean letters (`rfl`), so that the normalizer reads them
  have hk2 : (k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom = (tensorLeftComp W (E ⊗ₘ 𝟙 Y) (runitInv ((unitObj B) ⊗ Y))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvNaturalityWeak (E ⊗ₘ 𝟙 Y)).hom) ≫ (tensorLeftComp W (runitInv ((A₂ ⊗ A₁) ⊗ Y)) ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))).inv := by
    simp only [k2MirrorGen, Pseudofunctor.StrongTrans.postcompNaturality, tensorLeft_mapComp_eq]
    rfl
  have hk10 : (k10MirrorGen W E (runitInv Y)).hom = (tensorLeftComp W (E ⊗ₘ 𝟙 Y) (𝟙 (unitObj B) ⊗ₘ runitInv Y)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (blockInterchange E (runitInv Y)).inv) ≫ (tensorLeftComp W (𝟙 (A₂ ⊗ A₁) ⊗ₘ runitInv Y) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).inv := by
    simp only [k10MirrorGen_eq_lift]
    rfl
  have hl1 : (lunitInvTensorLiftMirror Y (unitObj B) W).hom = (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor (unitObj B) Y).hom) ≫ (tensorLeftComp W (runitInv ((unitObj B) ⊗ Y)) (assoc (unitObj B) Y (unitObj B))).inv := rfl
  have hl2 : (lunitInvTensorLiftMirror Y (A₂ ⊗ A₁) W).hom = (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor (A₂ ⊗ A₁) Y).hom) ≫ (tensorLeftComp W (runitInv ((A₂ ⊗ A₁) ⊗ Y)) (assoc (A₂ ⊗ A₁) Y (unitObj B))).inv := rfl
  rw [hk2, hk10, hl1, hl2]
  refine Eq.trans ?_ (Eq.trans hW ?_) <;> bicategory

/-- Mirror of `pext_closing_letter_assoc_core` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The letter `a_{Y,A₁,A₂}` on the `L•` side, at the block (no strand)**: the naturality of `L•` at `a` after `runitInvTensor Y (A₁ ⊗ A₂)`
equals the `a`-box move of `L•_Y` through `a` (`k11MirrorGen`'s inner cell), the double conversion of (W2)'s left side, and the `a`-pentagon
`lunitPentCellMirror` with the counit of `a_{I⊗Y,A₁,A₂}`. From (W2) `runitInvTensorMirror_tensor_weak` solved for `L•`-nat: its `assocCounit`/`assocNat` box
move is the `a`-mate of `k11MirrorGen`'s (`assocCounit_isModif (runitInv Y) (𝟙 A₁) (𝟙 A₂)`), the unit and counit of `a_{I⊗Y,A₁,A₂}` cancel by its left
triangle, after whiskering by `a_{I⊗Y,A₁,A₂}` (`whiskerRight_injective_of_counit`). -/
theorem pext_closing_letter_assoc_core_mirror :
    assocInv A₂ A₁ Y ◁ (runitInvTensor (A₂ ⊗ A₁) Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (assocInv A₂ A₁ Y)).hom ▷ assoc (A₂ ⊗ A₁) Y (unitObj B) ≫ (α_ _ _ _).hom =
      𝟙 _ ⊗≫
      (assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv) ⊗≫
      (𝟙 _ ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 A₂) ×ₘ (runitInvTensor A₁ Y).hom) ⊗≫ (tensorLeftComp A₂ (runitInv (A₁ ⊗ Y)) (assoc A₁ Y (unitObj B))).inv ⊗≫ (runitInvTensor A₂ (A₁ ⊗ Y)).hom ▷ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) ⊗≫ 𝟙 _ : 𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y) ⟶ runitInv (A₂ ⊗ (A₁ ⊗ Y)) ≫ assoc A₂ (A₁ ⊗ Y) (unitObj B) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
      runitInv (A₂ ⊗ (A₁ ⊗ Y)) ◁ (𝟙 _ ⊗≫ (lunitPentCellMirror Y A₁ A₂).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫ ((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv ⊗≫ 𝟙 _ : assoc A₂ (A₁ ⊗ Y) (unitObj B) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ⊗≫
      𝟙 _ := by
  have h2 := lunitInvTensorMirror_tensor_weak Y A₁ A₂
  have hU := (assocCounit_isModif (𝟙 A₂) (𝟙 A₁) (runitInv Y)).symm.eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at hU
  have hU' : (assocCounit A₂ A₁ Y).inv ▷ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) = (λ_ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))).hom ≫ (ρ_ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))).inv ≫ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (assocCounit A₂ A₁ (Y ⊗ (unitObj B))).inv ≫ (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).hom ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ≫ (α_ _ _ _).hom ≫ assocInv A₂ A₁ Y ◁ (assocNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).hom ≫ (α_ _ _ _).inv := by
    rw [hU]; simp
  -- (K-a-box): the `a•`-box move of `L•_Y` through `a` with the unit of `a_{Y,A₁,A₂}` is the inverse `a`-box move with the unit of `a_{I⊗Y,A₁,A₂}`
  have hKAB : (assocCounit A₂ A₁ Y).inv ▷ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ≫ (α_ _ _ _).hom ≫ assocInv A₂ A₁ Y ◁ (assocNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv ≫ assocInv A₂ A₁ Y ◁ ((tensorIdLeft A₂ A₁ (runitInv Y)).hom ▷ assoc A₂ A₁ (Y ⊗ (unitObj B))) = (λ_ _).hom ≫ (ρ_ _).inv ≫ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (assocCounit A₂ A₁ (Y ⊗ (unitObj B))).inv ≫ (α_ _ _ _).inv ≫ ((assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).hom ≫ assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).hom) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ≫ (α_ _ _ _).hom := by
    rw [hU']
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, comp_whiskerRight]
    bicategory
  have hT : (assocCounit A₂ A₁ (Y ⊗ (unitObj B))).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv = (λ_ (assocInv A₂ A₁ (Y ⊗ (unitObj B)))).hom ≫ (ρ_ (assocInv A₂ A₁ (Y ⊗ (unitObj B)))).inv :=
      assoc_left_triangle_mirror_bc _ _ _
  apply whiskerRight_injective_of_counit (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).symm
  symm
  rw [h2]
  calc _ = 𝟙 _ ⊗≫
        (assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
        (((assocCounit A₂ A₁ Y).inv ▷ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ≫ (α_ _ _ _).hom ≫ assocInv A₂ A₁ Y ◁ (assocNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv ≫ assocInv A₂ A₁ Y ◁ ((tensorIdLeft A₂ A₁ (runitInv Y)).hom ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)))) ▷ (assocInv A₂ A₁ (Y ⊗ (unitObj B)) ≫ assoc A₂ A₁ (Y ⊗ (unitObj B)))) ⊗≫
        (assocInv A₂ A₁ Y ◁ ((runitInvTensor (A₂ ⊗ A₁) Y).hom ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)))) ▷ (assocInv A₂ A₁ (Y ⊗ (unitObj B)) ≫ assoc A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
        ((runitInvNaturalityWeak (assocInv A₂ A₁ Y)).hom ▷ (assoc (A₂ ⊗ A₁) Y (unitObj B) ≫ assoc A₂ A₁ (Y ⊗ (unitObj B)))) ▷ (assocInv A₂ A₁ (Y ⊗ (unitObj B)) ≫ assoc A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
        runitInv (A₂ ⊗ (A₁ ⊗ Y)) ◁ ((((lunitPentCellMirror Y A₁ A₂).hom ≫ (lunitPentCellMirror Y A₁ A₂).inv) ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
        runitInv (A₂ ⊗ (A₁ ⊗ Y)) ◁ ((((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          (((λ_ _).hom ≫ (ρ_ _).inv ≫ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (assocCounit A₂ A₁ (Y ⊗ (unitObj B))).inv ≫ (α_ _ _ _).inv ≫ ((assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).hom ≫ assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).hom) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ≫ (α_ _ _ _).hom) ▷ (assocInv A₂ A₁ (Y ⊗ (unitObj B)) ≫ assoc A₂ A₁ (Y ⊗ (unitObj B)))) ⊗≫
          (assocInv A₂ A₁ Y ◁ ((runitInvTensor (A₂ ⊗ A₁) Y).hom ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)))) ▷ (assocInv A₂ A₁ (Y ⊗ (unitObj B)) ≫ assoc A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
          ((runitInvNaturalityWeak (assocInv A₂ A₁ Y)).hom ▷ (assoc (A₂ ⊗ A₁) Y (unitObj B) ≫ assoc A₂ A₁ (Y ⊗ (unitObj B)))) ▷ (assocInv A₂ A₁ (Y ⊗ (unitObj B)) ≫ assoc A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
          runitInv (A₂ ⊗ (A₁ ⊗ Y)) ◁ (((𝟙 _) ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
          runitInv (A₂ ⊗ (A₁ ⊗ Y)) ◁ ((((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [hKAB]; rw [Iso.hom_inv_id]
    _ = 𝟙 _ ⊗≫
          (assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          ((𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ ((assocCounit A₂ A₁ (Y ⊗ (unitObj B))).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          (((((assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).hom ≫ assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).hom) ≫ assocInv A₂ A₁ Y ◁ (runitInvTensor (A₂ ⊗ A₁) Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (assocInv A₂ A₁ Y)).hom ▷ assoc (A₂ ⊗ A₁) Y (unitObj B) ≫ (α_ _ _ _).hom : (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ runitInv (A₂ ⊗ (A₁ ⊗ Y)) ≫ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ▷ (assoc A₂ A₁ (Y ⊗ (unitObj B)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (runitInv (A₂ ⊗ (A₁ ⊗ Y)) ≫ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          ((𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ ((assocCounit A₂ A₁ (Y ⊗ (unitObj B))).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          ((((𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv ≫ (((assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).hom ≫ assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).hom) ≫ assocInv A₂ A₁ Y ◁ (runitInvTensor (A₂ ⊗ A₁) Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (assocInv A₂ A₁ Y)).hom ▷ assoc (A₂ ⊗ A₁) Y (unitObj B) ≫ (α_ _ _ _).hom : (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ runitInv (A₂ ⊗ (A₁ ⊗ Y)) ≫ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ▷ 𝟙 _) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange (((assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).hom ≫ assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).hom) ≫ assocInv A₂ A₁ Y ◁ (runitInvTensor (A₂ ⊗ A₁) Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (assocInv A₂ A₁ Y)).hom ▷ assoc (A₂ ⊗ A₁) Y (unitObj B) ≫ (α_ _ _ _).hom : (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ runitInv (A₂ ⊗ (A₁ ⊗ Y)) ≫ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv]
    _ = 𝟙 _ ⊗≫
          (assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          ((𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ ((assocCounit A₂ A₁ (Y ⊗ (unitObj B))).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv)) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          ((((assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).hom ≫ assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).hom) ≫ assocInv A₂ A₁ Y ◁ (runitInvTensor (A₂ ⊗ A₁) Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (assocInv A₂ A₁ Y)).hom ▷ assoc (A₂ ⊗ A₁) Y (unitObj B) ≫ (α_ _ _ _).hom : (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ runitInv (A₂ ⊗ (A₁ ⊗ Y)) ≫ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ▷ 𝟙 _) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          ((𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ ((λ_ (assocInv A₂ A₁ (Y ⊗ (unitObj B)))).hom ≫ (ρ_ (assocInv A₂ A₁ (Y ⊗ (unitObj B)))).inv)) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          ((((assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).hom ≫ assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).hom) ≫ assocInv A₂ A₁ Y ◁ (runitInvTensor (A₂ ⊗ A₁) Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (assocInv A₂ A₁ Y)).hom ▷ assoc (A₂ ⊗ A₁) Y (unitObj B) ≫ (α_ _ _ _).hom : (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ runitInv (A₂ ⊗ (A₁ ⊗ Y)) ≫ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ▷ 𝟙 _) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          𝟙 _ := by
        rw [hT]
    _ = 𝟙 _ ⊗≫
          (((assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv) ≫ ((assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).hom ≫ assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).hom)) ≫ assocInv A₂ A₁ Y ◁ (runitInvTensor (A₂ ⊗ A₁) Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (assocInv A₂ A₁ Y)).hom ▷ assoc (A₂ ⊗ A₁) Y (unitObj B) ≫ (α_ _ _ _).hom) ▷ assoc A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = _ := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
        bicategory

/-- Mirror of `pext_closing_letter_assoc` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The letter `a_{Y,A₁,A₂}` on the `L•` side** ((W2) `runitInvTensorMirror_tensor_weak`, lifted): `runitInvTensor Y (A₁ ⊗ A₂)` then
`k2MirrorGen W a` is `k11MirrorGen A₁ A₂ L•_Y W`, the two `runitInvTensor`s of `frontConv₂Mirror` (lifted) and the `a`-pentagon `lunitPentCellMirror` (lifted). -/
theorem pext_closing_letter_assoc_mirror :
    (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ (lunitInvTensorLiftMirror Y (A₂ ⊗ A₁) W).hom ⊗≫ (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ runitInv Y)) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B))) =
      𝟙 _ ⊗≫
      (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ⊗≫
      (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫
      (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (((tensorLeftComp₃ W (assoc A₂ (A₁ ⊗ Y) (unitObj B)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) (assocInv A₂ A₁ (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (𝟙 _ ⊗≫ (lunitPentCellMirror Y A₁ A₂).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫ ((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv ⊗≫ 𝟙 _ : assoc A₂ (A₁ ⊗ Y) (unitObj B) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B))) ≫ (tensorLeftComp W (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) (assoc (A₂ ⊗ A₁) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B))) ⊗≫
      𝟙 _ := by
  have h0 := pext_closing_letter_assoc_core_mirror (Y := Y) (A₁ := A₁) (A₂ := A₂)
  have hW :=
      congrArg (fun θ => (tensorLeftComp W (assocInv A₂ A₁ Y) (𝟙 (A₂ ⊗ A₁) ⊗ₘ runitInv Y)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) ≫ (tensorLeftComp W (runitInv (A₂ ⊗ (A₁ ⊗ Y))) ((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B))).inv ≫ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (tensorLeftComp W (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) (assoc (A₂ ⊗ A₁) Y (unitObj B))).inv) h0
  have hk11 : (k11MirrorGen W A₂ A₁ (runitInv Y)).hom = (tensorLeftComp W (assocInv A₂ A₁ Y) (𝟙 (A₂ ⊗ A₁) ⊗ₘ runitInv Y)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv)) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (assocInv A₂ A₁ (Y ⊗ (unitObj B)))).inv := rfl
  have hk2 : (k2MirrorGen W (assocInv A₂ A₁ Y)).hom = (tensorLeftComp W (assocInv A₂ A₁ Y) (runitInv ((A₂ ⊗ A₁) ⊗ Y))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvNaturalityWeak (assocInv A₂ A₁ Y)).hom) ≫ (tensorLeftComp W (runitInv (A₂ ⊗ (A₁ ⊗ Y))) (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))).inv := by
    simp only [k2MirrorGen, Pseudofunctor.StrongTrans.postcompNaturality, tensorLeft_mapComp_eq]
    rfl
  have hl1 : (lunitInvTensorLiftMirror Y (A₂ ⊗ A₁) W).hom = (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor (A₂ ⊗ A₁) Y).hom) ≫ (tensorLeftComp W (runitInv ((A₂ ⊗ A₁) ⊗ Y)) (assoc (A₂ ⊗ A₁) Y (unitObj B))).inv := rfl
  have hl2 : (lunitInvTensorLiftMirror Y A₁ A₂).hom = (tensorFun B).map₂ (𝟙 (𝟙 A₂) ×ₘ (runitInvTensor A₁ Y).hom) ≫ (tensorLeftComp A₂ (runitInv (A₁ ⊗ Y)) (assoc A₁ Y (unitObj B))).inv := rfl
  have hl3 : (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom = (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor A₂ (A₁ ⊗ Y)).hom) ≫ (tensorLeftComp W (runitInv (A₂ ⊗ (A₁ ⊗ Y))) (assoc A₂ (A₁ ⊗ Y) (unitObj B))).inv := rfl
  rw [hk11, hk2, hl1, hl2, hl3]
  generalize hπ : (𝟙 _ ⊗≫ (lunitPentCellMirror Y A₁ A₂).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫ ((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv ⊗≫ 𝟙 _ : assoc A₂ (A₁ ⊗ Y) (unitObj B) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) = π at hW ⊢
  generalize hk : (assocInv A₂ A₁ Y ◁ (tensorIdLeft A₂ A₁ (runitInv Y)).inv ≫ (assocInvNat (𝟙 A₂) (𝟙 A₁) (runitInv Y)).inv) = κ at hW ⊢
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc] at hW
  repeat rw [map₂_prod_id_comp_mirror] at hW
  repeat rw [tensorLeft_map₂_whiskerLeft_weak] at hW
  repeat rw [tensorLeft_map₂_whiskerRight_weak] at hW
  repeat rw [tensorLeft_map₂_associator] at hW
  repeat rw [tensorLeft_map₂_associator_inv] at hW
  repeat rw [map₂_prod_id_comp_mirror] at hW
  repeat rw [tensorLeft_map₂_whiskerRight_weak] at hW
  repeat rw [tensorLeft_map₂_associator] at hW
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id, whiskerLeft_hom_inv_assoc, whiskerLeft_hom_inv, hom_inv_whiskerRight_assoc, whiskerLeft_comp, comp_whiskerRight] at hW
  simp only [whisker_assoc, Category.assoc] at hW
  simp only [Iso.inv_hom_id_assoc] at hW
  simp only [← whiskerLeft_comp, hom_inv_whiskerRight_assoc] at hW
  rw [map₂_prod_id_comp_mirror]
  simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  refine Eq.trans ?_ (Eq.trans hW ?_) <;> bicategory


/-- Mirror of `closing_slot_identity_L` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(L) The front `L•_Y ⊗ U_W` passing the three letters**: in the slot (`k2MirrorGen`, the naturality of `L•` at each letter) equals as a box
(`k9MirrorGen`, `k10MirrorGen`, `k11MirrorGen` at `L•_Y`), the passed box read in `pextMirror`'s form (the two `runitInvTensor`s, lifted) and the letters converted at
the carried block `I ⊗ Y` (`σ` at `I`): the unit loop for `R_Y` (G3's `UnitLoopWeak`), (W1) `runitInvTensorMirror_natural_right` for `U_Y ⊗ E`, (W2) for
`a_{Y,A₁,A₂}`, each lifted into `(−) ⊗ U_W`, and the `a`-forms of the slot cells converted to `σ`'s. -/
theorem closing_slot_identity_L_mirror :
    (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k2MirrorGen W (lunit Y)).hom) ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ runitInv Y) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) =
      𝟙 _ ⊗≫
      (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫
      (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
      (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
      (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
      (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (slotConvCarriedMirror (unitObj B) E).hom ⊗≫
      𝟙 _ := by
  rw [pext_closing_letter_R_mirror]
  calc _ = 𝟙 _ ⊗≫
        (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫
        (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((lunitInvTensorLiftMirror Y (unitObj B) W).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))))) ⊗≫
        (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ (((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ runitInv ((unitObj B) ⊗ Y))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ≫ (k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫
        (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((lunitInvTensorLiftMirror Y (unitObj B) W).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ ((𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ≫ ((𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))))) ⊗≫
          (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange (k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))))]
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 _ ⊗≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (lunitInvTensorLiftMirror Y (unitObj B) W).hom ⊗≫ (k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ runitInv Y)) ⟶ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ (((𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))))) ⊗≫
          (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 _ ⊗≫ (k10MirrorGen W E (runitInv Y)).hom ⊗≫ (lunitInvTensorLiftMirror Y (A₂ ⊗ A₁) W).hom ▷ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⊗≫ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ◁ (((tensorLeftComp W (assoc (A₂ ⊗ A₁) Y (unitObj B)) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)) ≫ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ runitInv Y)) ⟶ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ (((𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))))) ⊗≫
          (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫
          𝟙 _ := by
        rw [pext_closing_letter_E_mirror]
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((lunitInvTensorLiftMirror Y (A₂ ⊗ A₁) W).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))))) ⊗≫
          (((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y))) ◁ (𝟙 _ ⊗≫ (((tensorLeftComp W (assoc (A₂ ⊗ A₁) Y (unitObj B)) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)) ≫ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ≫ (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((lunitInvTensorLiftMirror Y (A₂ ⊗ A₁) W).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))))) ⊗≫
          ((k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ≫ ((𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)))) ◁ (𝟙 _ ⊗≫ (((tensorLeftComp W (assoc (A₂ ⊗ A₁) Y (unitObj B)) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)) ≫ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange (k2MirrorGen W (assocInv A₂ A₁ Y)).hom (𝟙 _ ⊗≫ (((tensorLeftComp W (assoc (A₂ ⊗ A₁) Y (unitObj B)) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)) ≫ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))))]
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ (lunitInvTensorLiftMirror Y (A₂ ⊗ A₁) W).hom ⊗≫ (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ runitInv Y)) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B))) ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          ((𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)))) ◁ (𝟙 _ ⊗≫ (((tensorLeftComp W (assoc (A₂ ⊗ A₁) Y (unitObj B)) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)) ≫ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          (𝟙 _ ⊗≫ (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ⊗≫ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ⊗≫ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (((tensorLeftComp₃ W (assoc A₂ (A₁ ⊗ Y) (unitObj B)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) (assocInv A₂ A₁ (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (𝟙 _ ⊗≫ (lunitPentCellMirror Y A₁ A₂).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫ ((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv ⊗≫ 𝟙 _ : assoc A₂ (A₁ ⊗ Y) (unitObj B) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B))) ≫ (tensorLeftComp W (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) (assoc (A₂ ⊗ A₁) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ A₁) ⊗ₘ runitInv Y)) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B))) ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          ((𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)))) ◁ (𝟙 _ ⊗≫ (((tensorLeftComp W (assoc (A₂ ⊗ A₁) Y (unitObj B)) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)) ≫ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫
          𝟙 _ := by
        rw [pext_closing_letter_assoc_mirror]
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (𝟙 _ ⊗≫ (((tensorLeftComp₃ W (assoc A₂ (A₁ ⊗ Y) (unitObj B)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) (assocInv A₂ A₁ (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (𝟙 _ ⊗≫ (lunitPentCellMirror Y A₁ A₂).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫ ((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv ⊗≫ 𝟙 _ : assoc A₂ (A₁ ⊗ Y) (unitObj B) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B))) ≫ (tensorLeftComp W (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) (assoc (A₂ ⊗ A₁) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B))) ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((((tensorLeftComp W (assoc (A₂ ⊗ A₁) Y (unitObj B)) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)) ≫ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by rw [slotConvCarriedMirror_unit_eq]

end LSide

section Slot

variable {Bx Y A₁ A₂ W : B} (E : A₂ ⊗ A₁ ⟶ unitObj B)

/-- Mirror of `slotToCarriedGen_inv_eq` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `slotToCarriedGenMirror` read backwards, in the cells of `SortBotLevelsBoxesLiftCubes`: the triangle `rtuLiftCellMirror⁻¹`, `k16LiftCellMirror⁻¹` and the
pentRev `pentLiftCellMirror⁻¹` in the slot (the slot conversion `σ` at the carried block), then `a_{Bx,−,W}` past the three slot letters
(`k8MirrorGen`). -/
theorem slotToCarriedGenMirror_inv_eq :
    (slotToCarriedGenMirror (Bx := Bx) (R' := W) E).inv =
      𝟙 _ ⊗≫
      assoc W (A₂ ⊗ (A₁ ⊗ Y)) Bx ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) Bx) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y Bx)) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ Bx)) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ Bx))) ◁ (rtuLiftCellMirror Bx Y W).inv))) ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) Bx) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y Bx)) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ Bx)) ◁ ((k16LiftCellMirror Bx Y E W).inv ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 Bx))))) ⊗≫ (pentLiftCellMirror Bx Y A₁ A₂ W).inv ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 Bx))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) Bx) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y Bx)) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ Bx)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ Bx))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ Bx)) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 Bx)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 Bx))) ⊗≫
      (k8MirrorGen W (assocInv A₂ A₁ Y) Bx).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 Bx))) ⊗≫
      ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 Bx) ◁ ((k8MirrorGen W (E ⊗ₘ 𝟙 Y) Bx).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 Bx))) ⊗≫
      ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 Bx) ◁ (((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 Bx) ◁ (k8MirrorGen W (lunit Y) Bx).hom) ⊗≫
      𝟙 _ := by
  simp only [slotToCarriedGenMirror, rtuLiftCellMirror, k16LiftCellMirror, pentLiftCellMirror, bicategoricalIsoComp, Iso.symm_inv, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end Slot

section SlotIdentity

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A) (E : A₂ ⊗ A₁ ⟶ unitObj B)

/-- Mirror of `closing_slot_identity` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(S) The slot identity**: the two fronts `L•_Y ⊗ U_W`, `(C ⊗ U_Y) ⊗ U_W` passing the three letters in the slot (`k2MirrorGen`, `k3MirrorGen`) and
read at the block `(Y ⊗ A₁) ⊗ A₂` (`frontMergeMirror`) equal the two fronts passing the letters as boxes (`k9MirrorGen`, `k10MirrorGen`, `k11MirrorGen` at `L•_Y`,
then at `C ⊗ U_Y`), the passed front converted (`frontConv₂Mirror`, `frontMergeMirror`), and the letters converted at the carried block in the slot
(`σ`: `rtuLiftCellMirror⁻¹`, `k16LiftCellMirror⁻¹`, `pentLiftCellMirror⁻¹`). -/
theorem closing_slot_identity_mirror :
    (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k2MirrorGen W (lunit Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv (unitObj B ⊗ Y)) ◁ (k3MirrorGen W C (lunit Y)).hom)) ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ (((k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 (unitObj B ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ◁ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom) ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom) ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) =
      𝟙 _ ⊗≫
      (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k9MirrorGen W (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
      (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ lunit (Y ⊗ unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
      (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ unitObj B))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
      (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ unitObj B)) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ unitObj B))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom)) ⊗≫
      (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ unitObj B)) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
      (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
      (frontConv₂Mirror C).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
      (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
      runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ◁ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).inv))) ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ ((k16LiftCellMirror (A' ⊗ A) Y E W).inv ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))))) ⊗≫ (pentLiftCellMirror (A' ⊗ A) Y A₁ A₂ W).inv ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))))) ⊗≫
      𝟙 _ := by
  -- (i) the slot passes of `C ⊗ U_Y` after those of `L•_Y`
  calc _ = 𝟙 _ ⊗≫
        (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k2MirrorGen W (lunit Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
        (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ (((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ runitInv ((unitObj B) ⊗ Y))) ◁ (k3MirrorGen W C (lunit Y)).hom ≫ (k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ ((𝟙 W ⊗ₘ (𝟙 ((unitObj B) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
        (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ◁ ((k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
        (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
        (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
        (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k2MirrorGen W (lunit Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ ((𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ ((𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ◁ ((k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange (k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom (k3MirrorGen W C (lunit Y)).hom]
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k2MirrorGen W (lunit Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ ((𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ≫ (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k2MirrorGen W (lunit Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ ((𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          ((k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ ((𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange (k2MirrorGen W (assocInv A₂ A₁ Y)).hom (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom ⊗≫ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))]
  -- (ii) the `L•` side (L) and the `C` side (C')
    _ = 𝟙 _ ⊗≫
          (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k2MirrorGen W (lunit Y)).hom) ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ (k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ runitInv Y) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ (k9MirrorGen W (runitInv Y)).hom) ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫ (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (slotConvCarriedMirror (unitObj B) E).hom ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ runitInv Y) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [closing_slot_identity_L_mirror]
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k9MirrorGen W (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (𝟙 _ ⊗≫ (slotConvCarriedMirror (unitObj B) E).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k3MirrorGen W C (lunit Y)).hom) ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k9MirrorGen W (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B)))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (slotConvCarriedMirror (A' ⊗ A) E).hom ⊗≫ 𝟙 _ : ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [closing_slot_identity_C_mirror']
  -- (iii) the front conversion past the `C` passes, `frontConv₂Mirror` reassembled, `σ` past `frontMergeMirror`
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k9MirrorGen W (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          ((((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ ((𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ◁ (𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ (k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (slotConvCarriedMirror (A' ⊗ A) E).hom) ⊗≫
          (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k9MirrorGen W (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ (𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ (k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ≫ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫
          (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (slotConvCarriedMirror (A' ⊗ A) E).hom) ⊗≫
          (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) (𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ (k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))]
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k9MirrorGen W (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ (𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ (k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          (𝟙 _ ⊗≫ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          (((𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C))) ◁ (slotConvCarriedMirror (A' ⊗ A) E).hom ≫ (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))))) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k9MirrorGen W (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ (𝟙 _ ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B))))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ (k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          (𝟙 _ ⊗≫ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitInvTensorLiftMirror Y A₁ A₂).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))).inv ≫ (lunitInvTensorLiftMirror (A₁ ⊗ Y) A₂ W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (α_ _ _ _).hom) : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)))) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ (leftStrandLift (leftStrandLift (k16Gen A₁ Y C) A₂) W).hom ⊗≫ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          ((frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ≫ (runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ◁ (slotConvCarriedMirror (A' ⊗ A) E).hom) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom (slotConvCarriedMirror (A' ⊗ A) E).hom]
    _ = _ := by
        rw [← frontConv₂Mirror_hom_split]
        simp only [slotConvCarriedMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory

end SlotIdentity

section Closing

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A) (E : A₂ ⊗ A₁ ⟶ unitObj B) (Φ₁ : unitObj B ⟶ W ⊗ (A₂ ⊗ (A₁ ⊗ Y)))

/-- Mirror of `pext_closing` (`SortBotLevelsCoevClosing`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(B1) `pextMirror` at a prefix extended by the `S`-closing word.** The two front pieces pass `R_Y`, `U_Y ⊗ E`, `a_Y` one at a time (`k9MirrorGen`,
`k10MirrorGen`, `k11MirrorGen` at `L•_Y`, then at `C ⊗ U_Y`), the passed front is read in `pextMirror`'s form at `(Y ⊗ A₁) ⊗ A₂` (`frontConv₂Mirror`), `pextMirror` at the
shorter prefix, and the closing word is read back in the slot at the carried block (`slotToCarriedGenMirror⁻¹`) and merged into the prefix
(`tensorLeftComp₃`, `tensorLeftComp`). -/
theorem pext_closing_mirror :
    pextMirror (Φ₁ ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) C =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso Φ₁ (whiskerLeftIso (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) (whiskerLeftIso (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) (whiskerRightIso (k9MirrorGen W (runitInv Y)) (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))))) ≪⊗≫
      whiskerLeftIso Φ₁ (whiskerLeftIso (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) (whiskerRightIso (k10MirrorGen W E (runitInv Y)) ((𝟙 W ⊗ₘ lunit (Y ⊗ unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))))) ≪⊗≫
      whiskerLeftIso Φ₁ (whiskerRightIso (k11MirrorGen W A₂ A₁ (runitInv Y)) ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ unitObj B))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≪⊗≫
      whiskerLeftIso Φ₁ (whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) (whiskerLeftIso (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ unitObj B)) (whiskerLeftIso (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ unitObj B))) (k9MirrorGen W (𝟙 Y ⊗ₘ C))))) ≪⊗≫
      whiskerLeftIso Φ₁ (whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) (whiskerLeftIso (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ unitObj B)) (whiskerRightIso (k10MirrorGen W E (𝟙 Y ⊗ₘ C)) (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))))) ≪⊗≫
      whiskerLeftIso Φ₁ (whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) (whiskerRightIso (k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)) ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))))) ≪⊗≫
      whiskerRightIso (pextF₂Mirror C Φ₁) ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ C) (whiskerLeftIso (Φ₁ ⊗ₘ 𝟙 (A' ⊗ A)) (slotToCarriedGenMirror (Bx := A' ⊗ A) (R' := W) E).symm)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ C) (whiskerRightIso (whiskerLeftIso (Φ₁ ⊗ₘ 𝟙 (A' ⊗ A)) (tensorRightComp₃ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y) (A' ⊗ A)) ≪≫ tensorRightComp Φ₁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (A' ⊗ A)) (assoc W Y (A' ⊗ A)))) ≪⊗≫
      Iso.refl _ := by
  apply Iso.ext
  rw [pext_hom_eq_passFront_mirror, passFrontMirror_comp, passFrontMirror_closing_letters]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, pextF₂Mirror, tensorRightComp₃, slotToCarriedGenMirror_inv_eq, Category.id_comp, Category.comp_id]
  rw [pext_hom_eq_passFront_mirror, passFrontMirror_hom]
  calc _ = 𝟙 _ ⊗≫
        Φ₁ ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k2MirrorGen W (lunit Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv (unitObj B ⊗ Y)) ◁ (k3MirrorGen W C (lunit Y)).hom)) ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ (((k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 (unitObj B ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ◁ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom) ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom) ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
        ((Φ₁ ≫ runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C)) ◁ (𝟙 _ ⊗≫ (k8MirrorGen W (assocInv A₂ A₁ Y) (A' ⊗ A)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ((k8MirrorGen W (E ⊗ₘ 𝟙 Y) (A' ⊗ A)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (k8MirrorGen W (lunit Y) (A' ⊗ A)).hom) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ((tensorRightComp (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A)) ⊗≫ (tensorRightComp (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A) ⊗≫ 𝟙 _ : assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W Y (A' ⊗ A)) ≫ (passCoreMirror C Φ₁).hom ▷ ((((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W Y (A' ⊗ A))) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorRightComp Φ₁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          Φ₁ ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k2MirrorGen W (lunit Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv (unitObj B ⊗ Y)) ◁ (k3MirrorGen W C (lunit Y)).hom)) ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ (((k2MirrorGen W (E ⊗ₘ 𝟙 Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 (unitObj B ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv ((A₂ ⊗ A₁) ⊗ Y)) ◁ (k3MirrorGen W C (E ⊗ₘ 𝟙 Y)).hom) ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((k2MirrorGen W (assocInv A₂ A₁ Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 ((A₂ ⊗ A₁) ⊗ Y) ⊗ₘ C)) ⊗≫ (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ◁ (k3MirrorGen W C (assocInv A₂ A₁ Y)).hom) ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫
          ((passCoreMirror C Φ₁).hom ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ≫ (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ C) ≫ (Φ₁ ⊗ₘ 𝟙 (A' ⊗ A))) ◁ (𝟙 _ ⊗≫ (k8MirrorGen W (assocInv A₂ A₁ Y) (A' ⊗ A)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ((k8MirrorGen W (E ⊗ₘ 𝟙 Y) (A' ⊗ A)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (k8MirrorGen W (lunit Y) (A' ⊗ A)).hom) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ((tensorRightComp (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A)) ⊗≫ (tensorRightComp (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A) ⊗≫ 𝟙 _ : assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W Y (A' ⊗ A))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorRightComp Φ₁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          Φ₁ ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k9MirrorGen W (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ lunit (Y ⊗ unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫ (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ unitObj B))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ unitObj B)) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ unitObj B))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom)) ⊗≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ unitObj B)) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫ (frontConv₂Mirror C).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ◁ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).inv))) ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ ((k16LiftCellMirror (A' ⊗ A) Y E W).inv ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))))) ⊗≫ (pentLiftCellMirror (A' ⊗ A) Y A₁ A₂ W).inv ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))))) ⊗≫ 𝟙 _) ⊗≫
          ((passCoreMirror C Φ₁).hom ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ≫ (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ C) ≫ (Φ₁ ⊗ₘ 𝟙 (A' ⊗ A))) ◁ (𝟙 _ ⊗≫ (k8MirrorGen W (assocInv A₂ A₁ Y) (A' ⊗ A)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ((k8MirrorGen W (E ⊗ₘ 𝟙 Y) (A' ⊗ A)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (k8MirrorGen W (lunit Y) (A' ⊗ A)).hom) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ((tensorRightComp (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A)) ⊗≫ (tensorRightComp (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A) ⊗≫ 𝟙 _ : assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W Y (A' ⊗ A))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorRightComp Φ₁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A))) ⊗≫
          𝟙 _ := by
        rw [closing_slot_identity_mirror]
    _ = 𝟙 _ ⊗≫
          Φ₁ ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ◁ ((k9MirrorGen W (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ◁ ((k10MirrorGen W E (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ lunit (Y ⊗ unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫ (k11MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ unitObj B))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ unitObj B)) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ unitObj B))) ◁ (k9MirrorGen W (𝟙 Y ⊗ₘ C)).hom)) ⊗≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ unitObj B)) ◁ ((k10MirrorGen W E (𝟙 Y ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ◁ ((k11MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))))) ⊗≫ (frontConv₂Mirror C).hom ▷ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ (frontMergeMirror C (A₂ ⊗ (A₁ ⊗ Y)) W).hom ▷ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ C)) ⟶ runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ⊗≫
          ((passCoreMirror C Φ₁).hom ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A)))) ≫ (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ C) ≫ (Φ₁ ⊗ₘ 𝟙 (A' ⊗ A))) ◁ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).inv))) ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ ((k16LiftCellMirror (A' ⊗ A) Y E W).inv ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))))) ⊗≫ (pentLiftCellMirror (A' ⊗ A) Y A₁ A₂ W).inv ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))))) ⊗≫
          (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ C) ≫ (Φ₁ ⊗ₘ 𝟙 (A' ⊗ A))) ◁ (𝟙 _ ⊗≫ (k8MirrorGen W (assocInv A₂ A₁ Y) (A' ⊗ A)).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ((k8MirrorGen W (E ⊗ₘ 𝟙 Y) (A' ⊗ A)).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ (k8MirrorGen W (lunit Y) (A' ⊗ A)).hom) ⊗≫ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ◁ ((tensorRightComp (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ lunit Y) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A)) ⊗≫ (tensorRightComp (𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A) ⊗≫ 𝟙 _ : assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A))) ⟶ (((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W Y (A' ⊗ A)) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorRightComp Φ₁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ Y) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ lunit Y)) (A' ⊗ A)).hom ▷ assoc W Y (A' ⊗ A))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange (passCoreMirror C Φ₁).hom (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ◁ (𝟙 _ ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ◁ (rtuLiftCellMirror (A' ⊗ A) Y W).inv))) ⊗≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ◁ ((𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ◁ ((k16LiftCellMirror (A' ⊗ A) Y E W).inv ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))))) ⊗≫ (pentLiftCellMirror (A' ⊗ A) Y A₁ A₂ W).inv ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (A' ⊗ A))) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (A' ⊗ A)))))]
        bicategory
    _ = _ := by bicategory

end Closing

end Cattrace.MonoidalBicategory
