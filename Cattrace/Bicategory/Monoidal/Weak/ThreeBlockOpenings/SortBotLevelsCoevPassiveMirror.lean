import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPassMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPastingThdMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevUnitTensorNaturalMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPassive

/-!
# MIRROR — The pass through a passive letter `U_Y ⊗ m` (G1, step (E), the pass calculus)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevPassive` (1bfd77ce), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the passive letters).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The front `(L•_Y ⊗ U_K) ⊙ ((C ⊗ U_Y) ⊗ U_K)` acts on the factor `Y`;
a letter `U_Y ⊗ m` acting on the other factor passes it by two interchanges (`blockInterchange (L•_Y) m`, `blockInterchange (C ⊗ U_Y) m`),
after which the front is read at the block `Y ⊗ K` (`frontMerge C Y K`) and `m` is carried through `a` into the slot (`assocNat`,
`tensorIdRight`). `passFront_tensorLeft` says this equals `passFront C (U_Y ⊗ m)`: the naturality of `L•` at `U_Y ⊗ m` against the interchange
with `L•_Y` is the modification law of Stay's `λ` in its second variable (`runitInvTensor_natural_right`, the weak twin of
`SlotUnitForms/Modif.lean`'s `runitInvTensor_isModif`, stated with its sorry in `SortBotLevelsCoevUnitTensorNatural`), and the interchange of `C` with `U_Y ⊗ m` against the one of
`C ⊗ U_Y` with `m` is the pasting law of `a`'s naturality at `(C, U_Y, U_K) ⊙ (U, U_Y, m) = (U, U_Y, m) ⊙ (C, U_Y, U_{K'})`
(`k16Gen_pass_tensorLeft`: both sides are `a` at `(C, U_Y, m)` conjugated by the merges, `SortBotLevelsCoevPastingThd`'s
`assocInvNat_pass_thd_fst` and `assocInvNat_pass_fst_thd`, the two merges of `blockInterchange = blockUnitMerge ≪≫ unitBlockMerge⁻¹`
cancelling as in `assocNat_pass_interchange`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Pasting

variable {A A' : B} (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `k6Gen_pass_tensorLeft` (`SortBotLevelsCoevPassive`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The pasting law of `a`'s naturality at the composites `(U_I, U_Y, m) ⊙ (C, U_Y, U_{K'})` and `(C, U_Y, U_K) ⊙ (U_{A⊗A'}, U_Y, m)`**:
`m` carried through `a_{I,Y,−}` (`assocNat (𝟙 I) (𝟙 Y) m`, `tensorIdRight`), then `a` past `C ⊗ U` (`k16Gen C Y K'`), then the interchange of
`C` with `U_Y ⊗ m`, equals the interchange of `C ⊗ U_Y` with `m`, `a` past `C ⊗ U` (`k16Gen C Y K`), then `m` carried through `a_{A⊗A',Y,−}`.
Both are `a`'s cell at `(C, U_Y, m)` conjugated by the merges `blockUnitMerge`/`blockUnitMerge` (`assocInvNatMirror_pass_thd_fst`,
`assocInvNatMirror_pass_fst_thd`), the two merges of `blockInterchange` cancelling. -/
theorem k6GenMirror_pass_tensorLeft (Y : B) {K K' : B} (m : K ⟶ K') :
    (assoc K Y (unitObj B) ◁ (tensorIdRight m Y (unitObj B)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (unitObj B))).inv) ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C)) ≫ (α_ _ _ _).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen K' Y C).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange (m ⊗ₘ 𝟙 Y) C).inv ▷ assoc K' Y (A' ⊗ A) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ assoc K Y (unitObj B) ◁ (blockInterchange m (𝟙 Y ⊗ₘ C)).inv ≫ (α_ _ _ _).inv ≫ (k16Gen K Y C).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A))) ≫ (α_ _ _ _).hom ≫ (𝟙 (K ⊗ Y) ⊗ₘ C) ◁ (assoc K Y (A' ⊗ A) ◁ (tensorIdRight m Y (A' ⊗ A)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (A' ⊗ A))).inv) := by
  have e1 : (blockUnitMerge (m ⊗ₘ 𝟙 Y) C).inv ≫ (blockInterchange (m ⊗ₘ 𝟙 Y) C).inv = (unitBlockMerge (m ⊗ₘ 𝟙 Y) C).inv := by
    simp only [blockInterchange, Iso.inv_hom_id_assoc, Iso.trans_inv, Iso.symm_inv]
  have e2 : (blockInterchange m (𝟙 Y ⊗ₘ C)).inv ≫ (unitBlockMerge m (𝟙 Y ⊗ₘ C)).hom = (blockUnitMerge m (𝟙 Y ⊗ₘ C)).hom := by
    simp only [blockInterchange, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.trans_inv, Iso.symm_inv]
  calc _ = ((assoc K Y (unitObj B) ◁ (tensorIdRight m Y (unitObj B)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (unitObj B))).inv) ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C)) ≫ (α_ _ _ _).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen K' Y C).hom) ≫ (α_ _ _ _).inv ≫ (blockInterchange (m ⊗ₘ 𝟙 Y) C).inv ▷ assoc K' Y (A' ⊗ A) ≫ (α_ _ _ _).hom := by
        simp only [Category.assoc]
    _ = (α_ _ _ _).hom ≫ assoc K Y (unitObj B) ◁ (blockUnitMerge m (𝟙 Y ⊗ₘ C)).hom ≫ (assocNat m (𝟙 Y) C).inv ≫ ((blockUnitMerge (m ⊗ₘ 𝟙 Y) C).inv ≫ (blockInterchange (m ⊗ₘ 𝟙 Y) C).inv) ▷ assoc K' Y (A' ⊗ A) ≫ (α_ _ _ _).hom := by
        rw [assocInvNatMirror_pass_thd_fst C Y m]
        bicategory
    _ = (α_ _ _ _).hom ≫ assoc K Y (unitObj B) ◁ ((blockInterchange m (𝟙 Y ⊗ₘ C)).inv ≫ (unitBlockMerge m (𝟙 Y ⊗ₘ C)).hom) ≫ (assocNat m (𝟙 Y) C).inv ≫ (unitBlockMerge (m ⊗ₘ 𝟙 Y) C).inv ▷ assoc K' Y (A' ⊗ A) ≫ (α_ _ _ _).hom := by
        rw [e1, e2]
    _ = (α_ _ _ _).hom ≫ assoc K Y (unitObj B) ◁ (blockInterchange m (𝟙 Y ⊗ₘ C)).inv ≫ (α_ _ _ _).inv ≫ ((k16Gen K Y C).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A))) ≫ (α_ _ _ _).hom ≫ (𝟙 (K ⊗ Y) ⊗ₘ C) ◁ (assoc K Y (A' ⊗ A) ◁ (tensorIdRight m Y (A' ⊗ A)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (A' ⊗ A))).inv)) := by
        rw [assocInvNatMirror_pass_fst_thd C Y m]
        bicategory
    _ = _ :=
        rfl

end Pasting

section Passive

variable {A A' : B} (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `passFront_tensorLeft` (`SortBotLevelsCoevPassive`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The pass through a passive letter `U_Y ⊗ m`**: `passFrontMirror C (U_Y ⊗ m)` is the interchange of `L•_Y` with `m`, the interchange of
`C ⊗ U_Y` with `m`, the front read at the block `Y ⊗ K` (`frontMergeMirror C Y K`), and `m` carried through `a_{A⊗A',Y,−}` into the slot
(`tensorIdRight`, `assocNat (𝟙) (𝟙) m`) — by `runitInvTensorMirror_natural_right` and `k16GenMirror_pass_tensorLeft`. -/
theorem passFrontMirror_tensorLeft (Y : B) {K K' : B} (m : K ⟶ K') :
    (passFrontMirror C (m ⊗ₘ 𝟙 Y)).hom =
      𝟙 _ ⊗≫
      (blockInterchange m (runitInv Y)).inv ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
      (𝟙 K ⊗ₘ runitInv Y) ◁ (blockInterchange m (𝟙 Y ⊗ₘ C)).inv ⊗≫
      (frontMergeMirror C Y K).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A))) ⊗≫
      runitInv (K ⊗ Y) ◁ ((𝟙 (K ⊗ Y) ⊗ₘ C) ◁ (assoc K Y (A' ⊗ A) ◁ (tensorIdRight m Y (A' ⊗ A)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (A' ⊗ A))).inv)) ⊗≫
      𝟙 _ := by
  have hW := lunitInvTensorMirror_natural_right Y m
  have hK := k6GenMirror_pass_tensorLeft C Y m
  rw [passFrontMirror_hom, frontMergeMirror_hom, frontMergeMirror_hom, passCoreMirror_hom]
  calc _ = 𝟙 _ ⊗≫
        (m ⊗ₘ 𝟙 Y) ◁ ((runitInvTensor K' Y).hom ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
        (((m ⊗ₘ 𝟙 Y) ≫ runitInv (K' ⊗ Y)) ◁ (k16Gen K' Y C).hom ≫ (runitInvNaturalityWeak (m ⊗ₘ 𝟙 Y)).hom ▷ ((𝟙 (K' ⊗ Y) ⊗ₘ C) ≫ assoc K' Y (A' ⊗ A))) ⊗≫
        runitInv (K ⊗ Y) ◁ ((blockInterchange (m ⊗ₘ 𝟙 Y) C).inv ▷ assoc K' Y (A' ⊗ A)) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (m ⊗ₘ 𝟙 Y) ◁ ((runitInvTensor K' Y).hom ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          ((runitInvNaturalityWeak (m ⊗ₘ 𝟙 Y)).hom ▷ (assoc K' Y (unitObj B) ≫ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (runitInv (K ⊗ Y) ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ◁ (k16Gen K' Y C).hom) ⊗≫
          runitInv (K ⊗ Y) ◁ ((blockInterchange (m ⊗ₘ 𝟙 Y) C).inv ▷ assoc K' Y (A' ⊗ A)) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          ((m ⊗ₘ 𝟙 Y) ◁ (runitInvTensor K' Y).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (m ⊗ₘ 𝟙 Y)).hom ▷ assoc K' Y (unitObj B) ≫ (α_ _ _ _).hom) ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          runitInv (K ⊗ Y) ◁ ((α_ _ _ _).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen K' Y C).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange (m ⊗ₘ 𝟙 Y) C).inv ▷ assoc K' Y (A' ⊗ A) ≫ (α_ _ _ _).hom) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((blockInterchange m (runitInv Y)).inv ≫ (runitInvTensor K Y).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ≫ (α_ _ _ _).hom ≫ runitInv (K ⊗ Y) ◁ (assoc K Y (unitObj B) ◁ (tensorIdRight m Y (unitObj B)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (unitObj B))).inv)) ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          runitInv (K ⊗ Y) ◁ ((α_ _ _ _).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen K' Y C).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange (m ⊗ₘ 𝟙 Y) C).inv ▷ assoc K' Y (A' ⊗ A) ≫ (α_ _ _ _).hom) ⊗≫
          𝟙 _ := by
        rw [hW]
    _ = 𝟙 _ ⊗≫
          (blockInterchange m (runitInv Y)).inv ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          (runitInvTensor K Y).hom ▷ ((m ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ≫ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          runitInv (K ⊗ Y) ◁ ((assoc K Y (unitObj B) ◁ (tensorIdRight m Y (unitObj B)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (unitObj B))).inv) ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C)) ≫ (α_ _ _ _).hom ≫ ((m ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen K' Y C).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange (m ⊗ₘ 𝟙 Y) C).inv ▷ assoc K' Y (A' ⊗ A) ≫ (α_ _ _ _).hom) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (blockInterchange m (runitInv Y)).inv ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          (runitInvTensor K Y).hom ▷ ((m ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ≫ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C))) ⊗≫
          runitInv (K ⊗ Y) ◁ ((α_ _ _ _).hom ≫ assoc K Y (unitObj B) ◁ (blockInterchange m (𝟙 Y ⊗ₘ C)).inv ≫ (α_ _ _ _).inv ≫ (k16Gen K Y C).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A))) ≫ (α_ _ _ _).hom ≫ (𝟙 (K ⊗ Y) ⊗ₘ C) ◁ (assoc K Y (A' ⊗ A) ◁ (tensorIdRight m Y (A' ⊗ A)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (A' ⊗ A))).inv)) ⊗≫
          𝟙 _ := by
        rw [hK]
    _ = 𝟙 _ ⊗≫
          (blockInterchange m (runitInv Y)).inv ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          ((runitInvTensor K Y).hom ▷ ((m ⊗ₘ 𝟙 (Y ⊗ unitObj B)) ≫ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C))) ≫ (runitInv (K ⊗ Y) ≫ assoc K Y (unitObj B)) ◁ (blockInterchange m (𝟙 Y ⊗ₘ C)).inv) ⊗≫
          runitInv (K ⊗ Y) ◁ ((k16Gen K Y C).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ⊗≫
          runitInv (K ⊗ Y) ◁ ((𝟙 (K ⊗ Y) ⊗ₘ C) ◁ (assoc K Y (A' ⊗ A) ◁ (tensorIdRight m Y (A' ⊗ A)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (A' ⊗ A))).inv)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (blockInterchange m (runitInv Y)).inv ▷ (𝟙 K' ⊗ₘ (𝟙 Y ⊗ₘ C)) ⊗≫
          ((𝟙 K ⊗ₘ runitInv Y) ◁ (blockInterchange m (𝟙 Y ⊗ₘ C)).inv ≫ (runitInvTensor K Y).hom ▷ ((𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C)) ≫ (m ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A))))) ⊗≫
          runitInv (K ⊗ Y) ◁ ((k16Gen K Y C).hom ▷ (m ⊗ₘ 𝟙 (Y ⊗ (A' ⊗ A)))) ⊗≫
          runitInv (K ⊗ Y) ◁ ((𝟙 (K ⊗ Y) ⊗ₘ C) ◁ (assoc K Y (A' ⊗ A) ◁ (tensorIdRight m Y (A' ⊗ A)).inv ≫ (assocNat m (𝟙 Y) (𝟙 (A' ⊗ A))).inv)) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

end Passive

end Cattrace.MonoidalBicategory
