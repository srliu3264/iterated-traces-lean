import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SplitBottomMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortTopUpperShapes
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsHead

/-!
# Sorting the bottom opening, upper side, part 1° (head): `splitBottomMirror⁻¹ ≪≫ kappaBotMirror` in groups

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4,
md5 aab8048c, §5), of bc's `SortBotLevelsHead` (eba10401), generated token for token from the landed text by
`lean/.sandbox/G2/sort_upper/gen/gen_parts.py` (statements and Iso bodies by the token mirror, the proofs by the same mirror on their expressions
and the name dictionary on the lemma names). The left side of `kappaBotMirror_omegaBotMirror_eq_levels` begins with `splitBottomMirror⁻¹ ≪≫
kappaBotMirror`; `kappaBotMirror = kappaMirror dR dS M G` at the composite box `G = N ⊙ (T_P ⊙ Q)`, whose chain MF's `kappaMirror_assoc` reads
in groups. The `eqToIso` and the `k1Mirror dR dS M G` of `splitBottomMirror` cancel against those of `kappaBotMirror` (bc's generic
`bicat_symm_cancel`, cited from `SortBotLevelsHead`), so what remains of `splitBottomMirror⁻¹` is the MERGE of the seven `P`-factors back into
`1 ⊗ G` under the seven leading factors of `W1°` (`mergeGUnderMirror⁻¹`), followed by the groups of `kappaBotMirror` after (k1°): `coevSAtMMirror`
((k2°)–(k8°) at `M`), `boxGUnderMirror` ((k9°)–(k12°) at the composite `G`, `qMovesMirror` under three factors), `k13UnderMirror`
(`blockUnitMerge (1 ⊗ M) (1_{S'} ⊗ G)`) and `tailUnderMirror` (`evalTailUpper dR dS` under three factors, `kappaMirrorTail_eq_evalTailUpper`).
Every cell is the landed cell, verbatim; the words are the mirrors of PLAN.md §1a (B1° … B5°).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Mirror of `mergeGUnder` (`SortBotLevelsHead`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The splitting of `1_{R'} ⊗ G` into the seven whiskered factors of the pair `P` (`SplitGenericCells.w1Gen dR.dual dP N Q`) under the seven
leading factors of `W1°` — the third cell of `splitBottomMirror`; its inverse is the merge `W1 ≅ B1` that `splitBottomMirror⁻¹` leaves after the
cancellations. -/
def mergeGUnderMirror :=
  whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ M) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv S) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ lunit S) (whiskerRightIso (w1MirrorGen dR.dual dP N Q) (braid dR.dual R ≫ dR.ev))))))))

/-- Mirror of `coevSAtM` (`SortBotLevelsHead`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (k2°)–(k8°) of `kappaBotMirror = kappaMirror dR dS M G`: the coevaluation of `S` to the front past `M`, the composite box `1 ⊗ G` untouched in the
suffix (`kappaMirror_assoc`'s second group at `N := G`). `B1° ≅ B2°`. -/
def coevSAtMMirror :=
  (whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR M) ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dS M) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R) ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerRightIso (k5Mirror dR) (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (k6Mirror dR dS) ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dS.coev) (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerRightIso (k8Mirror dR dS M) ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ (N ≫ (dP.T ≫ Q))) ≫ braid dR.dual R ≫ dR.ev))))

/-- Mirror of `boxGUnder` (`SortBotLevelsHead`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (k9°)–(k12°) of `kappaBotMirror`: the composite box `G` moved left through the closing word of `S` — su's `qMovesMirror dR dS G` under
`R•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((1 ⊗ M) ⊗ U)` (`qMovesMirror_whisker`). `B2° ≅ B3`. -/
def boxGUnderMirror :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) (qMovesMirror dR dS (N ≫ (dP.T ≫ Q)))))

/-- Mirror of `k13Under` (`SortBotLevelsHead`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (k13°) of `kappaBotMirror`: `unitBlockMerge (G ⊗ 1_S') (1 ⊗ M_R')` under `R•_I ⊙ (C'_S ⊗ C'_R)`. `B3° ≅ B4°`. -/
def k13UnderMirror :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerRightIso (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))

/-- Mirror of `tailUnder` (`SortBotLevelsHead`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (k14°)–(k20°) of `kappaBotMirror`: `evalTailUpper dR dS` under `R•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((1 ⊗ M) ⊗ (1 ⊗ G))` (`kappaMirrorTail_eq_evalTailUpper`).
`B4° ≅ B5° = passengerBotMirror`. -/
def tailUnderMirror :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev) (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ (N ≫ (dP.T ≫ Q)))) (evalTailUpper dR dS)))

/-- Mirror of `splitBottom_symm_kappaBot` (`SortBotLevelsHead`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `splitBottomMirror⁻¹ ≪≫ kappaBotMirror = mergeGUnderMirror⁻¹ ; coevSAtMMirror ; boxGUnderMirror ; k13UnderMirror ; tailUnderMirror` (the named groups). -/
theorem splitBottomMirror_symm_kappaBotMirror :
    (splitBottomMirror dR dS dP M N Q).symm ≪≫ kappaBotMirror dR dS dP M N Q =
      (mergeGUnderMirror dR dS dP M N Q ≪⊗≫ Iso.refl _).symm ≪≫ (Iso.refl _ ≪⊗≫ coevSAtMMirror dR dS dP M N Q ≪⊗≫ boxGUnderMirror dR dS dP M N Q ≪⊗≫ k13UnderMirror dR dS dP M N Q ≪⊗≫ tailUnderMirror dR dS dP M N Q ≪⊗≫ Iso.refl _) :=
by
  rw [show kappaBotMirror dR dS dP M N Q = kappaMirror dR dS M (N ≫ (dP.T ≫ Q)) from rfl, kappaMirror_assoc, qMovesMirror_whisker dR dS M (N ≫ (dP.T ≫ Q)), kappaMirrorTail_eq_evalTailUpper dR dS M (N ≫ (dP.T ≫ Q))]
  unfold splitBottomMirror mergeGUnderMirror
  rw [bicat_symm_cancel, Iso.symm_self_id_assoc, bicat_symm_cancel]
  congr 1
  ext
  simp only [coevSAtMMirror, boxGUnderMirror, k13UnderMirror, tailUnderMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Cattrace.ShadowDatum
