import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPassiveMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotLiftMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxLHS

/-!
# MIRROR — The box brick, left side: the front at the four-letter prefix, letter by letter (G1, step (E), B345)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevBoxLHS` (9ac3435b), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the box LHS to the cut).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The prefix `R•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U ⊗ (M ⊗ U)) ⊙ ((N ⊗ U) ⊗ U)` of the
box brick is first rewritten into letters that the pass calculus handles one at a time: `C'_S ⊗ C'_R` as `(U ⊗ C'_R) ⊙ (C'_S ⊗ U)`
(`blockUnitMerge⁻¹`) and the letter `M` moved behind `N` (`blockInterchange (N ⊗ U) (M ⊗ U)`): the prefix `sPrefixGen₃` with the five letters
`R•_I`, `U ⊗ C'_R` (passive), `C'_S ⊗ U` (active), `(N ⊗ U) ⊗ U` (active), `U ⊗ (M ⊗ U)` (passive). `pextF₁` is natural in the prefix
(`pextF₁_natural`), so the front at `sPrefixGen₂` is the front at `sPrefixGen₃` conjugated by this move (`pextF₁_sPrefixGen₂_eq`).
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Generic

variable {A A' Y K W : B} (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `pextF₁_hom_passFront` (`SortBotLevelsCoevBoxLHS`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pextF₁Mirror` is the front step and `passFrontMirror` (`pext_hom_eq_passFront_mirror`). -/
theorem pextF₁Mirror_hom_passFront (Φ : unitObj B ⟶ W ⊗ (K ⊗ Y)) :
    (pextF₁Mirror C Φ).hom =
      𝟙 _ ⊗≫
      Φ ◁ (frontStepMirror (W := W) C).hom ⊗≫
      (passFrontMirror C Φ).hom ▷ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫
      𝟙 _ := by
  simp only [pextF₁Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, pext_hom_eq_passFront_mirror]
  bicategory

end Generic

section Prefix

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (M : R ⟶ S) (N : S ⟶ P)

/-- Mirror of `sPrefixGen₃` (`SortBotLevelsCoevBoxLHS`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The prefix of the box brick with its letters sorted for the pass calculus, the two `S`-letters merged into one slot letter:
`((R•_I ⊙ (U_I ⊗ C'_R)) ⊙ ((C'_S ⊙ (N ⊗ U)) ⊗ U)) ⊙ (U ⊗ (M ⊗ U))`. -/
abbrev sPrefixGen₃Mirror :
    unitObj B ⟶
      (R' ⊗ S) ⊗ (S' ⊗ P) :=
  ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P))

/-- Mirror of `prefixMove` (`SortBotLevelsCoevBoxLHS`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The move from `sPrefixGen₂Mirror` to `sPrefixGen₃Mirror`: `C'_S ⊗ C'_R` split as `(U ⊗ C'_R) ⊙ (C'_S ⊗ U)` (`blockUnitMerge⁻¹`), `M ⊗ U` passed behind
`(N ⊗ U) ⊗ U` (`blockInterchange`), `(C'_S ⊗ U) ⊙ ((N ⊗ U) ⊗ U)` merged into one slot letter (`tensorLeftComp`). -/
def prefixMoveMirror :
    sPrefixGen₂Mirror cR cS M N ≅
      sPrefixGen₃Mirror cR cS M N :=
  whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge cR cS).symm (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N))) ≪⊗≫ whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso (𝟙 (R' ⊗ R) ⊗ₘ cS) (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).symm) ≪⊗≫ whiskerLeftIso (cR ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (tensorLeftComp (R' ⊗ R) cS (𝟙 S' ⊗ₘ N)) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P))) ≪⊗≫ Iso.refl ((cR ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)))) ≪⊗≫
    Iso.refl _

theorem prefixMoveMirror_hom :
    (prefixMoveMirror cR cS M N).hom =
      𝟙 _ ⊗≫
      runitInv (unitObj B) ◁ ((blockUnitMerge cR cS).inv ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ S)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ N)))) ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ cS) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ N)).inv)) ⊗≫
      runitInv (unitObj B) ◁ ((cR ⊗ₘ 𝟙 (unitObj B)) ◁ ((tensorLeftComp (R' ⊗ R) cS (𝟙 S' ⊗ₘ N)).hom ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)))) ⊗≫
      𝟙 _ := by
  simp only [prefixMoveMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.comp_id, whiskerLeft_comp, Category.assoc]
  bicategory

end Prefix

section Front

variable {R R' S S' P P' : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (M : R ⟶ S) (N : S ⟶ P)

/-- Mirror of `pextF₁_sPrefixGen₂_eq` (`SortBotLevelsCoevBoxLHS`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The front at `sPrefixGen₂Mirror` is the front at `sPrefixGen₃Mirror`, the move before it and its inverse carried into the slot after it. -/
theorem pextF₁Mirror_sPrefixGen₂_eq :
    (pextF₁Mirror cP (sPrefixGen₂Mirror cR cS M N)).hom =
      (prefixMoveMirror cR cS M N).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ≫ (pextF₁Mirror cP (sPrefixGen₃Mirror cR cS M N)).hom ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorFun B).map₂ ((prefixMoveMirror cR cS M N).inv ×ₘ 𝟙 (𝟙 (P' ⊗ P))) ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) := by
  conv_rhs => rw [← Category.assoc, pextF₁Mirror_natural cP (prefixMoveMirror cR cS M N).hom]
  rw [Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  rw [show (tensorFun B).map₂ (((prefixMoveMirror cR cS M N).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P))) ≫ ((prefixMoveMirror cR cS M N).inv ×ₘ 𝟙 (𝟙 (P' ⊗ P)))) = 𝟙 (sPrefixGen₂Mirror cR cS M N ⊗ₘ 𝟙 (P' ⊗ P)) from by
    rw [show ((prefixMoveMirror cR cS M N).hom ×ₘ 𝟙 (𝟙 (P' ⊗ P))) ≫ ((prefixMoveMirror cR cS M N).inv ×ₘ 𝟙 (𝟙 (P' ⊗ P))) = 𝟙 (sPrefixGen₂Mirror cR cS M N ×ₘ 𝟙 (P' ⊗ P)) from Prod.ext (by simp) (by simp)]
    exact (tensorFun B).map₂_id _]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- Mirror of `pextF₁_sPrefixGen₃_letterwise` (`SortBotLevelsCoevBoxLHS`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The front at `sPrefixGen₃Mirror`, letter by letter.** `pextF₁Mirror` at the four-letter prefix `h ⊙ (U ⊗ (M ⊗ U))` with `h = (R•_I ⊙ (U ⊗ C'_R)) ⊙
((C'_S ⊙ (N ⊗ U)) ⊗ U)`: the passive letter `M ⊗ U` passes the two front letters by interchange and the front is stepped in the strand
`R ⊗ R'` (`frontStepMirror_tensorLeft_pass`); the slot letter `(C'_S ⊙ (N ⊗ U)) ⊗ U` passes the stepped front (`passFrontMirror`); `M ⊗ U` is carried into
the slot through `a` (`passFrontMirror_tensorLeft`'s tail); the letters `U ⊗ C'_R` and `R•_I` pass the front (`passCoreMirror`); the slot is merged
(`tensorLeftComp`). -/
theorem pextF₁Mirror_sPrefixGen₃_letterwise :
    (pextF₁Mirror cP (sPrefixGen₃Mirror cR cS M N)).hom =
      𝟙 _ ⊗≫
      ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ runitInv P)).inv ▷ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ⊗≫
      ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).inv) ⊗≫
      ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((frontStepMirror (W := R' ⊗ R) cP).hom ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
      ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ runitInv (S' ⊗ P)) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 (S' ⊗ P) ⊗ₘ cP)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))).hom)) ⊗≫
      (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((passFrontMirror cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 ((S' ⊗ P) ⊗ (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
      (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))))) ⊗≫
      runitInv (unitObj B) ◁ ((passCoreMirror cP (cR ⊗ₘ 𝟙 (unitObj B))).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
      (passCoreMirror cP (runitInv (unitObj B))).hom ▷ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
      𝟙 _ := by
  rw [pextF₁Mirror_hom_passFront, passFrontMirror_comp, passCoreMirror_comp, passCoreMirror_comp, passFrontMirror_tensorLeft, passFrontMirror_hom cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))]
  have e5 := frontStepMirror_tensorLeft_pass cP (Y := P) (K := S') (Q := R' ⊗ R) (W := R' ⊗ S) (𝟙 R' ⊗ₘ M)
  have ex := whisker_exchange (f := (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ≫ runitInv ((R' ⊗ R) ⊗ (S' ⊗ P)) ≫ (𝟙 ((R' ⊗ R) ⊗ (S' ⊗ P)) ⊗ₘ cP)) (g := runitInv ((R' ⊗ R) ⊗ unitObj B) ≫ (𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P))) (passCoreMirror cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))).hom ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))
  calc _ = 𝟙 _ ⊗≫
        ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ◁ (frontStepMirror (W := R' ⊗ S) cP).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange (𝟙 R' ⊗ₘ M) (runitInv (S' ⊗ P))).inv ▷ ((𝟙 (R' ⊗ S) ⊗ₘ (𝟙 (S' ⊗ P) ⊗ₘ cP)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ≫ (α_ _ _ _).hom ≫ (𝟙 (R' ⊗ R) ⊗ₘ runitInv (S' ⊗ P)) ◁ ((α_ _ _ _).inv ≫ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P) ⊗ₘ cP)).inv ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ (α_ _ _ _).hom)) ⊗≫
        ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((frontMergeMirror cP (S' ⊗ P) (R' ⊗ R)).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 ((S' ⊗ P) ⊗ (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
        ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((runitInv ((R' ⊗ R) ⊗ (S' ⊗ P)) ≫ (𝟙 ((R' ⊗ R) ⊗ (S' ⊗ P)) ⊗ₘ cP)) ◁ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
        (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((passCoreMirror cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
        runitInv (unitObj B) ◁ ((passCoreMirror cP (cR ⊗ₘ 𝟙 (unitObj B))).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
        (passCoreMirror cP (runitInv (unitObj B))).hom ▷ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
        𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((α_ _ _ _).inv ≫ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ runitInv P)).inv ▷ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))) ≫ (α_ _ _ _).hom ≫ (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).inv ≫ (α_ _ _ _).inv ≫ (frontStepMirror (W := R' ⊗ R) cP).hom ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P)))) ≫ (α_ _ _ _).hom ≫ (𝟙 (R' ⊗ R) ⊗ₘ runitInv (S' ⊗ P)) ◁ ((α_ _ _ _).hom ≫ (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 (S' ⊗ P) ⊗ₘ cP)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))).hom)) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((frontMergeMirror cP (S' ⊗ P) (R' ⊗ R)).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 ((S' ⊗ P) ⊗ (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((runitInv ((R' ⊗ R) ⊗ (S' ⊗ P)) ≫ (𝟙 ((R' ⊗ R) ⊗ (S' ⊗ P)) ⊗ₘ cP)) ◁ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((passCoreMirror cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          runitInv (unitObj B) ◁ ((passCoreMirror cP (cR ⊗ₘ 𝟙 (unitObj B))).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          (passCoreMirror cP (runitInv (unitObj B))).hom ▷ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          𝟙 _ := by
          rw [e5]
    _ = 𝟙 _ ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ runitInv P)).inv ▷ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).inv) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((frontStepMirror (W := R' ⊗ R) cP).hom ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ runitInv (S' ⊗ P)) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 (S' ⊗ P) ⊗ₘ cP)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))).hom)) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ◁ ((frontMergeMirror cP (S' ⊗ P) (R' ⊗ R)).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 ((S' ⊗ P) ⊗ (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ≫ runitInv ((R' ⊗ R) ⊗ (S' ⊗ P)) ≫ (𝟙 ((R' ⊗ R) ⊗ (S' ⊗ P)) ⊗ₘ cP)) ◁ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ≫ (passCoreMirror cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))).hom ▷ (((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P)) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          runitInv (unitObj B) ◁ ((passCoreMirror cP (cR ⊗ₘ 𝟙 (unitObj B))).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          (passCoreMirror cP (runitInv (unitObj B))).hom ▷ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ runitInv P)).inv ▷ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).inv) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((frontStepMirror (W := R' ⊗ R) cP).hom ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ runitInv (S' ⊗ P)) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 (S' ⊗ P) ⊗ₘ cP)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))).hom)) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ◁ ((frontMergeMirror cP (S' ⊗ P) (R' ⊗ R)).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 ((S' ⊗ P) ⊗ (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((passCoreMirror cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))).hom ▷ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 ((S' ⊗ P) ⊗ (P' ⊗ P)))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ≫ (runitInv ((R' ⊗ R) ⊗ unitObj B) ≫ (𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P))) ◁ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          runitInv (unitObj B) ◁ ((passCoreMirror cP (cR ⊗ₘ 𝟙 (unitObj B))).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          (passCoreMirror cP (runitInv (unitObj B))).hom ▷ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          𝟙 _ := by
          rw [ex]
    _ = _ := by
          bicategory

/-- Mirror of `pextF₁_sPrefixGen₃_slot` (`SortBotLevelsCoevBoxLHS`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The front at `sPrefixGen₃Mirror`, slot form.** `pextF₁Mirror_sPrefixGen₃_letterwise` with the slot letter's pass lifted (`passFrontMirror_slot_lift`):
the front is merged in the strand `R ⊗ R'`, `passFrontMirror` at `C'_S ⊙ (N ⊗ U)` acts in the slot, then the splits, `frontMergeMirror C I (R ⊗ R')`,
`k8MirrorGen`; the interchange of the small `a ⊗ U` with `M ⊗ U` follows. -/
theorem pextF₁Mirror_sPrefixGen₃_slot :
    (pextF₁Mirror cP (sPrefixGen₃Mirror cR cS M N)).hom =
      𝟙 _ ⊗≫
      ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ runitInv P)).inv ▷ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ⊗≫
      ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).inv) ⊗≫
      (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ◁ (tensorLeftComp (R' ⊗ R) (𝟙 S' ⊗ₘ runitInv P) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).hom) ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
      (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (((tensorLeftComp (R' ⊗ R) (cS ≫ (𝟙 S' ⊗ₘ N)) ((𝟙 S' ⊗ₘ runitInv P) ≫ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))).hom ≫ slotRMirror (R' ⊗ R) (passFrontMirror cP (cS ≫ (𝟙 S' ⊗ₘ N))).hom ≫ (tensorLeftComp (R' ⊗ R) (runitInv (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ cP) ≫ ((cS ≫ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc S' P (P' ⊗ P))).inv) ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
      (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ runitInv (unitObj B)) ◁ (tensorLeftComp (R' ⊗ R) (𝟙 (unitObj B) ⊗ₘ cP) (((cS ≫ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc S' P (P' ⊗ P))).inv) ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
      (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ runitInv (unitObj B)) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cP)) ◁ (tensorLeftComp (R' ⊗ R) ((cS ≫ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) (assoc S' P (P' ⊗ P))).inv)) ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
      (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (((frontMergeMirror cP (unitObj B) (R' ⊗ R)).hom ▷ ((𝟙 (R' ⊗ R) ⊗ₘ ((cS ≫ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ assoc S' P (P' ⊗ P)))) ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
      (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ ((k8MirrorGen (R' ⊗ R) (cS ≫ (𝟙 S' ⊗ₘ N)) (P' ⊗ P)).hom ▷ (𝟙 (R' ⊗ R) ⊗ₘ assoc S' P (P' ⊗ P))))) ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
      (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))).hom)))) ⊗≫
      (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))))) ⊗≫
      runitInv (unitObj B) ◁ ((passCoreMirror cP (cR ⊗ₘ 𝟙 (unitObj B))).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
      (passCoreMirror cP (runitInv (unitObj B))).hom ▷ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
      𝟙 _ := by
  rw [pextF₁Mirror_sPrefixGen₃_letterwise]
  have e4 := passFrontMirror_slot_lift cP (cS ≫ (𝟙 S' ⊗ₘ N)) (Q := R' ⊗ R)
  have ex := whisker_exchange (f := (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ runitInv (S' ⊗ P)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 (S' ⊗ P) ⊗ₘ cP))) (g := runitInv ((R' ⊗ R) ⊗ unitObj B) ≫ (𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P)) (passFrontMirror cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))).hom (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))).hom
  calc _ = 𝟙 _ ⊗≫
        ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ runitInv P)).inv ▷ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ⊗≫
        ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).inv) ⊗≫
        (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ◁ ((frontStepMirror (W := R' ⊗ R) cP).hom ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P)))))) ⊗≫
        (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ runitInv (S' ⊗ P)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 (S' ⊗ P) ⊗ₘ cP))) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))).hom ≫ (passFrontMirror cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))).hom ▷ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 ((S' ⊗ P) ⊗ (P' ⊗ P))) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
        (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))))) ⊗≫
        runitInv (unitObj B) ◁ ((passCoreMirror cP (cR ⊗ₘ 𝟙 (unitObj B))).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
        (passCoreMirror cP (runitInv (unitObj B))).hom ▷ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
        𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ runitInv P)).inv ▷ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).inv) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ◁ ((frontStepMirror (W := R' ⊗ R) cP).hom ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P)))))) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((passFrontMirror cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))).hom ▷ ((𝟙 (R' ⊗ R) ⊗ₘ assoc S' P (P' ⊗ P)) ≫ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ≫ (runitInv ((R' ⊗ R) ⊗ unitObj B) ≫ (𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))).hom) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))))) ⊗≫
          runitInv (unitObj B) ◁ ((passCoreMirror cP (cR ⊗ₘ 𝟙 (unitObj B))).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          (passCoreMirror cP (runitInv (unitObj B))).hom ▷ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          𝟙 _ := by
          rw [ex]
    _ = 𝟙 _ ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ runitInv P)).inv ▷ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).inv) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 _ ⊗≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ◁ (frontStepMirror (W := R' ⊗ R) cP).hom ⊗≫ (passFrontMirror cP (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))).hom ▷ (𝟙 (R' ⊗ R) ⊗ₘ assoc S' P (P' ⊗ P)) ⊗≫ 𝟙 _ : (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))) ⟶ runitInv ((R' ⊗ R) ⊗ unitObj B) ≫ (𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ R) ⊗ₘ assoc S' P (P' ⊗ P))) ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))).hom)))) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))))) ⊗≫
          runitInv (unitObj B) ◁ ((passCoreMirror cP (cR ⊗ₘ 𝟙 (unitObj B))).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          (passCoreMirror cP (runitInv (unitObj B))).hom ▷ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ runitInv P)).inv ▷ (𝟙 (R' ⊗ S) ⊗ₘ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))) ⊗≫
          ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 S' ⊗ₘ runitInv P)) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).inv) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ ((𝟙 _ ⊗≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ◁ (tensorLeftComp (R' ⊗ R) (𝟙 S' ⊗ₘ runitInv P) (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP))).hom ⊗≫ ((tensorLeftComp (R' ⊗ R) (cS ≫ (𝟙 S' ⊗ₘ N)) ((𝟙 S' ⊗ₘ runitInv P) ≫ (𝟙 S' ⊗ₘ (𝟙 P ⊗ₘ cP)))).hom ≫ slotRMirror (R' ⊗ R) (passFrontMirror cP (cS ≫ (𝟙 S' ⊗ₘ N))).hom ≫ (tensorLeftComp (R' ⊗ R) (runitInv (unitObj B)) ((𝟙 (unitObj B) ⊗ₘ cP) ≫ ((cS ≫ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc S' P (P' ⊗ P))).inv) ⊗≫ (𝟙 (R' ⊗ R) ⊗ₘ runitInv (unitObj B)) ◁ (tensorLeftComp (R' ⊗ R) (𝟙 (unitObj B) ⊗ₘ cP) (((cS ≫ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc S' P (P' ⊗ P))).inv ⊗≫ (𝟙 (R' ⊗ R) ⊗ₘ runitInv (unitObj B)) ◁ ((𝟙 (R' ⊗ R) ⊗ₘ (𝟙 (unitObj B) ⊗ₘ cP)) ◁ (tensorLeftComp (R' ⊗ R) ((cS ≫ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P)) (assoc S' P (P' ⊗ P))).inv) ⊗≫ (frontMergeMirror cP (unitObj B) (R' ⊗ R)).hom ▷ ((𝟙 (R' ⊗ R) ⊗ₘ ((cS ≫ (𝟙 S' ⊗ₘ N)) ⊗ₘ 𝟙 (P' ⊗ P))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫ runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ ((k8MirrorGen (R' ⊗ R) (cS ≫ (𝟙 S' ⊗ₘ N)) (P' ⊗ P)).hom ▷ (𝟙 (R' ⊗ R) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫ 𝟙 _) ▷ ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ (P ⊗ (P' ⊗ P))))) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ (assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (blockInterchange (𝟙 R' ⊗ₘ M) (assoc S' P (P' ⊗ P))).hom)))) ⊗≫
          (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ◁ (runitInv ((R' ⊗ R) ⊗ unitObj B) ◁ ((𝟙 ((R' ⊗ R) ⊗ unitObj B) ⊗ₘ cP) ◁ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ◁ ((assoc (R' ⊗ R) (S' ⊗ P) (P' ⊗ P) ◁ (tensorIdRight (𝟙 R' ⊗ₘ M) (S' ⊗ P) (P' ⊗ P)).inv ≫ (assocNat (𝟙 R' ⊗ₘ M) (𝟙 (S' ⊗ P)) (𝟙 (P' ⊗ P))).inv) ▷ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))))) ⊗≫
          runitInv (unitObj B) ◁ ((passCoreMirror cP (cR ⊗ₘ 𝟙 (unitObj B))).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P)))) ⊗≫
          (passCoreMirror cP (runitInv (unitObj B))).hom ▷ (((cR ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ ((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B)) (cR ⊗ₘ 𝟙 (unitObj B)) (P' ⊗ P)).hom ▷ (((𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ (((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp (runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N))) (P' ⊗ P)).hom ▷ ((((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) ⊗ₘ 𝟙 (P' ⊗ P)) ≫ assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ cP) ◁ ((tensorRightComp ((runitInv (unitObj B) ≫ (cR ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 (R' ⊗ R) ⊗ₘ (cS ≫ (𝟙 S' ⊗ₘ N)))) ((𝟙 R' ⊗ₘ M) ⊗ₘ 𝟙 (S' ⊗ P)) (P' ⊗ P)).hom ▷ (assoc (R' ⊗ S) (S' ⊗ P) (P' ⊗ P) ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P (P' ⊗ P))))) ⊗≫
          𝟙 _ := by
          rw [e4]
    _ = _ := by
          bicategory

end Front

end Cattrace.MonoidalBicategory
