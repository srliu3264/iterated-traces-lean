import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevUnitTensorPentMirror
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevClosingUnit

/-!
# MIRROR — The unit letters of the core identity's `S`-closing brick (G1, step (E), piece B1): the `L•`-side loop and the slot conversion

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of cb's
`SortBotLevelsCoevClosingUnit` (b024ee3c), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; (B1) the unit letters of the `S`-closing brick: the `R•`-side loop and the slot conversion).
The Lean text is authoritative; the paragraph below is cb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv; piece B1 `pext_closing` by G2 hand cb). Two bricks of
`SortBotLevelsCoevClosing`, in the exact forms `pext_closing` consumes, with the two cells they are about: `runitInvTensorLift Y K V`
(`runitInvTensor Y K` under `− ⊗ U_V`, the `L•`-part of `frontStep`) and `slotConvCarried Bx E` (the slot conversion `σ` at the carried
block: the three `LiftCell`s of `slotToCarriedGenMirror` read backwards, i.e. `slotToCarriedGenMirror⁻¹` before its `k8MirrorGen`s).

* `pext_closing_letter_R`: the letter `R_Y` on the `L•` side — `k2MirrorGen W R_Y` (the naturality of `L•` at `R_Y` in the slot) is
  `k9MirrorGen L•_Y W` (the naturality of `R` at `L•_Y` in the slot), `runitInvTensor Y I` lifted and `leftTwoUnitor I Y` lifted.
  The unit loop of G3's `UnitLoopWeak`, in the slot `(−) ⊗ U_W`. Proved by G1 hand EE (text protocol): the weak twins of UnitLoop's
  mate kit (section `LetterRHelpers`) and the lift.
* `slotConvCarried_unit_eq`: the `a`-forms of the three slot cells (`lunitPentCell` with the counit of `a`, `E` carried through
  `a_{I,Y,−}` by `assocNat`/`tensorIdRight`, `leftTwoUnitor I Y`), lifted, compose to `σ` at `I` — they are the mates of
  `pentagonInvPairMirror`, `k16Gen`, `leftTwoUnitorAssocInv` along `a ⊣ a`, and the units and counits of `a` cancel. TO BE PROVED (text protocol, G1).

Source: Campbell–Ponto, proof of Proposition 6.11.
-/

/-!
## HAND-OFF (su → G1 hand EE, via the lead; 2026-11-15 05:4xZ) — read this block first

This file is the full mirror module `SortBotLevelsCoevClosingUnitMirror` as generated from cb's landed `SortBotLevelsCoevClosingUnit`
(b024ee3c) by su's dictionary, with every declaration that does not yet compile replaced by a `sorry` stub (statement byte-exact, FROZEN once
the lead forwards this file). Public statements (frozen): `lunitInvTensorLiftMirror`, `slotConvCarriedMirror`, `slotConvCarriedMirror_inv`,
`slotConvCarriedMirror_unit_eq`, `pext_closing_letter_R_mirror`, and the triangle twins `assoc_left_triangle_mirror`,
`assoc_left_triangle_inv_mirror`, `assoc_left_triangle_mirror_bc` (all proved). Everything else in the module compiles.

The `sorry`s, by owner:
* EE — (1) `runitAssoc_eq_comp_w`: `Swallowtail.runitAssoc Y X` equals the mirror of `lunitAssocInv`'s letter sequence (counit sandwich of
  `a_{Y,X,I}`, `rightTwoUnitorAssocInv Y X` under `a`, `tensorLeftComp Y (runit X) (runitInv X)`, the unit of `R_X`, `mapId`, `ρ_`). NOT `rfl`
  upstairs (CoherentDualPair l. 153 builds `runitAssoc` on `rightTwoUnitor X Y` directly, no counit sandwich). Proof idea: unfold both;
  `rightTwoUnitorAssocInv X Y = varTgtFirst (assocCounit X Y I) (rightTwoUnitor X Y)` (NecklaceSinkMoves l. 87, `rfl`); the inserted
  `(assocUnit).hom ▷ … ◁ (assocCounit).hom` cancels by `assoc_left_triangle` of `a_{Y,X,I}`; `ext; simp only [varTgtFirst, …]; bicategory`.
  Lower twin: `lunitAssocInv_eq_comp_w` (`rfl`). With (1) proved, `runitAssoc_eq_w` (the iterated-mate reading) compiles as generated.
* EE — (2) `rightTwoUnitor_symm_eq_w`: `(rightTwoUnitor Y X).symm = varTgtFirst (assocUnit Y X I).symm (rightTwoUnitorAssocInv Y X).symm`,
  a zigzag along `a_{Y,X,I} ⊣ a•` (unfold `rightTwoUnitorAssocInv`, `varTgtFirst`; `ext`; the triangle). Lower twin `leftTwoUnitorAssocInv_eq_w` (`rfl`).
* EE — (4) `runitInvNaturality_lunit_hom_w`: the `B`-level unit loop with `L` for `L•`, mirror of `lunitInvNaturality_runit_hom_w`. Needs (3).
  The generated proof (in su's prep `lean/.sandbox/G2/sort_upper/prep_hbrj/SortBotLevelsCoevClosingUnitMirror.lean`, as for (1)–(7)) is cb's text through the dictionary: `hs` from
  `runitNat_lunit_eq`, `h := runitInvNaturality_symm_eq_vmate (lunit Y)`, `vmate_whiskerRightIso_trans`, `fullMate_rightTwoUnitor_symm_w`
  (compiles), `vmate_trans_whiskerRightIso`, `vmate_compCounit₂_whiskerLeft_w`, `← lunitNat_runitInv_eq`; `hTa := assoc_left_triangle_inv_mirror _ _ _`.
* UE (G3) — (3) the right-handed unit-loop lemmas `runitNat_lunit_eq`, `runitInvNaturality_symm_eq_vmate`, `lunitNat_runitInv_eq`: first UE's
  kit `UnitLoopWeakRight` (twins `…_weak`), merged back into the re-bound `SlotUnitForms.UnitLoop` by the in-place set (2026-11-15, step A: this
  module cites the originals; `runitCounit`/`runitUnit` are UnitMates' abbrevs).
* su (in progress, not for the hands) — (5) `pentagonCellMirror_hom_eq'`, (6) `nuBMirror_closed`, (7) `rhoBMirror_eq`.

Compiling: the lowers are landed; the only unlanded import is `SortBotLevelsCoevUnitTensorPentMirror` (W2°, EE): compile
`handoff/SortBotLevelsCoevUnitTensorPentMirror.stub.lean` (md5 9d782dd7; EE's frozen W2° draft with its theorems sorried) as that module into
your private root first (MS's `compile_root.sh` pattern, `lean -o` into the root, LEAN_PATH with the group build replaced by the root), then
this file. Stand-in regeneration from su's prep: `python3 lean/.sandbox/G2/sort_upper/scratch/mk_custub.py SortBotLevelsCoevClosingUnitMirror <lean error log>`.
-/


universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `bicategory` after `(x.symm).hom ↦ x.inv`, `(x.symm).inv ↦ x.hom`: Mathlib's coherence tactic does not read `Iso.symm`, and the
mirror's units and counits of `a• ⊣ a` are `(assocCounit …).symm`, `(assocUnit …).symm` (G1 hand EE, as in
`SortBotLevelsCoevUnitTensorPentMirror`; su's generated proofs use it). -/
local macro "bicat" : tactic => `(tactic| ((try simp only [Iso.symm_hom, Iso.symm_inv]); first | done | bicategory))

section LunitLift

variable (Y K V : B)

/-- Mirror of `lunitInvTensorLift` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The `L•`-part of `frontStepMirror`: `runitInvTensor Y K` under `− ⊗ U_V`, its target split (`L•_Y ⊗ U_K) ⊗ U_V ≅ (L•_{Y⊗K} ⊗ U_V) ⊙ (a_{I,Y,K} ⊗ U_V)`. -/
def lunitInvTensorLiftMirror :
    𝟙 V ⊗ₘ (𝟙 K ⊗ₘ runitInv Y) ≅
      (𝟙 V ⊗ₘ runitInv (K ⊗ Y)) ≫ (𝟙 V ⊗ₘ assoc K Y (unitObj B)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 V)) (runitInvTensor K Y)) ≪≫ (tensorLeftComp V (runitInv (K ⊗ Y)) (assoc K Y (unitObj B))).symm

end LunitLift

section Sigma

variable (Bx : B) {Y A₁ A₂ W : B} (E : A₂ ⊗ A₁ ⟶ unitObj B)

/-- Mirror of `slotConvCarried` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The slot conversion `σ` at the carried block** (the three cells of `slotToCarriedGenMirror` before its `k8MirrorGen`s, read backwards): the closing
letters `a_{Bx⊗Y,A₁,A₂} ⊗ U`, `(U_{Bx⊗Y} ⊗ E) ⊗ U`, `R_{Bx⊗Y} ⊗ U` behind the two `a`s, converted to the slot letters `(U_{Bx} ⊗ x) ⊗ U_W`
by the triangle (`rtuLiftCellMirror⁻¹`), `k16LiftCellMirror⁻¹` and the pentRev (`pentLiftCellMirror⁻¹`). -/
def slotConvCarriedMirror :
    (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) Bx) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y Bx)) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ Bx)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ Bx))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ Bx)) ≅
      (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 Bx)) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 Bx)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) Bx) (whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y Bx)) (whiskerLeftIso (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ Bx)) (whiskerLeftIso (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ Bx))) (rtuLiftCellMirror Bx Y W).symm))) ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) Bx) (whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y Bx)) (whiskerLeftIso (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ Bx)) (whiskerRightIso (k16LiftCellMirror Bx Y E W).symm (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 Bx))))) ≪⊗≫
    whiskerRightIso (pentLiftCellMirror Bx Y A₁ A₂ W).symm ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 Bx))) ≪⊗≫
    Iso.refl _

/-- Mirror of `slotConvCarried_inv` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `σ⁻¹` written out: the pentRev, `k16LiftCellMirror` and the triangle, forwards. -/
theorem slotConvCarriedMirror_inv :
    (slotConvCarriedMirror Bx E).inv =
      𝟙 _ ⊗≫
      (pentLiftCellMirror Bx Y A₁ A₂ W).hom ▷ ((𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 Bx))) ⊗≫
      ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) Bx) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y Bx)) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ Bx))) ◁ ((k16LiftCellMirror Bx Y E W).hom ▷ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 Bx))) ⊗≫
      ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) Bx) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y Bx)) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ Bx)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ Bx)))) ◁ (rtuLiftCellMirror Bx Y W).hom ⊗≫
      𝟙 _ := by
  simp only [slotConvCarriedMirror, bicategoricalIsoComp, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc, Category.id_comp, Category.comp_id, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  bicategory

end Sigma



section LetterRHelpers

/-! ### Private helpers for `pext_closing_letter_R` (G1 hand EE, 2026-11-15): the weak twins of UnitLoop's mate kit, text patterns only -/

/-! #### Right-handed twins of the unit letters (su, 2026-11-15). `runitCounit`/`runitUnit` are UnitMates' abbrevs (re-bound over the weak
class by the in-place set); NecklaceMoves' `lunitInvTensor'` (l. 234) exists for the left unitor only, and `assoc_left_triangle` for `a ⊣ a•`; their
mirrors are carried here as private declarations. -/

-- `runitCounit`/`runitUnit`: UnitMates' abbrevs (imported above; step A of the twin merge, 2026-11-15).

/-- Mirror of NecklaceMoves' `lunitInvTensor' X Y : L•_{X⊗Y} ≅ (L•_X ⊗ U_Y) ⊙ a_{I,X,Y}`: `R•_{Y⊗X} ≅ (U_Y ⊗ R•_X) ⊙ a•_{Y,X,I}`, Stay's `ρ` for
`R•` (`runitInvTensor Y X`) read from the other side (the unit of `a`). The binders are the lower definition's, the letters mirrored. -/
private def runitInvTensor' (X Y : B) : runitInv (Y ⊗ X) ≅ (𝟙 Y ⊗ₘ runitInv X) ≫ assocInv Y X (unitObj B) :=
  (varTgtLast (assocUnit Y X (unitObj B)) (runitInvTensor Y X)).symm

/-- Mirror of `BraidedMonoidalBicategory.assoc_left_triangle`: the left triangle of the adjoint equivalence `a• ⊣ a` with unit `(ε^a)⁻¹`
and counit `(η^a)⁻¹`, which is the inverted right triangle of `a ⊣ a•`. -/
theorem assoc_left_triangle_mirror (X Y Z : B) :
    (assocCounit X Y Z).symm.hom ▷ assocInv X Y Z ≫ (α_ _ _ _).hom ≫ assocInv X Y Z ◁ (assocUnit X Y Z).symm.hom =
      (λ_ (assocInv X Y Z)).hom ≫ (ρ_ (assocInv X Y Z)).inv :=
  ((assocEquiv B).app (X, Y, Z)).right_triangle_inv

/-- Mirror of `((assocEquiv B).app _).right_triangle_hom` (the right triangle of `a ⊣ a•` in the `⊗≫` form of the lower text): the
inverted left triangle of `a ⊣ a•`, `a ◁ (ε^a)⁻¹ ⊗≫ (η^a)⁻¹ ▷ a = ρ ≫ λ⁻¹`. -/
theorem assoc_left_triangle_inv_mirror (X Y Z : B) :
    assoc X Y Z ◁ (assocCounit X Y Z).inv ⊗≫ (assocUnit X Y Z).inv ▷ assoc X Y Z =
      (ρ_ (assoc X Y Z)).hom ≫ (λ_ (assoc X Y Z)).inv := by
  have e : assoc X Y Z ◁ (assocCounit X Y Z).inv ⊗≫ (assocUnit X Y Z).inv ▷ assoc X Y Z =
      assoc X Y Z ◁ (assocCounit X Y Z).inv ≫ (α_ _ _ _).inv ≫ (assocUnit X Y Z).inv ▷ assoc X Y Z := by
    bicategory
  rw [e]
  exact ((assocEquiv B).app (X, Y, Z)).left_triangle_inv

/-- `assoc_left_triangle_mirror` in the `⊗≫` form of the lower texts (the mirror of `((assocEquiv B).app _).left_triangle_hom` where the
lower states the triangle with `⊗≫`). Public, with `assoc_left_triangle_mirror`/`assoc_left_triangle_inv_mirror`: the Closing mirror
uses them too. -/
theorem assoc_left_triangle_mirror_bc (X Y Z : B) :
    (assocCounit X Y Z).inv ▷ assocInv X Y Z ⊗≫ assocInv X Y Z ◁ (assocUnit X Y Z).inv =
      (λ_ (assocInv X Y Z)).hom ≫ (ρ_ (assocInv X Y Z)).inv := by
  have e : (assocCounit X Y Z).inv ▷ assocInv X Y Z ⊗≫ assocInv X Y Z ◁ (assocUnit X Y Z).inv =
      (assocCounit X Y Z).inv ▷ assocInv X Y Z ≫ (α_ _ _ _).hom ≫ assocInv X Y Z ◁ (assocUnit X Y Z).inv := by
    bicategory
  rw [e]
  exact ((assocEquiv B).app (X, Y, Z)).right_triangle_inv

/-- Mirror of `vmate_compCounit₂_whiskerLeft_w` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The vertical mate along a composite counit `compCounit₂ ε₁ ε₂` of a square living on the second factor (`α ≪≫ s₁ ◁ n ≪≫ α⁻¹`): the
counit `ε₁` of the first factor cancels, then the vertical mate of `n` along `ε₂` (two interchanges). -/
private theorem vmate_compCounit₂_whiskerLeft_w {C : Type u} [Bicategory.{w, v} C] {a b c R S : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) {y : S ⟶ R} {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') {s : c ⟶ R} {t : b ⟶ S} (n : s₂ ≫ s ≅ t ≫ y) :
    vmate (compCounit₂ ε₁ ε₂) η (α_ s₁ s₂ s ≪≫ whiskerLeftIso s₁ n ≪≫ (α_ s₁ t y).symm) =
      α_ t₂ t₁ (s₁ ≫ t) ≪≫ whiskerLeftIso t₂ ((α_ t₁ s₁ t).symm ≪≫ whiskerRightIso ε₁ t ≪≫ λ_ t) ≪≫ vmate ε₂ η n := by
  ext
  simp only [vmate_hom, compCounit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫
        ((t₂ ≫ t₁) ≫ s₁ ≫ t) ◁ η.hom ⊗≫
        (t₂ ◁ ((t₁ ≫ s₁) ◁ n.inv ≫ ε₁.hom ▷ (s₂ ≫ s))) ▷ y' ⊗≫
        (ε₂.hom ▷ s) ▷ y' ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((t₂ ≫ t₁) ≫ s₁ ≫ t) ◁ η.hom ⊗≫
          (t₂ ◁ (ε₁.hom ▷ (t ≫ y) ≫ 𝟙 b ◁ n.inv)) ▷ y' ⊗≫
          (ε₂.hom ▷ s) ▷ y' ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          (((t₂ ≫ t₁) ≫ s₁ ≫ t) ◁ η.hom ≫ ((α_ t₂ t₁ (s₁ ≫ t)).hom ≫ t₂ ◁ ((α_ t₁ s₁ t).inv ≫ ε₁.hom ▷ t ≫ (λ_ t).hom)) ▷ (y ≫ y')) ⊗≫
          (t₂ ◁ n.inv) ▷ y' ⊗≫
          (ε₂.hom ▷ s) ▷ y' ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (((α_ t₂ t₁ (s₁ ≫ t)).hom ≫ t₂ ◁ ((α_ t₁ s₁ t).inv ≫ ε₁.hom ▷ t ≫ (λ_ t).hom)) ▷ 𝟙 S ≫ (t₂ ≫ t) ◁ η.hom) ⊗≫
          (t₂ ◁ n.inv) ▷ y' ⊗≫
          (ε₂.hom ▷ s) ▷ y' ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- Mirror of `lunitInvTensor'_symm_eq_w` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `(runitInvTensor' X Y)⁻¹` is Stay's `λ` for `L•` varied along `a` (UnitLoop's `runitInvTensor'_symm_eq`; `rfl`). -/
private theorem runitInvTensor'_symm_eq_w (X Y : B) :
    (runitInvTensor' X Y).symm =
      varTgtLast (assocUnit Y X (unitObj B)) (runitInvTensor Y X) :=
  rfl

/-- Mirror of `lunitInvTensor_eq_w` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `runitInvTensor` is `Swallowtail.runitAssoc` varied along `L_{X⊗Y}` (UnitLoop's `runitInvTensor_eq`; `rfl`). -/
private theorem runitInvTensor_eq_w (X Y : B) :
    runitInvTensor Y X =
      varSrcFirst (runitCounit (Y ⊗ X)) (Swallowtail.runitAssoc Y X) :=
  rfl

/-- `rightTwoUnitor` on `hom` as a sandwich of `rightTwoUnitorAssocInv` (its mate `varTgtFirst (assocCounit) (rightTwoUnitor)`) between the unit of
`a_{Y,X,I}` and the associator: the left triangle identity of `a` (G1 hand EE; as in `SortBotLevelsCoevUnitTensorPentMirror`, where the mirror's
`Swallowtail.runitAssoc` is built from `rightTwoUnitor` while the lower's `lunitAssocInv` is built from `leftTwoUnitor`, whose mirror is
`rightTwoUnitorAssocInv⁻¹`). -/
private theorem rightTwoUnitor_hom_sandwich_w (X Y : B) :
    (λ_ (runit (Y ⊗ X))).inv ≫ (assocUnit Y X (unitObj B)).hom ▷ runit (Y ⊗ X) ≫ (α_ _ _ _).hom ≫
        assoc Y X (unitObj B) ◁ (rightTwoUnitorAssocInv Y X).hom = (rightTwoUnitor Y X).hom := by
  have tri : (assocUnit Y X (unitObj B)).hom ▷ assoc Y X (unitObj B) ≫ (α_ _ _ _).hom ≫
      assoc Y X (unitObj B) ◁ (assocCounit Y X (unitObj B)).hom =
      (λ_ (assoc Y X (unitObj B))).hom ≫ (ρ_ (assoc Y X (unitObj B))).inv :=
    ((assocEquiv B).app (Y, X, unitObj B)).adj.left_triangle_explicit
  simp only [rightTwoUnitorAssocInv, varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ ((assocUnit Y X (unitObj B)).hom ▷ runit (Y ⊗ X) ≫
          (assoc Y X (unitObj B) ≫ assocInv Y X (unitObj B)) ◁ (rightTwoUnitor Y X).hom) ⊗≫
          assoc Y X (unitObj B) ◁ ((assocCounit Y X (unitObj B)).hom ▷ (𝟙 Y ⊗ₘ runit X)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (rightTwoUnitor Y X).hom ≫
          (assocUnit Y X (unitObj B)).hom ▷ (assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ runit X))) ⊗≫
          assoc Y X (unitObj B) ◁ ((assocCounit Y X (unitObj B)).hom ▷ (𝟙 Y ⊗ₘ runit X)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (rightTwoUnitor Y X).hom ⊗≫
          (((assocUnit Y X (unitObj B)).hom ▷ assoc Y X (unitObj B) ≫ (α_ _ _ _).hom ≫
            assoc Y X (unitObj B) ◁ (assocCounit Y X (unitObj B)).hom) ▷ (𝟙 Y ⊗ₘ runit X)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

/-- Mirror of `lunitAssocInv_eq_comp_w` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `Swallowtail.runitAssoc` with its cells typed on the component 1-cells (UnitLoop's `lunitAssocInv_eq_comp`; `rfl`). -/
private theorem runitAssoc_eq_comp_w (X Y : B) :
    Swallowtail.runitAssoc Y X =
      whiskerRightIso (λ_ (runit (Y ⊗ X))).symm (𝟙 Y ⊗ₘ runitInv X) ≪≫ whiskerRightIso (whiskerRightIso (assocUnit Y X (unitObj B)) (runit (Y ⊗ X))) (𝟙 Y ⊗ₘ runitInv X) ≪≫ whiskerRightIso (α_ _ _ _) (𝟙 Y ⊗ₘ runitInv X) ≪≫ whiskerRightIso (whiskerLeftIso (assoc Y X (unitObj B)) (rightTwoUnitorAssocInv Y X)) (𝟙 Y ⊗ₘ runitInv X) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc Y X (unitObj B)) (tensorLeftComp Y (runit X) (runitInv X)) ≪≫ whiskerLeftIso (assoc Y X (unitObj B)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) (runitUnit X).symm)) ≪≫ whiskerLeftIso (assoc Y X (unitObj B)) ((tensorFun B).mapId (Y, X ⊗ unitObj B)) ≪≫ ρ_ (assoc Y X (unitObj B)) := by
  ext
  simp only [Swallowtail.runitAssoc, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc]
  rw [← rightTwoUnitor_hom_sandwich_w]
  simp only [comp_whiskerRight, Category.assoc]
  rfl

/-- Mirror of `lunitAssocInv_eq_w` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `Swallowtail.runitAssoc` as an iterated mate of `λ_{X,Y}`: along `a` (source first) and along `L_X ⊗ U_Y` (target last, with
the whiskered unit of `L_X`) (UnitLoop's `lunitAssocInv_eq`, over the weak class). -/
private theorem runitAssoc_eq_w (X Y : B) :
    Swallowtail.runitAssoc Y X =
      varTgtLast (whiskerLeftEquivUnit Y (runitUnit X)) (varSrcFirst (assocUnit Y X (unitObj B)).symm (rightTwoUnitorAssocInv Y X)) := by
  rw [runitAssoc_eq_comp_w]
  ext
  simp only [varTgtLast, varSrcFirst, whiskerLeftEquivUnit, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeftIso_inv, whiskerRightIso_inv]

/-- Mirror of `leftTwoUnitorAssocInv_eq_w` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `rightTwoUnitor` is `λ_{X,Y}` varied along `a` (UnitLoop's `leftTwoUnitorAssocInv_eq`; `rfl`). -/
private theorem rightTwoUnitor_symm_eq_w (X Y : B) :
    (rightTwoUnitor Y X).symm =
      varTgtFirst (assocUnit Y X (unitObj B)).symm (rightTwoUnitorAssocInv Y X).symm := by
  have tri : assoc Y X (unitObj B) ◁ (assocCounit Y X (unitObj B)).inv ≫ (α_ _ _ _).inv ≫
      (assocUnit Y X (unitObj B)).inv ▷ assoc Y X (unitObj B) =
      (ρ_ (assoc Y X (unitObj B))).hom ≫ (λ_ (assoc Y X (unitObj B))).inv :=
    ((assocEquiv B).app (Y, X, unitObj B)).left_triangle_inv
  ext
  simp only [rightTwoUnitorAssocInv, varTgtFirst, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
  symm
  calc _ = 𝟙 _ ⊗≫ assoc Y X (unitObj B) ◁ ((assocCounit Y X (unitObj B)).inv ▷ (𝟙 Y ⊗ₘ runit X)) ⊗≫
        ((assoc Y X (unitObj B) ≫ assocInv Y X (unitObj B)) ◁ (rightTwoUnitor Y X).inv ≫
          (assocUnit Y X (unitObj B)).inv ▷ runit (Y ⊗ X)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc Y X (unitObj B) ◁ ((assocCounit Y X (unitObj B)).inv ▷ (𝟙 Y ⊗ₘ runit X)) ⊗≫
        ((assocUnit Y X (unitObj B)).inv ▷ (assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ runit X)) ≫ 𝟙 _ ◁ (rightTwoUnitor Y X).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assoc Y X (unitObj B) ◁ (assocCounit Y X (unitObj B)).inv ≫ (α_ _ _ _).inv ≫
          (assocUnit Y X (unitObj B)).inv ▷ assoc Y X (unitObj B)) ▷ (𝟙 Y ⊗ₘ runit X) ⊗≫ (rightTwoUnitor Y X).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

/-- Mirror of `assocInvLunitTensor_left_triangle_w` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The left triangle of the composite adjoint equivalence `a ⊙ (L_Y ⊗ U_I) ⊣ (L•_Y ⊗ U_I) ⊙ a` with `compUnit₂`/`compCounit₂`
(the inverted right triangle of `a` and the whiskered left triangle of `L_Y`; UnitLoop's `assocInvLunitTensor_left_triangle`, weak). -/
private theorem assocRunitTensor_left_triangle_w (Y : B) :
    (compUnit₂ (assocUnit (unitObj B) Y (unitObj B)) (whiskerLeftEquivUnit (unitObj B) (runitUnit Y))).hom ▷ (assoc (unitObj B) Y (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Y)) ≫ (α_ _ _ _).hom ≫ (assoc (unitObj B) Y (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Y)) ◁ (compCounit₂ (assocCounit (unitObj B) Y (unitObj B)) (whiskerLeftEquivCounit (unitObj B) (runitCounit Y))).hom =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  have tri₁ : (assocUnit (unitObj B) Y (unitObj B)).hom ▷ assoc (unitObj B) Y (unitObj B) ≫ (α_ _ _ _).hom ≫ assoc (unitObj B) Y (unitObj B) ◁ (assocCounit (unitObj B) Y (unitObj B)).hom = (λ_ _).hom ≫ (ρ_ _).inv :=
      ((assocEquiv B).app (unitObj B, Y, unitObj B)).adj.left_triangle_explicit
  exact compUnit₂_left_triangle _ _ _ _ tri₁ (whiskerLeftEquiv_left_triangle (unitObj B) (runitUnit Y) (runitCounit Y) ((runitEquiv B).app Y).adj.left_triangle_explicit)

/-- Mirror of `fullMate_leftTwoUnitorAssocInv_w` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (P1, weak) The full reversal of `rightTwoUnitor Y I` along `a ⊙ (L_Y ⊗ U_I) ⊣ (L•_Y ⊗ U_I) ⊙ a` and `L_{Y⊗I}` is Stay's `λ` for
`L•` read from the other side (`runitInvTensor'`): `fullMate_compCounit₂_eq_varTgtLast` with the composite left triangle and the right
triangle of `L_{Y⊗I}`, then the letters' definitions (UnitLoop's `fullMate_leftTwoUnitorAssocInv`, over the weak class). -/
private theorem fullMate_rightTwoUnitor_symm_w (Y : B) :
    fullMate (compCounit₂ (assocCounit (unitObj B) Y (unitObj B)) (whiskerLeftEquivCounit (unitObj B) (runitCounit Y))) (runitUnit (unitObj B ⊗ Y)) (rightTwoUnitor (unitObj B) Y).symm =
      (runitInvTensor' Y (unitObj B)).symm := by
  have hTg : runitInv (unitObj B ⊗ Y) ◁ (runitUnit (unitObj B ⊗ Y)).hom ⊗≫ (runitCounit (unitObj B ⊗ Y)).hom ▷ runitInv (unitObj B ⊗ Y) = (ρ_ (runitInv (unitObj B ⊗ Y))).hom ≫ (λ_ (runitInv (unitObj B ⊗ Y))).inv :=
      ((runitEquiv B).app (unitObj B ⊗ Y)).right_triangle_hom
  rw [fullMate_compCounit₂_eq_varTgtLast (assocUnit (unitObj B) Y (unitObj B)) (assocCounit (unitObj B) Y (unitObj B)) (whiskerLeftEquivUnit (unitObj B) (runitUnit Y)) (whiskerLeftEquivCounit (unitObj B) (runitCounit Y)) (assocRunitTensor_left_triangle_w Y) (runitUnit (unitObj B ⊗ Y)) (runitCounit (unitObj B ⊗ Y)) hTg, runitInvTensor'_symm_eq_w, runitInvTensor_eq_w, runitAssoc_eq_w, rightTwoUnitor_symm_eq_w, varTgtFirst_symm]
  simp only [Iso.symm_symm_eq]

/-- Mirror of `lunitInvNaturality_runit_hom_w` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The unit loop with `R` for `R•`, at the `B`-level, in `hom` form** (the `a`-form of SrcUnitCarry's `lunitInvNaturality_runit_eq` /
UnitLoop's `lunitInvNaturality_runitInv_eq`, over the weak class): the naturality of `L•` at `R_Y` is `(lunitNat L•_Y)⁻¹`, Stay's `λ`
(`runitInvTensor Y I`) on the first letter and `leftTwoUnitor I Y` on the tail. From UE's `runitInvNaturality_symm_eq_vmate`,
`runitNat_lunit_eq`, `lunitNat_runitInv_eq` by mates (`vmate_whiskerRightIso_trans` with `fullMate_rightTwoUnitor_symm_w`,
`vmate_trans_whiskerRightIso`, `vmate_compCounit₂_whiskerLeft_w`), the unit of `a` from the composite counit cancelled against the counit of
`a` in `runitInvTensor'` by the right triangle of `a` (two interchanges). -/
private theorem runitInvNaturality_lunit_hom_w (Y : B) :
    (runitInvNaturality (lunit Y)).hom =
      (lunitNat (runitInv Y)).inv ≫ (runitInvTensor (unitObj B) Y).hom ▷ lunit (Y ⊗ unitObj B) ≫ (α_ _ _ _).hom ≫ runitInv (unitObj B ⊗ Y) ◁ (leftTwoUnitor Y (unitObj B)).inv := by
  have hTL : (runitUnit (unitObj B ⊗ Y)).hom ▷ runit (unitObj B ⊗ Y) ⊗≫ runit (unitObj B ⊗ Y) ◁ (runitCounit (unitObj B ⊗ Y)).hom = (λ_ (runit (unitObj B ⊗ Y))).hom ≫ (ρ_ (runit (unitObj B ⊗ Y))).inv :=
      ((runitEquiv B).app (unitObj B ⊗ Y)).left_triangle_hom
  have hTa : assoc (unitObj B) Y (unitObj B) ◁ (assocCounit (unitObj B) Y (unitObj B)).inv ⊗≫ (assocUnit (unitObj B) Y (unitObj B)).inv ▷ assoc (unitObj B) Y (unitObj B) = (ρ_ (assoc (unitObj B) Y (unitObj B))).hom ≫ (λ_ (assoc (unitObj B) Y (unitObj B))).inv :=
      assoc_left_triangle_inv_mirror _ _ _
  -- `runitNat_lunit_eq` inverted, bracketed for the mate lemmas
  have hs : (runitNat (lunit Y)).symm = whiskerRightIso (rightTwoUnitor (unitObj B) Y) (lunit Y) ≪≫ ((α_ _ _ _ ≪≫ whiskerLeftIso (assoc (unitObj B) Y (unitObj B)) (lunitNat (runit Y)) ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso (leftTwoUnitor Y (unitObj B)).symm (runit Y)) := by
    rw [runitNat_lunit_eq]
    ext
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc]
  have h := runitInvNaturality_symm_eq_vmate (lunit Y)
  rw [hs, vmate_whiskerRightIso_trans _ (compCounit₂ (assocCounit (unitObj B) Y (unitObj B)) (whiskerLeftEquivCounit (unitObj B) (runitCounit Y))) (runitUnit (unitObj B ⊗ Y)) hTL, fullMate_rightTwoUnitor_symm_w, Iso.symm_symm_eq, vmate_trans_whiskerRightIso, vmate_compCounit₂_whiskerLeft_w, ← lunitNat_runitInv_eq] at h
  rw [← Iso.symm_inv (runitInvNaturality (lunit Y)), h]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, runitInvTensor', varTgtLast, Iso.symm_symm_eq, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.symm_hom]
  congr 1
  calc _ = 𝟙 _ ⊗≫
        (𝟙 (unitObj B) ⊗ₘ runitInv Y) ◁ ((assocCounit (unitObj B) Y (unitObj B)).inv ▷ lunit (Y ⊗ unitObj B)) ⊗≫
        ((𝟙 (unitObj B) ⊗ₘ runitInv Y) ◁ (assocInv (unitObj B) Y (unitObj B) ◁ (leftTwoUnitor Y (unitObj B)).inv) ≫ (runitInvTensor (unitObj B) Y).hom ▷ (assocInv (unitObj B) Y (unitObj B) ≫ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫
        runitInv (unitObj B ⊗ Y) ◁ ((assocUnit (unitObj B) Y (unitObj B)).inv ▷ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ⊗≫
        𝟙 _ := by
        bicat
    _ = 𝟙 _ ⊗≫
          (𝟙 (unitObj B) ⊗ₘ runitInv Y) ◁ ((assocCounit (unitObj B) Y (unitObj B)).inv ▷ lunit (Y ⊗ unitObj B)) ⊗≫
          ((runitInvTensor (unitObj B) Y).hom ▷ (assocInv (unitObj B) Y (unitObj B) ≫ assoc (unitObj B) Y (unitObj B) ≫ lunit (Y ⊗ unitObj B)) ≫ (runitInv (unitObj B ⊗ Y) ≫ assoc (unitObj B) Y (unitObj B)) ◁ (assocInv (unitObj B) Y (unitObj B) ◁ (leftTwoUnitor Y (unitObj B)).inv)) ⊗≫
          runitInv (unitObj B ⊗ Y) ◁ ((assocUnit (unitObj B) Y (unitObj B)).inv ▷ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          ((𝟙 (unitObj B) ⊗ₘ runitInv Y) ◁ ((assocCounit (unitObj B) Y (unitObj B)).inv ▷ lunit (Y ⊗ unitObj B)) ≫ (runitInvTensor (unitObj B) Y).hom ▷ ((assocInv (unitObj B) Y (unitObj B) ≫ assoc (unitObj B) Y (unitObj B)) ≫ lunit (Y ⊗ unitObj B))) ⊗≫
          runitInv (unitObj B ⊗ Y) ◁ ((assoc (unitObj B) Y (unitObj B) ≫ assocInv (unitObj B) Y (unitObj B)) ◁ (leftTwoUnitor Y (unitObj B)).inv ≫ (assocUnit (unitObj B) Y (unitObj B)).inv ▷ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ⊗≫
          𝟙 _ := by
        bicat
    _ = 𝟙 _ ⊗≫
          ((runitInvTensor (unitObj B) Y).hom ▷ (𝟙 _ ≫ lunit (Y ⊗ unitObj B)) ≫ (runitInv (unitObj B ⊗ Y) ≫ assoc (unitObj B) Y (unitObj B)) ◁ ((assocCounit (unitObj B) Y (unitObj B)).inv ▷ lunit (Y ⊗ unitObj B))) ⊗≫
          runitInv (unitObj B ⊗ Y) ◁ ((assocUnit (unitObj B) Y (unitObj B)).inv ▷ (assoc (unitObj B) Y (unitObj B) ≫ lunit (Y ⊗ unitObj B)) ≫ 𝟙 _ ◁ (leftTwoUnitor Y (unitObj B)).inv) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]
    _ = 𝟙 _ ⊗≫
          (runitInvTensor (unitObj B) Y).hom ▷ lunit (Y ⊗ unitObj B) ⊗≫
          runitInv (unitObj B ⊗ Y) ◁ ((assoc (unitObj B) Y (unitObj B) ◁ (assocCounit (unitObj B) Y (unitObj B)).inv ⊗≫ (assocUnit (unitObj B) Y (unitObj B)).inv ▷ assoc (unitObj B) Y (unitObj B)) ▷ lunit (Y ⊗ unitObj B)) ⊗≫
          runitInv (unitObj B ⊗ Y) ◁ (leftTwoUnitor Y (unitObj B)).inv ⊗≫
          𝟙 _ := by
        bicat
    _ = _ := by
        rw [hTa]; bicat

end LetterRHelpers

section LetterR

variable {Y W : B}

/-- Mirror of `pext_closing_letter_R` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The letter `R_Y` on the `L•` side** (the unit loop, G3's `UnitLoopWeak`, lifted into `(−) ⊗ U_W`): `k2MirrorGen W R_Y` is `k9MirrorGen L•_Y W`,
`runitInvTensor Y I` lifted (`runitInvTensorLiftMirror Y I W`), and `leftTwoUnitor I Y` lifted
(`tensorLeftComp ≫ ⊗.map₂ (ρ•_{I,Y} ×ₘ 𝟙)`, a cell `(a_{I,Y,I} ⊗ U_W) ⊙ (R_{I⊗Y} ⊗ U_W) ⟶ (U_I ⊗ R_Y) ⊗ U_W`).

**Plan.** (1) The `B`-level fact, the `a`-form of SrcUnitCarry's `lunitInvNaturality_runit_eq` over the weak class:
`(runitInvNaturality (lunit Y)).hom = (lunitNat (runitInv Y)).inv ≫ (runitInvTensor Y I).hom ▷ lunit (I ⊗ Y) ≫ (α_ _ _ _).hom ≫
runitInv (Y ⊗ I) ◁ (leftTwoUnitor I Y).hom` — from UE's four: `runitInvNaturality_symm_eq_vmate (lunit Y)` writes
`(L•-nat R_Y)⁻¹` as the vertical mate of `(runitNat R_Y)⁻¹` along `runitCounit (Y ⊗ I)`, `runitUnit Y`; `runitNat_lunit_eq Y`
writes `(runitNat R_Y)⁻¹` as `(rightTwoUnitor Y I)⁻¹ ▷ R_Y ≫ α ≫ a ◁ lunitNat (runit Y) ≫ α⁻¹ ≫ leftTwoUnitor I Y ▷ L_Y`;
the mate of this pasting by the VerticalMate kit: `vmate_whiskerRightIso_trans` peels `rightTwoUnitor⁻¹` into the full mate
`fullMate (compCounit₂ (assocCounit I Y I).symm (whiskerLeftEquivCounit (runitCounit Y) I)) (runitUnit (Y ⊗ I))
(rightTwoUnitor Y I) = (runitInvTensor' Y I).symm` (the weak twin of UnitLoop's `fullMate_leftTwoUnitorAssocInv`, l. 795:
`fullMate_compCounit₂_eq_varTgtLast` with the composite left triangle `assocInvLunitTensor_left_triangle` (its twin, from
`compUnit₂_left_triangle`, `whiskerLeftEquiv_left_triangle`, the triangles of `a` and `L_Y`) and the `rfl` readings `runitInvTensor'_symm_eq`,
`runitInvTensor_eq`, `lunitAssocInv_eq`, `leftTwoUnitorAssocInv_eq`), `vmate_trans_whiskerRightIso` peels `leftTwoUnitor I Y`, the
vertical mate of `α ≪≫ a ◁ n ≪≫ α⁻¹` along the composite counit is `a ⊙ (L_Y ⊗ U_I)`'s counit of `a` cancelled against the vertical mate of `n`
along `whiskerLeftEquivCounit (runitCounit Y) I` (generic, `vmate_hom` + `bicategory`), which `lunitNat_runitInv_eq Y` identifies with
`lunitNat (runitInv Y)`. The `runitInvTensor'`/`leftTwoUnitorAssocInv` letters become the `a`-forms by `varTgtLast`/`varTgtFirst` unfolded (one
`whisker_exchange`). The pattern is UnitLoop's `lunitInvNaturality_runitInv_eq` (l. 829) with `R` for `R•`.
(2) The lift: apply `fun θ => (tensorLeftComp (lunit Y) (runitInv Y) W).hom ≫ ⊗.map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorLeftComp _ _ W).inv` to (1);
`map₂_prod_id_comp_mirror`, `tensorLeft_map₂_whiskerRight_weak`, `tensorLeft_map₂_associator`, `tensorLeft_map₂_whiskerLeft_weak`; the adjacent
`tensorLeftComp` pairs cancel (`Iso.hom_inv_id_assoc`, `Iso.inv_hom_id_assoc`); `k2MirrorGen`, `k9MirrorGen` (`k9MirrorGen_eq_lift`, `leftStrandLift_hom`) and
`runitInvTensorLiftMirror` unfold to the same atoms; `bicategory`. (The pattern is `frontConv₂Mirror_hom_split` in `SortBotLevelsCoevClosing`.) -/
theorem pext_closing_letter_R_mirror :
    (k2MirrorGen W (lunit Y)).hom =
      𝟙 _ ⊗≫
      (k9MirrorGen W (runitInv Y)).hom ⊗≫
      (lunitInvTensorLiftMirror Y (unitObj B) W).hom ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⊗≫
      (𝟙 W ⊗ₘ runitInv ((unitObj B) ⊗ Y)) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫
      𝟙 _ := by
  -- (2) the lift of the `B`-level loop `runitInvNaturality_lunit_hom_w` into the slot `(−) ⊗ U_W`: `k2MirrorGen` unfolded, the loop inserted,
  -- distributed over the letters by `map₂_prod_id_comp_mirror`, `tensorLeft_map₂_whiskerRight_weak`, `tensorLeft_map₂_associator`,
  -- `tensorLeft_map₂_whiskerLeft_weak`, the adjacent tensorators cancelled (the pattern of `frontConv₂Mirror_hom_split`)
  have hraw : (k2MirrorGen W (lunit Y)).hom = (tensorLeftComp W (lunit Y) (runitInv Y)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (lunitNat (runitInv Y)).inv) ≫ (tensorLeftComp W (𝟙 (unitObj B) ⊗ₘ runitInv Y) (lunit (Y ⊗ unitObj B))).inv ≫ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor (unitObj B) Y).hom) ≫ (tensorLeftComp W (runitInv (unitObj B ⊗ Y)) (assoc (unitObj B) Y (unitObj B))).inv) ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ unitObj B)) ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ runitInv (unitObj B ⊗ Y)) ◁ ((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) := by
    have hk : (k2MirrorGen W (lunit Y)).hom = (tensorLeftComp W (lunit Y) (runitInv Y)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvNaturality (lunit Y)).hom) ≫ (tensorLeftComp W (runitInv (unitObj B ⊗ Y)) (lunit Y ⊗ₘ 𝟙 (unitObj B))).inv := by
      simp only [k2MirrorGen, Pseudofunctor.StrongTrans.postcompNaturality, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, tensorLeft_mapComp_eq, tensorLeft_map₂, Category.assoc]
      rfl
    rw [hk, runitInvNaturality_lunit_hom_w, map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_associator, tensorLeft_map₂_whiskerLeft_weak]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeft_comp, comp_whiskerRight, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rw [hraw, k9MirrorGen_eq_lift, leftStrandLift_hom]
  simp only [lunitInvTensorLiftMirror, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  bicategory

end LetterR

section SigmaUnit

variable {Y A₁ A₂ W : B} (E : A₂ ⊗ A₁ ⟶ unitObj B)


section EFGeneric

set_option linter.unusedSectionVars false

variable {C : Type u} [Bicategory.{w, v} C]

/-- Mirror of `pent_cancel` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The pentagon letter de-mated: `L` is `x₁ ◁ x₂ ◁ η` then `pc ▷ a'`, `pc` is `varSrcLast η' Θ`; whiskering by `a` and closing with
`ε`, then whiskering by `s` and closing with `ε'`, leaves `Θ` (two left triangles, two interchanges). -/
private theorem pent_cancel {A₀ A₁' B₁ B₂ B₃ : C} (x₁ : A₀ ⟶ A₁') (x₂ : A₁' ⟶ B₁) (a : B₁ ⟶ B₂) (a' : B₂ ⟶ B₁) (η : 𝟙 B₁ ≅ a ≫ a') (ε : a' ≫ a ≅ 𝟙 B₂) (tri : η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom = (λ_ a).hom ≫ (ρ_ a).inv) (s : B₂ ⟶ B₃) (s' : B₃ ⟶ B₂) (η' : 𝟙 B₂ ≅ s ≫ s') (ε' : s' ≫ s ≅ 𝟙 B₃) (tri' : η'.hom ▷ s ≫ (α_ s s' s).hom ≫ s ◁ ε'.hom = (λ_ s).hom ≫ (ρ_ s).inv) (y : A₀ ⟶ B₃) (Θ : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) (pc : x₁ ≫ x₂ ≫ a ⟶ y ≫ s') (hpc : pc = (ρ_ (x₁ ≫ x₂ ≫ a)).inv ≫ (x₁ ≫ x₂ ≫ a) ◁ η'.hom ≫ (α_ (x₁ ≫ x₂ ≫ a) s s').inv ≫ Θ ▷ s') (L : x₁ ≫ x₂ ⟶ y ≫ s' ≫ a') (hL : L = 𝟙 _ ⊗≫ x₁ ◁ (x₂ ◁ η.hom) ⊗≫ pc ▷ a' ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ L ▷ a ⊗≫ (y ≫ s') ◁ ε.hom ⊗≫ 𝟙 _ : x₁ ≫ x₂ ≫ a ⟶ y ≫ s') ▷ s ≫ (α_ y s' s).hom ≫ y ◁ ε'.hom ≫ (ρ_ y).hom =
      Θ := by
  subst hL
  calc _ = (𝟙 _ ⊗≫ ((x₁ ≫ x₂) ◁ (η.hom ▷ a)) ▷ s ⊗≫ (pc ▷ (a' ≫ a) ≫ (y ≫ s') ◁ ε.hom) ▷ s ⊗≫ ((α_ y s' s).hom ≫ y ◁ ε'.hom ≫ (ρ_ y).hom) : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        bicategory
    _ = (𝟙 _ ⊗≫ ((x₁ ≫ x₂) ◁ (η.hom ▷ a)) ▷ s ⊗≫ ((x₁ ≫ x₂ ≫ a) ◁ ε.hom ≫ pc ▷ 𝟙 _) ▷ s ⊗≫ ((α_ y s' s).hom ≫ y ◁ ε'.hom ≫ (ρ_ y).hom) : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ ((x₁ ≫ x₂) ◁ (η.hom ▷ a ≫ (α_ a a' a).hom ≫ a ◁ ε.hom)) ▷ s ⊗≫ pc ▷ s ⊗≫ ((α_ y s' s).hom ≫ y ◁ ε'.hom ≫ (ρ_ y).hom) : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        bicategory
    _ = (𝟙 _ ⊗≫ ((x₁ ≫ x₂) ◁ ((λ_ a).hom ≫ (ρ_ a).inv)) ▷ s ⊗≫ pc ▷ s ⊗≫ ((α_ y s' s).hom ≫ y ◁ ε'.hom ≫ (ρ_ y).hom) : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        rw [tri]
    _ = (𝟙 _ ⊗≫ (x₁ ≫ x₂ ≫ a) ◁ (η'.hom ▷ s) ⊗≫ (Θ ▷ (s' ≫ s) ≫ y ◁ ε'.hom) ⊗≫ 𝟙 _ : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        subst hpc
        bicategory
    _ = (𝟙 _ ⊗≫ (x₁ ≫ x₂ ≫ a) ◁ (η'.hom ▷ s) ⊗≫ (((x₁ ≫ x₂ ≫ a) ≫ s) ◁ ε'.hom ≫ Θ ▷ 𝟙 _) ⊗≫ 𝟙 _ : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ (x₁ ≫ x₂ ≫ a) ◁ (η'.hom ▷ s ≫ (α_ s s' s).hom ≫ s ◁ ε'.hom) ⊗≫ Θ : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (x₁ ≫ x₂ ≫ a) ◁ ((λ_ s).hom ≫ (ρ_ s).inv) ⊗≫ Θ : (x₁ ≫ x₂ ≫ a) ≫ s ⟶ y) := by
        rw [tri']
    _ = Θ := by
        bicategory

/-- Mirror of `slot_cancel` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The three slot letters compose to the three lifted cells: `ρ•` is `u' ◁ q` closed by `ε'`; `ν` closed by `ε'` is `s' ◁ k`
closed by `ε` (`H2`); `π` closed by `ε` is `p` (`H1`). -/
private theorem slot_cancel {A B₁ B₂ C₁ C₂ D : C} (x : A ⟶ B₁) (s : B₁ ⟶ B₂) (s' : B₂ ⟶ B₁) (ε : s' ≫ s ≅ 𝟙 B₂) (y : A ⟶ B₂) (e : B₁ ⟶ C₁) (m : B₂ ⟶ C₂) (u : C₁ ⟶ C₂) (u' : C₂ ⟶ C₁) (ε' : u' ≫ u ≅ 𝟙 C₂) (r : C₁ ⟶ D) (t : C₂ ⟶ D) (π : x ⟶ y ≫ s') (ν : s' ≫ e ⟶ m ≫ u') (p : x ≫ s ⟶ y) (k : e ≫ u ⟶ s ≫ m) (q : r ⟶ u ≫ t) (H1 : π ▷ s ≫ (α_ y s' s).hom ≫ y ◁ ε.hom ≫ (ρ_ y).hom = p) (H2 : ν ▷ u ≫ (α_ m u' u).hom ≫ m ◁ ε'.hom ≫ (ρ_ m).hom = (α_ s' e u).hom ≫ s' ◁ k ≫ (α_ s' s m).inv ≫ ε.hom ▷ m ≫ (λ_ m).hom) :
    (𝟙 _ ⊗≫ π ▷ (e ≫ r) ⊗≫ y ◁ (ν ▷ r) ⊗≫ (y ≫ m) ◁ (u' ◁ q ≫ (α_ u' u t).inv ≫ ε'.hom ▷ t ≫ (λ_ t).hom) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) =
      𝟙 _ ⊗≫
      (x ≫ e) ◁ q ⊗≫
      x ◁ (k ▷ t) ⊗≫
      p ▷ (m ≫ t) ⊗≫
      𝟙 _ := by
  calc _ = (𝟙 _ ⊗≫ π ▷ (e ≫ r) ⊗≫ y ◁ (ν ▷ r ≫ (m ≫ u') ◁ q) ⊗≫ (y ≫ m) ◁ ((α_ u' u t).inv ≫ ε'.hom ▷ t ≫ (λ_ t).hom) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        bicategory
    _ = (𝟙 _ ⊗≫ π ▷ (e ≫ r) ⊗≫ y ◁ ((s' ≫ e) ◁ q ≫ ν ▷ (u ≫ t)) ⊗≫ (y ≫ m) ◁ ((α_ u' u t).inv ≫ ε'.hom ▷ t ≫ (λ_ t).hom) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ (π ▷ (e ≫ r) ≫ (y ≫ s') ◁ (e ◁ q)) ⊗≫ y ◁ (ν ▷ (u ≫ t)) ⊗≫ (y ≫ m) ◁ ((α_ u' u t).inv ≫ ε'.hom ▷ t ≫ (λ_ t).hom) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (x ◁ (e ◁ q) ≫ π ▷ (e ≫ u ≫ t)) ⊗≫ y ◁ (ν ▷ (u ≫ t)) ⊗≫ (y ≫ m) ◁ ((α_ u' u t).inv ≫ ε'.hom ▷ t ≫ (λ_ t).hom) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ π ▷ ((e ≫ u) ≫ t) ⊗≫ y ◁ ((ν ▷ u ≫ (α_ m u' u).hom ≫ m ◁ ε'.hom ≫ (ρ_ m).hom) ▷ t) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ π ▷ ((e ≫ u) ≫ t) ⊗≫ y ◁ (((α_ s' e u).hom ≫ s' ◁ k ≫ (α_ s' s m).inv ≫ ε.hom ▷ m ≫ (λ_ m).hom) ▷ t) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        rw [H2]
    _ = (𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ (π ▷ ((e ≫ u) ≫ t) ≫ (y ≫ s') ◁ (k ▷ t)) ⊗≫ (y ◁ (ε.hom ▷ (m ≫ t))) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ (x ◁ (k ▷ t) ≫ π ▷ ((s ≫ m) ≫ t)) ⊗≫ (y ◁ (ε.hom ▷ (m ≫ t))) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        rw [← whisker_exchange]
    _ = (𝟙 _ ⊗≫ (x ≫ e) ◁ q ⊗≫ x ◁ (k ▷ t) ⊗≫ (π ▷ s ≫ (α_ y s' s).hom ≫ y ◁ ε.hom ≫ (ρ_ y).hom) ▷ (m ≫ t) ⊗≫ 𝟙 _ : x ≫ e ≫ r ⟶ y ≫ m ≫ t) := by
        bicategory
    _ = _ := by
        rw [H1]

end EFGeneric

/-! ### The proof of `slotConvCarried_unit_eq`: private helpers (G1 hand EF, text protocol).

Two generic pasting identities of a bicategory (`pent_cancel`, `slot_cancel`); the `B`-level readings of the three cells
(`pentagonCell` as `varSrcLast` of the pentagonator pasting, which is `pentagonInvPair⁻¹`; `lunitPentCell⁻¹`; the modification axiom of
`ε^a` at `(U_I, U_Y, E)`; `rightTwoUnitorAssocInv` as `varTgtFirst`); their transport into the slot `(−) ⊗ U_W` (`map₂_prod_comp_id`,
`tensorRight_map₂_whiskerLeft/Right_weak`, `tensorRight_map₂_associator(_inv)`, the unitor constraints of `tensorRight W`); then the slot
instance of `slot_cancel` against `slotConvCarried` unfolded. The local notations below are the statement's terms, verbatim
(`I = unitObj B`, `⟪x⟫ = x ⊗ₘ 𝟙 W`). -/

set_option quotPrecheck false

local notation "Iu" => (unitObj B)
local notation "a₂i" => (assoc A₂ (A₁ ⊗ Y) (unitObj B))
local notation "A₁i" => (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))
local notation "a₄" => (assocInv A₂ A₁ (Y ⊗ (unitObj B)))
local notation "a₄i" => (assoc A₂ A₁ (Y ⊗ (unitObj B)))
local notation "eA" => (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))
local notation "a₅" => (assocInv (A₂ ⊗ A₁) Y (unitObj B))
local notation "a₅i" => (assoc (A₂ ⊗ A₁) Y (unitObj B))
local notation "eE" => (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))
local notation "eI" => ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))
local notation "aYI" => (assocInv (unitObj B) Y (unitObj B))
local notation "aYIi" => (assoc (unitObj B) Y (unitObj B))
local notation "rIY" => (lunit (Y ⊗ (unitObj B)))
local notation "rY" => (lunit Y ⊗ₘ 𝟙 (unitObj B))
local notation "ε₅" => (assocUnit (A₂ ⊗ A₁) Y (unitObj B)).symm
local notation "η₅" => (assocCounit (A₂ ⊗ A₁) Y (unitObj B)).symm
local notation "ε₄" => (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).symm
local notation "η₄" => (assocCounit A₂ A₁ (Y ⊗ (unitObj B))).symm
local notation "εYI" => (assocUnit (unitObj B) Y (unitObj B)).symm
local notation "pip" => (pentagonInvPairMirror A₂ A₁ Y (unitObj B))
local notation "k16" => (k6Gen E Y (unitObj B))
local notation "rtuB" => (leftTwoUnitorAssocInv Y (unitObj B)).symm
local notation "lpc" => (lunitPentCellMirror Y A₁ A₂)
local notation "⟪" x "⟫" => (𝟙 W ⊗ₘ x)
/-- The statement's `π•`: `lunitPentCell⁻¹` with the counit of `a_{I⊗Y,A₁,A₂}`. -/
local notation "piB" => (𝟙 _ ⊗≫ (lunitPentCellMirror Y A₁ A₂).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫ ((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv ⊗≫ 𝟙 _ : assoc A₂ (A₁ ⊗ Y) (unitObj B) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B))
/-- The statement's `ν•`: `E` carried through `a•_{I,Y,−}`. -/
local notation "nuB" => (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)
/-- The statement's `π•W`, `ν•W`, `ρ•W`: the three cells lifted into the slot. -/
local notation "piW" => ((tensorLeftComp₃ W (assoc A₂ (A₁ ⊗ Y) (unitObj B)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) (assocInv A₂ A₁ (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (𝟙 _ ⊗≫ (lunitPentCellMirror Y A₁ A₂).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫ ((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv ⊗≫ 𝟙 _ : assoc A₂ (A₁ ⊗ Y) (unitObj B) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B))) ≫ (tensorLeftComp W (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) (assoc (A₂ ⊗ A₁) Y (unitObj B))).inv)
local notation "nuW" => ((tensorLeftComp W (assoc (A₂ ⊗ A₁) Y (unitObj B)) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)) ≫ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv)
local notation "rhoW" => ((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv))
/-- The tensorators of `pentLiftCell`, as the prefix of the lift of `pentagonInvPair⁻¹`. -/
local notation "PRE" => ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ◁ (tensorLeftComp W (assocInv A₂ A₁ (Y ⊗ (unitObj B))) (assocInv (A₂ ⊗ A₁) Y (unitObj B))).hom ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) (assocInv A₂ A₁ (Y ⊗ (unitObj B)) ≫ assocInv (A₂ ⊗ A₁) Y (unitObj B))).hom) ≫ (tensorLeftComp W (assoc A₂ (A₁ ⊗ Y) (unitObj B)) ((𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ≫ assocInv (A₂ ⊗ A₁) Y (unitObj B))).hom)

set_option quotPrecheck true

section EFBLevel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Mirror of `pip_inv_eq` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentagonInvPairMirror⁻¹` at `(I, Y, A₁, A₂)` letter by letter, nested as `Iso.trans_inv` nests it: the specialization of
`pentagonInvPair_inv_eq` (`Weak/ThreeBlockCells/PentVarPentagonInvPair`, not in this module's import closure); definitional. -/
private theorem pip_inv_eq_mirror :
    (pip).inv =
      (((a₂i ◁ (((((A₁i ◁ (pentRev A₂ A₁ Y Iu).inv ≫ (α_ A₁i (𝟙 A₂ ⊗ₘ assocInv A₁ Y Iu) (assocInv A₂ (A₁ ⊗ Y) Iu ≫ eA)).inv) ≫ (tensorLeftComp A₂ (assoc A₁ Y Iu) (assocInv A₁ Y Iu)).hom ▷ (assocInv A₂ (A₁ ⊗ Y) Iu ≫ eA)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 A₂) ×ₘ (assocUnit A₁ Y Iu).inv) ▷ (assocInv A₂ (A₁ ⊗ Y) Iu ≫ eA)) ≫ ((tensorFun B).mapId (A₂, (A₁ ⊗ Y) ⊗ Iu)).hom ▷ (assocInv A₂ (A₁ ⊗ Y) Iu ≫ eA)) ≫ (λ_ (assocInv A₂ (A₁ ⊗ Y) Iu ≫ eA)).hom)) ≫ (α_ a₂i (assocInv A₂ (A₁ ⊗ Y) Iu) eA).inv) ≫ (assocUnit A₂ (A₁ ⊗ Y) Iu).inv ▷ eA) ≫ (λ_ eA).hom :=
  rfl

set_option hygiene false in
local notation "s₂q" => (a₂i ≫ A₁i)
set_option hygiene false in
local notation "t₂q" => ((𝟙 A₂ ⊗ₘ assocInv A₁ Y (unitObj B)) ≫ assocInv A₂ (A₁ ⊗ Y) (unitObj B))
set_option hygiene false in
local notation "ε₁q" => (whiskerRightEquivCounit (assocCounit A₂ A₁ Y) (unitObj B))
set_option hygiene false in
local notation "ε₂q" => (compCounit₂ (assocCounit A₂ (A₁ ⊗ Y) (unitObj B)) (whiskerLeftEquivCounit A₂ (assocCounit A₁ Y (unitObj B))))
set_option hygiene false in
local notation "η₂q" => (compUnit₂ (assocUnit A₂ (A₁ ⊗ Y) (unitObj B)) (whiskerLeftEquivUnit A₂ (assocUnit A₁ Y (unitObj B))))
set_option hygiene false in
local notation "fMq" => (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit A₂ A₁ Y) (unitObj B)) (compCounit₂ (assocCounit A₂ (A₁ ⊗ Y) (unitObj B)) (whiskerLeftEquivCounit A₂ (assocCounit A₁ Y (unitObj B))))) (compUnit₂ (assocUnit (A₂ ⊗ A₁) Y (unitObj B)) (assocUnit A₂ A₁ (Y ⊗ (unitObj B)))) (pentagonator A₂ A₁ Y (unitObj B)))
set_option hygiene false in
local notation "Pq" => (pentagonCellMirror A₂ A₁ Y (unitObj B))

/-- (P1, G1 hand EE) `pentagonCellMirror⁻¹` is the vertical mate of the pentagonator along `a_{A₂,A₁,Y} ⊗ U_I ⊣ a• ⊗ U_I` (counit
`ε₁q`) and `a_{A₂,A₁,Y⊗I} ⊣ a•` (unit): cb's `varTgtLast` unfolded against `vmate_hom` is coherence. -/
private theorem pentagonCellMirror_inv_eq_vmate_ee :
    (Pq).inv ≫ (α_ a₂i A₁i a₄).inv =
      (vmate (ε₁q) (assocUnit A₂ A₁ (Y ⊗ (unitObj B))) (pentagonator A₂ A₁ Y (unitObj B))).hom := by
  simp only [pentagonCellMirror, varTgtLast, bicategoricalIsoComp, vmate_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_symm_eq, Category.assoc]
  bicategory

/-- (E, G1 hand EE) The counit compatibility of `pentRev`'s full reversal with `pentagonCellMirror` (`IsModif.fullMate_vmate_counit`
read backwards, `IsModif.symm`): `ε₂q⁻¹ ▷ a• ⊙ (t₂ ◁ pentagonCellMirror)` is `a• ◁ η_{a₅} ⊙ (fMq⁻¹ ▷ a₅i)`, i.e. the pentagon letter de-mated
on the left along `t₂ = (U_{A₂} ⊗ a•) ⊙ a•` equals the full reversal of `π` read backwards, de-mated on the right along `a_{A₂⊗A₁,Y,I}`. -/
private theorem pentagonCellMirror_counit_eq_ee :
    (ε₂q).inv ▷ a₄ ≫ (α_ _ _ _).hom ≫ t₂q ◁ ((α_ a₂i A₁i a₄).hom ≫ (Pq).hom) =
      (λ_ a₄).hom ≫ (ρ_ a₄).inv ≫ a₄ ◁ (assocCounit (A₂ ⊗ A₁) Y (unitObj B)).inv ≫ (α_ _ _ _).inv ≫ (fMq).inv ▷ a₅i ≫
        (α_ _ _ _).hom := by
  have hT : (assocUnit (A₂ ⊗ A₁) Y (unitObj B)).hom ▷ a₅i ⊗≫ a₅i ◁ (assocCounit (A₂ ⊗ A₁) Y (unitObj B)).hom =
      (λ_ a₅i).hom ≫ (ρ_ a₅i).inv :=
    ((assocEquiv B).app (A₂ ⊗ A₁, Y, unitObj B)).left_triangle_hom
  have E := (IsModif.symm (θ := assocCounit (A₂ ⊗ A₁) Y (unitObj B)) (θ' := ε₂q)
    (IsModif.fullMate_vmate_counit (ε₁q) (ε₂q) (assocUnit (A₂ ⊗ A₁) Y (unitObj B)) (assocUnit A₂ A₁ (Y ⊗ (unitObj B)))
      (assocCounit (A₂ ⊗ A₁) Y (unitObj B)) hT (pentagonator A₂ A₁ Y (unitObj B)))).eq
  simp only [compNat_hom, idNat_hom, Iso.symm_hom, Category.assoc] at E
  rw [← pentagonCellMirror_inv_eq_vmate_ee] at E
  have hε₂ : (ε₂q).inv ▷ a₄ =
      (λ_ a₄).hom ≫ (ρ_ a₄).inv ≫ a₄ ◁ (assocCounit (A₂ ⊗ A₁) Y (unitObj B)).inv ≫ (α_ _ _ _).inv ≫ (fMq).inv ▷ a₅i ≫
        (α_ _ _ _).hom ≫ t₂q ◁ ((Pq).inv ≫ (α_ a₂i A₁i a₄).inv) ≫ (α_ _ _ _).inv := by
    rw [E]; simp
  rw [hε₂]
  simp only [Category.assoc, whiskerLeft_comp, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom,
    Category.comp_id]

/-- Mirror of `pentagonCell_hom_eq'` (`SortBotLevelsCoevClosingUnit`); the statement is the token mirror (its shape is fixed by the generic
`pent_cancel`), the proof is NOT: downstairs `pentagonCell` is `varSrcLast η₅` of `pentagonInvPair`'s letters by definition (`pip_inv_eq` is
`rfl`), upstairs cb's `pentagonCellMirror X Y Z W` (Weak/Basic l. 365) is `Iso.refl ≪⊗≫ varTgtLast (assocUnit X Y (Z⊗W)) (… (whiskerRightEquivCounit
(assocCounit X Y Z) W).symm ▷ᵢ … ≪⊗≫ (a•_{X,Y,Z} ⊗ U_W) ◁ᵢ pentagonator X Y Z W …)` while `pentagonInvPairMirror X Y Z W` (ShadowRearrangementUpper
l. 120) inserts the units of `a_{X,Y⊗Z,W}` and `U_X ⊗ a_{Y,Z,W}` in front of `pentRev X Y Z W = α⁻¹ ≪≫ fullMate (compCounit₂ (ε_{X,Y,Z} ⊗ U_W)
(compCounit₂ ε_{X,Y⊗Z,W} (U_X ⊗ ε_{Y,Z,W}))) (compUnit₂ η_{X⊗Y,Z,W} η_{X,Y,Z⊗W}) (pentagonator X Y Z W)`. So the claim, generically, is
`pentagonCellMirror X Y Z W = varSrcLast (assocCounit (X⊗Y) Z W).symm (α ≪≫ _ ◁ᵢ α ≪≫ (pentagonInvPairMirror X Y Z W).symm)`: the full mate of `π`
along three counits and two units, de-mated along `a_{X,Y⊗Z,W}`, `U_X ⊗ a_{Y,Z,W}` (inside `pentagonInvPairMirror`) and `a_{X⊗Y,Z,W}` (the outer
`varSrcLast`), equals the mate along the remaining `ε_{X,Y,Z} ⊗ U_W` and `η_{X,Y,Z⊗W}` — three zigzag cancellations (the left triangles of
`a_{X,Y⊗Z,W}`, of `U_X ⊗ a_{Y,Z,W}` (`whiskerLeftEquiv_left_triangle`) and of `a_{X⊗Y,Z,W}`), the sibling of W2°'s `lunitPentCellMirror_hom_eq`
(`fullMate_compCounit₂_eq_varTgtLast` is the API route). Here with `(X, Y, Z, W) = (A₂, A₁, Y, I)` and the generated proof's `rw [pip_inv_eq_mirror]`
(a `rfl` reading of `(pip).inv`, which compiles) as the first step. HAND-OFF candidate (su → EE through the lead, 06:1xZ); `sorry` until proved. -/
private theorem pentagonCellMirror_hom_eq' :
    (pentagonCellMirror A₂ A₁ Y Iu).hom =
      (ρ_ (a₂i ≫ A₁i ≫ a₄)).inv ≫ (a₂i ≫ A₁i ≫ a₄) ◁ (η₅).hom ≫ (α_ (a₂i ≫ A₁i ≫ a₄) a₅ a₅i).inv ≫ ((α_ a₂i (A₁i ≫ a₄) a₅).hom ≫ a₂i ◁ (α_ A₁i a₄ a₅).hom ≫ (pip).inv) ▷ a₅i := by
  have tri_a₂ : (assocUnit A₂ (A₁ ⊗ Y) (unitObj B)).hom ▷ a₂i ≫ (α_ _ _ _).hom ≫ a₂i ◁ (assocCounit A₂ (A₁ ⊗ Y) (unitObj B)).hom =
      (λ_ a₂i).hom ≫ (ρ_ a₂i).inv :=
    ((assocEquiv B).app (A₂, A₁ ⊗ Y, unitObj B)).adj.left_triangle_explicit
  have tri_a₁ : (assocUnit A₁ Y (unitObj B)).hom ▷ assoc A₁ Y (unitObj B) ≫ (α_ _ _ _).hom ≫
      assoc A₁ Y (unitObj B) ◁ (assocCounit A₁ Y (unitObj B)).hom =
      (λ_ (assoc A₁ Y (unitObj B))).hom ≫ (ρ_ (assoc A₁ Y (unitObj B))).inv :=
    ((assocEquiv B).app (A₁, Y, unitObj B)).adj.left_triangle_explicit
  have triS : (η₂q).hom ▷ s₂q ≫ (α_ _ _ _).hom ≫ s₂q ◁ (ε₂q).hom = (λ_ s₂q).hom ≫ (ρ_ s₂q).inv :=
    compUnit₂_left_triangle (assocUnit A₂ (A₁ ⊗ Y) (unitObj B)) (assocCounit A₂ (A₁ ⊗ Y) (unitObj B))
      (whiskerLeftEquivUnit A₂ (assocUnit A₁ Y (unitObj B))) (whiskerLeftEquivCounit A₂ (assocCounit A₁ Y (unitObj B))) tri_a₂
      (whiskerLeftEquiv_left_triangle A₂ (assocUnit A₁ Y (unitObj B)) (assocCounit A₁ Y (unitObj B)) tri_a₁)
  have triS' : s₂q ◁ (ε₂q).inv ≫ (α_ _ _ _).inv ≫ (η₂q).inv ▷ s₂q = (ρ_ s₂q).hom ≫ (λ_ s₂q).inv := by
    have h := congrArg Iso.inv (Iso.ext triS :
      whiskerRightIso (η₂q) s₂q ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso s₂q (ε₂q) = λ_ s₂q ≪≫ (ρ_ s₂q).symm)
    simpa only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc] using h
  have hπ : (pentRev A₂ A₁ Y (unitObj B)).inv = (fMq).inv ≫ (α_ _ _ _).hom := rfl
  have hη₂ : (η₂q).inv =
      ((α_ _ _ _).hom ≫ a₂i ◁ (((α_ _ _ _).inv ≫
        (whiskerLeftEquivUnit A₂ (assocUnit A₁ Y (unitObj B))).inv ▷ assocInv A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (λ_ _).hom)) ≫
        (assocUnit A₂ (A₁ ⊗ Y) (unitObj B)).inv := rfl
  have hW : (whiskerLeftEquivUnit A₂ (assocUnit A₁ Y (unitObj B))).inv =
      (tensorLeftComp A₂ (assoc A₁ Y (unitObj B)) (assocInv A₁ Y (unitObj B))).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 A₂) ×ₘ (assocUnit A₁ Y (unitObj B)).inv) ≫
        ((tensorFun B).mapId (A₂, (A₁ ⊗ Y) ⊗ unitObj B)).hom := by
    simp only [whiskerLeftEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      Category.assoc]
  calc (Pq).hom
      = 𝟙 _ ⊗≫ ((s₂q ◁ (ε₂q).inv ≫ (α_ _ _ _).inv ≫ (η₂q).inv ▷ s₂q) ▷ a₄) ⊗≫ (Pq).hom := by
        rw [triS']; bicategory
    _ = 𝟙 _ ⊗≫ s₂q ◁ ((ε₂q).inv ▷ a₄) ⊗≫
          ((η₂q).inv ▷ (s₂q ≫ a₄) ≫ 𝟙 ((A₂ ⊗ (A₁ ⊗ Y)) ⊗ unitObj B) ◁ ((α_ a₂i A₁i a₄).hom ≫ (Pq).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ s₂q ◁ ((ε₂q).inv ▷ a₄) ⊗≫
          ((s₂q ≫ t₂q) ◁ ((α_ a₂i A₁i a₄).hom ≫ (Pq).hom) ≫ (η₂q).inv ▷ (eA ≫ a₅i)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ s₂q ◁ ((ε₂q).inv ▷ a₄ ≫ (α_ _ _ _).hom ≫ t₂q ◁ ((α_ a₂i A₁i a₄).hom ≫ (Pq).hom)) ⊗≫
          (η₂q).inv ▷ (eA ≫ a₅i) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ s₂q ◁ ((λ_ a₄).hom ≫ (ρ_ a₄).inv ≫ a₄ ◁ (assocCounit (A₂ ⊗ A₁) Y (unitObj B)).inv ≫ (α_ _ _ _).inv ≫
          (fMq).inv ▷ a₅i ≫ (α_ _ _ _).hom) ⊗≫ (η₂q).inv ▷ (eA ≫ a₅i) ⊗≫ 𝟙 _ := by
        rw [pentagonCellMirror_counit_eq_ee]
    _ = _ := by
        rw [pip_inv_eq_mirror, hπ, hη₂, hW]
        simp only [Iso.symm_hom]
        bicategory

/-- Mirror of `lpc_inv_eq'` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `lunitPentCellMirror⁻¹`: the unit of `a_{I⊗Y,A₁,A₂}` inserted, then `pentagonCellMirror` whiskered by `a_{I⊗Y,A₁,A₂}`. -/
private theorem lpc_inv_eq_mirror' :
    (lpc).inv =
      (𝟙 _ ⊗≫ a₂i ◁ (A₁i ◁ (η₄).hom) ⊗≫ (pentagonCellMirror A₂ A₁ Y Iu).hom ▷ a₄i ⊗≫ 𝟙 _ : a₂i ≫ A₁i ⟶ eA ≫ a₅i ≫ a₄i) := by
  simp only [lunitPentCellMirror, bicategoricalIsoComp, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc, Category.id_comp, Category.comp_id, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  bicategory

/-- Mirror of `piB_closed` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (H1, `B`-level) `π•` whiskered by `a_{I,Y,A₁⊗A₂}` and closed by its counit is `pentagonInvPairMirror⁻¹` (re-bracketed). -/
private theorem piB_closed :
    piB ▷ a₅ ≫ (α_ eA a₅i a₅).hom ≫ eA ◁ (ε₅).hom ≫ (ρ_ eA).hom =
      (α_ a₂i (A₁i ≫ a₄) a₅).hom ≫ a₂i ◁ (α_ A₁i a₄ a₅).hom ≫ (pip).inv :=
  pent_cancel a₂i A₁i a₄ a₄i η₄ ε₄ (assoc_left_triangle_mirror _ _ _) a₅ a₅i η₅ ε₅ (assoc_left_triangle_mirror _ _ _) eA _ _ pentagonCellMirror_hom_eq' _ lpc_inv_eq_mirror'

/-- Mirror of `piB_closed'` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (H1, `B`-level, re-bracketed for the lift): `π•` closed by the counit of `a_{I,Y,A₁⊗A₂}` is `pentagonInvPairMirror⁻¹`. -/
private theorem piB_closed' :
    a₂i ◁ (α_ A₁i a₄ a₅).inv ≫ (α_ a₂i (A₁i ≫ a₄) a₅).inv ≫ piB ▷ a₅ ≫ (α_ eA a₅i a₅).hom ≫ eA ◁ (ε₅).hom ≫ (ρ_ eA).hom =
      (pip).inv := by
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, Category.assoc, Category.assoc, Category.assoc, piB_closed]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]

/-- Mirror of `nuB_closed` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (H2, `B`-level) `ν•` whiskered by `a_{I,Y,I}` and closed by its counit is `k16Gen⁻¹` under `a_{I,Y,A₁⊗A₂}` closed by the
counit of `a_{I,Y,A₁⊗A₂}`: the modification axiom of `ε^a` at `(U_I, U_Y, E)` (`assocUnit_isModif`). -/
private theorem nuBMirror_closed :
    nuB ▷ aYI ≫ (α_ eI aYIi aYI).hom ≫ eI ◁ (εYI).hom ≫ (ρ_ eI).hom =
      (α_ a₅i eE aYI).hom ≫ a₅i ◁ (k16).inv ≫ (α_ a₅i a₅ eI).inv ≫ (ε₅).hom ▷ eI ≫ (λ_ eI).hom := by
  have h := (assocUnit_isModif E (𝟙 Y) (𝟙 (unitObj B))).symm.eq
  rw [idNat_hom, compNat_hom] at h
  have h' : eI ◁ (εYI).hom ≫ (ρ_ eI).hom = (α_ _ _ _).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).hom ▷ aYI ≫ (α_ _ _ _).hom ≫ a₅i ◁ (assocInvNat E (𝟙 Y) (𝟙 (unitObj B))).hom ≫ (α_ _ _ _).inv ≫ (ε₅).hom ▷ eI ≫ (λ_ eI).hom := by
    rw [← cancel_mono (λ_ eI).inv]
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.symm_hom, Iso.symm_inv] using h
  rw [h']
  simp only [k6Gen, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc, whiskerRightIso_hom, hom_inv_whiskerRight_assoc]
  bicat

/-- Mirror of `rhoB_eq` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `leftTwoUnitor I Y` is `varTgtFirst` of Stay's `ρ_{I,Y}` along the counit of `a_{I,Y,I}`, written out. -/
private theorem rhoBMirror_eq :
    (leftTwoUnitor Y (unitObj B)).inv =
      aYIi ◁ (rtuB).hom ≫ (α_ aYIi aYI rY).inv ≫ (εYI).hom ▷ rY ≫ (λ_ rY).hom := by
  have tri : assoc (unitObj B) Y (unitObj B) ◁ (assocCounit (unitObj B) Y (unitObj B)).inv ≫ (α_ _ _ _).inv ≫
      (assocUnit (unitObj B) Y (unitObj B)).inv ▷ assoc (unitObj B) Y (unitObj B) =
      (ρ_ (assoc (unitObj B) Y (unitObj B))).hom ≫ (λ_ (assoc (unitObj B) Y (unitObj B))).inv :=
    ((assocEquiv B).app (unitObj B, Y, unitObj B)).left_triangle_inv
  simp only [leftTwoUnitorAssocInv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
  symm
  calc _ = 𝟙 _ ⊗≫ assoc (unitObj B) Y (unitObj B) ◁ ((assocCounit (unitObj B) Y (unitObj B)).inv ▷ lunit (Y ⊗ unitObj B)) ⊗≫
        ((assoc (unitObj B) Y (unitObj B) ≫ assocInv (unitObj B) Y (unitObj B)) ◁ (leftTwoUnitor Y (unitObj B)).inv ≫
          (assocUnit (unitObj B) Y (unitObj B)).inv ▷ (lunit Y ⊗ₘ 𝟙 (unitObj B))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc (unitObj B) Y (unitObj B) ◁ ((assocCounit (unitObj B) Y (unitObj B)).inv ▷ lunit (Y ⊗ unitObj B)) ⊗≫
        ((assocUnit (unitObj B) Y (unitObj B)).inv ▷ (assoc (unitObj B) Y (unitObj B) ≫ lunit (Y ⊗ unitObj B)) ≫
          𝟙 _ ◁ (leftTwoUnitor Y (unitObj B)).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assoc (unitObj B) Y (unitObj B) ◁ (assocCounit (unitObj B) Y (unitObj B)).inv ≫ (α_ _ _ _).inv ≫
          (assocUnit (unitObj B) Y (unitObj B)).inv ▷ assoc (unitObj B) Y (unitObj B)) ▷ lunit (Y ⊗ unitObj B) ⊗≫
          (leftTwoUnitor Y (unitObj B)).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory


end EFBLevel

section EFSlot

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Mirror of `map₂_runitor_W` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗.map₂ (ρ_f, 𝟙)` in the slot `(−) ⊗ U_W`: the unitor constraint `map₂_right_unitor` of the pseudofunctor `tensorLeft W`
(`tensorLeft_mapComp_eq`, `tensorLeft_mapId`). -/
private theorem map₂_runitor_W_mirror {P Q : B} (f : P ⟶ Q) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom) =
      (tensorLeftComp W f (𝟙 Q)).inv ≫ (𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, Q)).hom ≫ (ρ_ (𝟙 W ⊗ₘ f)).hom := by
  have h := (tensorLeft W).map₂_right_unitor f
  simp only [tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, tensorLeft_map, Iso.symm_hom, Iso.symm_inv] at h
  exact h

/-- Mirror of `map₂_lunitor_W` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗.map₂ (λ_f, 𝟙)` in the slot `(−) ⊗ U_W`: `map₂_left_unitor` of `tensorLeft W`. -/
private theorem map₂_lunitor_W_mirror {P Q : B} (f : P ⟶ Q) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).hom) =
      (tensorLeftComp W (𝟙 P) f).inv ≫ ((tensorFun B).mapId (W, P)).hom ▷ (𝟙 W ⊗ₘ f) ≫ (λ_ (𝟙 W ⊗ₘ f)).hom := by
  have h := (tensorLeft W).map₂_left_unitor f
  simp only [tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, tensorLeft_map, Iso.symm_hom, Iso.symm_inv] at h
  exact h

/-- Mirror of `rhoW_eq` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (S1) `ρ•W` is `rtuLiftCellMirror⁻¹` under `a_{I,Y,I} ⊗ U_W`, closed by the slot counit of `a_{I,Y,I}`: the lift of `rhoBMirror_eq`. -/
private theorem rhoWMirror_eq :
    rhoW =
      ⟪aYIi⟫ ◁ (rtuLiftCellMirror Iu Y W).inv ≫ (α_ ⟪aYIi⟫ ⟪aYI⟫ ⟪rY⟫).inv ≫ (whiskerLeftEquivCounit W εYI).hom ▷ ⟪rY⟫ ≫ (λ_ ⟪rY⟫).hom := by
  rw [rhoBMirror_eq, map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_associator_inv, tensorLeft_map₂_whiskerRight_weak, map₂_lunitor_W_mirror]
  simp only [whiskerLeftEquivCounit, rtuLiftCellMirror, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_id, Category.id_comp]
  bicategory

/-- Mirror of `piW_closed` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (H1, slot) `π•W` whiskered by `a_{I,Y,A₁⊗A₂} ⊗ U_W` and closed by its slot counit is `pentLiftCellMirror⁻¹` (re-bracketed): the lift of
`piB_closed'` through the tensorators of `pentLiftCellMirror`. -/
private theorem piWMirror_closed :
    piW ▷ ⟪a₅⟫ ≫ (α_ ⟪eA⟫ ⟪a₅i⟫ ⟪a₅⟫).hom ≫ ⟪eA⟫ ◁ (whiskerLeftEquivCounit W ε₅).hom ≫ (ρ_ ⟪eA⟫).hom =
      (α_ ⟪a₂i⟫ (⟪A₁i⟫ ≫ ⟪a₄⟫) ⟪a₅⟫).hom ≫ ⟪a₂i⟫ ◁ (α_ ⟪A₁i⟫ ⟪a₄⟫ ⟪a₅⟫).hom ≫ (pentLiftCellMirror Iu Y A₁ A₂ W).inv := by
  calc _ = (α_ ⟪a₂i⟫ (⟪A₁i⟫ ≫ ⟪a₄⟫) ⟪a₅⟫).hom ≫ ⟪a₂i⟫ ◁ (α_ ⟪A₁i⟫ ⟪a₄⟫ ⟪a₅⟫).hom ≫ PRE ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (a₂i ◁ (α_ A₁i a₄ a₅).inv ≫ (α_ a₂i (A₁i ≫ a₄) a₅).inv ≫ piB ▷ a₅ ≫ (α_ eA a₅i a₅).hom ≫ eA ◁ (ε₅).hom ≫ (ρ_ eA).hom)) := by
        conv_rhs => rw [map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_associator_inv, tensorLeft_map₂_associator_inv, tensorLeft_map₂_associator, tensorLeft_map₂_whiskerRight_weak, map₂_runitor_W_mirror]
        simp only [tensorLeftComp₃, whiskerLeftEquivCounit, Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Category.comp_id, Iso.trans_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv]
        bicategory
    _ = (α_ ⟪a₂i⟫ (⟪A₁i⟫ ≫ ⟪a₄⟫) ⟪a₅⟫).hom ≫ ⟪a₂i⟫ ◁ (α_ ⟪A₁i⟫ ⟪a₄⟫ ⟪a₅⟫).hom ≫ PRE ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (pip).inv) := by
        rw [piB_closed']
    _ = _ := by
        simp only [pentLiftCellMirror, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- Mirror of `nuW_closed` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (H2, slot) `ν•W` whiskered by `a_{I,Y,I} ⊗ U_W` and closed by its slot counit is `k16LiftCellMirror⁻¹` under `a_{I,Y,A₁⊗A₂} ⊗ U_W`
closed by the slot counit of `a_{I,Y,A₁⊗A₂}`: the lift of `nuBMirror_closed`. -/
private theorem nuWMirror_closed :
    nuW ▷ ⟪aYI⟫ ≫ (α_ ⟪eI⟫ ⟪aYIi⟫ ⟪aYI⟫).hom ≫ ⟪eI⟫ ◁ (whiskerLeftEquivCounit W εYI).hom ≫ (ρ_ ⟪eI⟫).hom =
      (α_ ⟪a₅i⟫ ⟪eE⟫ ⟪aYI⟫).hom ≫ ⟪a₅i⟫ ◁ (k16LiftCellMirror Iu Y E W).inv ≫ (α_ ⟪a₅i⟫ ⟪a₅⟫ ⟪eI⟫).inv ≫ (whiskerLeftEquivCounit W ε₅).hom ▷ ⟪eI⟫ ≫ (λ_ ⟪eI⟫).hom := by
  calc _ = (tensorLeftComp W a₅i eE).hom ▷ ⟪aYI⟫ ≫ (tensorLeftComp W (a₅i ≫ eE) aYI).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (nuB ▷ aYI ≫ (α_ eI aYIi aYI).hom ≫ eI ◁ (εYI).hom ≫ (ρ_ eI).hom)) := by
        conv_rhs => rw [map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_associator, tensorLeft_map₂_whiskerLeft_weak, map₂_runitor_W_mirror]
        simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_id, Category.id_comp, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
        bicategory
    _ = (tensorLeftComp W a₅i eE).hom ▷ ⟪aYI⟫ ≫ (tensorLeftComp W (a₅i ≫ eE) aYI).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((α_ a₅i eE aYI).hom ≫ a₅i ◁ (k16).inv ≫ (α_ a₅i a₅ eI).inv ≫ (ε₅).hom ▷ eI ≫ (λ_ eI).hom)) := by
        rw [nuBMirror_closed]
    _ = _ := by
        conv_lhs => rw [map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, map₂_prod_id_comp_mirror, tensorLeft_map₂_associator, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_associator_inv, tensorLeft_map₂_whiskerRight_weak, map₂_lunitor_W_mirror]
        simp only [whiskerLeftEquivCounit, k16LiftCellMirror, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv, whiskerLeft_inv_hom, whiskerLeft_id, Category.id_comp]
        bicategory

end EFSlot
/-- Mirror of `slotConvCarried_unit_eq` (`SortBotLevelsCoevClosingUnit`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The `a`-forms of the slot cells compose to `σ`**: at the block `I ⊗ Y` in the slot `(−) ⊗ U_W`, the cells the three `L•`-letters leave
behind — `lunitPentCellMirror Y A₁ A₂` with the counit of `a_{I⊗Y,A₁,A₂}` (the `a`-pentagon `a_{I,Y⊗A₁,A₂} ⊙ (a_{I,Y,A₁} ⊗ U) ⊙ a_{I⊗Y,A₁,A₂} ≅
(U_I ⊗ a) ⊙ a_{I,Y,A₁⊗A₂}`), `E` carried through `a_{I,Y,−}` (`a ◁ tensorIdRight⁻¹ ≫ assocNat⁻¹`, (W1)'s slot cell), and
`leftTwoUnitor I Y`, each lifted by `tensorLeftComp(₃) ≫ ⊗.map₂ (− ×ₘ 𝟙) ≫ tensorLeftComp⁻¹` — compose to `slotConvCarriedMirror I E`
(`pentLiftCellMirror⁻¹`, `k16LiftCellMirror⁻¹`, `rtuLiftCellMirror⁻¹`: the lifts of `pentagonInvPairMirror⁻¹`, `k16Gen⁻¹`, `leftTwoUnitorAssocInv`).

**Plan.** (1) At the `B`-level (generic in the block `Bx`, here `Bx = I`): the three `a`-cells are the mates of the three `a`-cells along
`a_{Bx,Y,I} ⊣ a_{Bx,Y,I}` and `a_{Bx,Y,A₁⊗A₂} ⊣ a_{Bx,Y,A₁⊗A₂}`: `leftTwoUnitor = varTgtFirst (assocUnit) (leftTwoUnitorAssocInv)`
(`rfl`: `a ◁ ρ.hom ≫ α⁻¹ ≫ ε ▷ _ ≫ λ`); `a ◁ (tensorIdRight I Y E).inv ≫ (assocNat (𝟙 I) (𝟙 Y) E).inv` is `(k16Gen I Y E).inv` with the unit
of `a_{I,Y,I}` inserted and the counit of `a_{I,Y,A₁⊗A₂}` removed (`assocUnit_isModif (𝟙 I) (𝟙 Y) E`, or `assocInvNat_symm_eq_vmate`
(TransportTopJunction) read on `k16Gen = (assocInvNat 1 1 E).symm ≪≫ whiskerRightIso (tensorIdRight) _`); `lunitPentCellMirror Y A₁ A₂` is
`pentagonCellMirror I Y A₁ A₂` (= `varSrcLast (assocCounit) (… pentRev⁻¹ …)`, `Weak/Basic`) with the unit of `a_{I⊗Y,A₁,A₂}` removed
(its definition), and `pentagonInvPairMirror I Y A₁ A₂` is the same pentRev with the counit (`pentagonInvPairMirror`'s definition): after the
counit of `a_{I⊗Y,A₁,A₂}` in the statement's `π•` the two agree. The composite then equals `σ`'s composite once the unit/counit pairs of
`a_{I,Y,I}` and `a_{I,Y,A₁⊗A₂}` cancel: two triangle identities (`((assocEquiv B).app _).left_triangle_hom`/`right_triangle_hom`),
`whisker_exchange` to bring each pair together, `bicategory`. The pattern is SrcUnitCarry's `blockInterchange_runit_eq_general`
(`IsModif.varTgtFirst (assocUnit_isModif …)`), over the weak class.
(2) The lift of (1) into `(−) ⊗ U_W` as in `pext_closing_letter_R_mirror` (`map₂_prod_id_comp_mirror`, `tensorRight_map₂_whiskerLeft/Right_weak`,
`tensorLeft_map₂_associator(_inv)`, `tensorLeftComp₃` split), the `LiftCell`s unfolded (`rtuLiftCellMirror`, `k16LiftCellMirror`, `pentLiftCellMirror`,
`slotConvCarriedMirror_inv`-style `simp`), `bicategory`; alternatively prove (1) directly in the slot with `whiskerLeftEquivUnit/Counit` and
`whiskerLeftEquiv_left_triangle`. -/
theorem slotConvCarriedMirror_unit_eq :
    (𝟙 _ ⊗≫ (((tensorLeftComp₃ W (assoc A₂ (A₁ ⊗ Y) (unitObj B)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) (assocInv A₂ A₁ (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (𝟙 _ ⊗≫ (lunitPentCellMirror Y A₁ A₂).inv ▷ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⊗≫ ((assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B)) ◁ (assocUnit A₂ A₁ (Y ⊗ (unitObj B))).inv ⊗≫ 𝟙 _ : assoc A₂ (A₁ ⊗ Y) (unitObj B) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B)) ≫ assocInv A₂ A₁ (Y ⊗ (unitObj B)) ⟶ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (A₂ ⊗ A₁) Y (unitObj B))) ≫ (tensorLeftComp W (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B)) (assoc (A₂ ⊗ A₁) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B))) ▷ ((𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ◁ ((((tensorLeftComp W (assoc (A₂ ⊗ A₁) Y (unitObj B)) (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (assoc (A₂ ⊗ A₁) Y (unitObj B) ◁ (tensorIdRight E Y (unitObj B)).inv ≫ (assocNat E (𝟙 Y) (𝟙 (unitObj B))).inv)) ≫ (tensorLeftComp W ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) Y (unitObj B))).inv) : (𝟙 W ⊗ₘ assoc (A₂ ⊗ A₁) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ⟶ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B))) ▷ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B)))) ⊗≫ ((𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B)))) ◁ (((tensorLeftComp W (assoc (unitObj B) Y (unitObj B)) (lunit (Y ⊗ (unitObj B)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (leftTwoUnitor Y (unitObj B)).inv)) : (𝟙 W ⊗ₘ assoc (unitObj B) Y (unitObj B)) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) ⊗≫ 𝟙 _ : (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (unitObj B))) ≫ (𝟙 W ⊗ₘ assocInv A₂ A₁ (Y ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 (Y ⊗ (unitObj B)))) ≫ (𝟙 W ⊗ₘ lunit (Y ⊗ (unitObj B))) ⟶ (𝟙 W ⊗ₘ (assocInv A₂ A₁ Y ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ ((E ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 W ⊗ₘ (lunit Y ⊗ₘ 𝟙 (unitObj B)))) =
      (slotConvCarriedMirror (unitObj B) E).hom := by
  rw [rhoWMirror_eq]
  have key :=
      slot_cancel (⟪a₂i⟫ ≫ ⟪A₁i⟫ ≫ ⟪a₄⟫) ⟪a₅⟫ ⟪a₅i⟫ (whiskerLeftEquivCounit W ε₅) ⟪eA⟫ ⟪eE⟫ ⟪eI⟫ ⟪aYI⟫ ⟪aYIi⟫ (whiskerLeftEquivCounit W εYI) ⟪rIY⟫ ⟪rY⟫ piW nuW _ (k16LiftCellMirror Iu Y E W).inv (rtuLiftCellMirror Iu Y W).inv piWMirror_closed (nuWMirror_closed E)
  have key' :=
      congrArg (fun z => (⟪a₂i⟫ ◁ (α_ ⟪A₁i⟫ ⟪a₄⟫ (⟪eE⟫ ≫ ⟪rIY⟫)).inv ≫ (α_ ⟪a₂i⟫ (⟪A₁i⟫ ≫ ⟪a₄⟫) (⟪eE⟫ ≫ ⟪rIY⟫)).inv) ≫ z) key
  dsimp only at key'
  refine Eq.trans ?_ (Eq.trans key' ?_)
  ·  bicategory
  · simp only [slotConvCarriedMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp, Category.comp_id, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_inv]
    bicategory


end SigmaUnit

end Cattrace.MonoidalBicategory
