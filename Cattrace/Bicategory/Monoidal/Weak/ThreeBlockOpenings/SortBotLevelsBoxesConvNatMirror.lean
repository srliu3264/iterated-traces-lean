import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesConvNat6Mirror

/-!
# MIRROR — The Boxes identity (H-C), part 7: the slot conversion is natural in the carried block (packaged)

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of rj's
`SortBotLevelsBoxesConvNat` (996fc245), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; a stage of `convSlotGenMirror_cube` (the naturality of the slot conversion in the carried block)).
The Lean text is authoritative; the paragraph below is rj's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj). (C1) `convSlotGenMirror_cube` with the conversion and the carried
closing's passage as single cells: `convSlotGen_cube_cells` with the cells folded back (`convSlotGen`, `slotToCarriedGenMirror`,
`prefixRegroupNoFMirror`, `closingPass` and the four packaged cells unfolded on both sides).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx Bx' : B} (u : Bx ⟶ Bx')
variable (P S S' R' : B) (eS : S ⊗ S' ⟶ unitObj B)

set_option maxHeartbeats 3200000 in
/-- Mirror of `convSlotGen_cube` (`SortBotLevelsBoxesConvNat`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(C1) The slot conversion is natural in the carried block**: `convSlotGenMirror eS Bx R'`, then `u` passing the carried closing
(`closingPassMirror`), `a_{Bx,P,S'} ⊗ U_{Bz}` (`k16Gen` lifted) and `a_{Bx,By,Bz}` (`k16Gen`), equals `u` passing `a_{Bx,P,R'}` (`k16Gen`) and the
two slot letters (`blockInterchange`), then `convSlotGenMirror eS Bx' R'`. -/
theorem convSlotGenMirror_cube :
    𝟙 ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Bx) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ assoc R' P Bx ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ u))) ⊗≫ (convSlotGenMirror eS Bx R').hom ▷ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ u)) ⊗≫ assoc (R' ⊗ S) (S' ⊗ P) Bx ◁ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P Bx) ◁ (closingPassMirror eS (𝟙 P ⊗ₘ u) R').hom) ⊗≫ assoc (R' ⊗ S) (S' ⊗ P) Bx ◁ ((leftStrandLift (k16Gen S' P u) (R' ⊗ S)).hom ▷ (carriedCloseGenMirror eS (P ⊗ Bx') R')) ⊗≫ (k16Gen (R' ⊗ S) (S' ⊗ P) u).hom ▷ ((𝟙 (R' ⊗ S) ⊗ₘ assoc S' P Bx') ≫ carriedCloseGenMirror eS (P ⊗ Bx') R') ⊗≫ 𝟙 ((𝟙 ((R' ⊗ S) ⊗ (S' ⊗ P)) ⊗ₘ u) ≫ assoc (R' ⊗ S) (S' ⊗ P) Bx' ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P Bx') ≫ carriedCloseGenMirror eS (P ⊗ Bx') R') =
      𝟙 ((assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Bx) ≫ ((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ≫ assoc R' P Bx ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ u))) ⊗≫
      (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Bx) ◁ (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx) ◁ (k16Gen R' P u).hom) ⊗≫
      (assoc R' S (S' ⊗ P) ⊗ₘ 𝟙 Bx) ◁ ((blockInterchange (𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) u).inv ▷ (assoc R' P Bx')) ⊗≫
      (blockInterchange (assoc R' S (S' ⊗ P)) u).inv ▷ (((𝟙 R' ⊗ₘ blockCloseMirrorGen eS P) ⊗ₘ 𝟙 Bx') ≫ assoc R' P Bx') ⊗≫
      (𝟙 ((R' ⊗ S) ⊗ (S' ⊗ P)) ⊗ₘ u) ◁ (convSlotGenMirror eS Bx' R').hom ⊗≫
      𝟙 ((𝟙 ((R' ⊗ S) ⊗ (S' ⊗ P)) ⊗ₘ u) ≫ assoc (R' ⊗ S) (S' ⊗ P) Bx' ≫ (𝟙 (R' ⊗ S) ⊗ₘ assoc S' P Bx') ≫ carriedCloseGenMirror eS (P ⊗ Bx') R') := by
  have h := convSlotGenMirror_cube_cells (u := u) (P := P) (S := S) (S' := S') (R' := R') (eS := eS)
  simp only [pentLiftCellMirror, k16LiftCellMirror, rtuLiftCellMirror, auLiftCellMirror, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, whiskerLeftIso_hom] at h
  simp only [convSlotGenMirror, slotToCarriedGenMirror, prefixRegroupNoFMirror, closingPassMirror, closePass3Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ (Eq.trans h ?_) <;> (try simp only [k9MirrorGen_eq_lift, k10MirrorGen_eq_lift]) <;> bicategory

end Cattrace.MonoidalBicategory
