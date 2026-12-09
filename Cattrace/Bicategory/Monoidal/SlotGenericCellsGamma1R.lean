import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Mathlib.CategoryTheory.Whiskering

/-!
# Slot-generic cells for the right pair-form slot family of `γ₁`: the two bricks the left module does not provide

DAG node `lem_slot_family_gamma1_natural_right` (G4): the slot of `gamma1SlotR d M N P Z` (`Cattrace.Paper.ThreeFoldTwistingGamma1SlotR`)
is the pair slot `Z : A ⊗ A* ⟶ A ⊗ A*` on `(mA, c1A*)`, bare throughout (no conjugation, no fusion into a sink: the content functor is
`𝟭`). Its program's steps on the slot are the toolkit's (`srcBottomPast S Z`, `slotTopInsert Z S`, `slotPast Z G`, `slotAcrossCrossW`),
the functor-general `srcBottomPast`/`sinkBottomPast` in the passed event and `blockInterchange` in the second block
(`SlotGenericCellsGamma1`, `SlotGenericCellsGamma2`), and one move of its own: the syllepsis pair `⟦ccA* ▷ (mA c1A*)⟧ ⊙ ⟦(mA c1A*) ▷ ccA*⟧`
inserted after the slot (`g1rAStep36`, the brick `slotSylPair` of the set's `Bricks` part under `tlComp₁₃`), one factor rewritten into
three with the slot staying first. This module adds the natural isos the left module does not provide (or not yet):

* `insertCancelPairNat F e` — `Iso.refl _ ≪⊗≫ whiskerLeftIso (F Z) e.symm ≪⊗≫ Iso.refl _ : F Z ≅ F Z ≫ v ≫ w` for a cancelling pair
  `e : v ≫ w ≅ 𝟙`, natural in the slot (the inserted pair is constant; the generic rule for `whiskerLeftIso u (const)` cannot type the
  constant piece, since the neighbours fix only its component);
* `srcBottomPastNatG S K` — `srcBottomPast S (K Z)` natural in the passed event (step A11; the left module's `srcBottomPastNatK`, copied
  so that the right set does not wait for it);
* `tlComp₁₃NatS_SCC W h` — the wrapper `tlComp₁₃ W` (one factor into three, `S → S, C, C`) on a natural iso, with the private
  `tensorLeftComp₃` natural in its first factor.

Conventions as in `SlotGenericCells`: `B` a bicategory, `{X Y : B}` the slot type implicit; the trees of the words are `constF`,
`compPairF`, `tensorLF`, `tensorRF`, `slotBlockF`, `𝟭`; every component is the generated brick by definition (`rfl`).

IN-PLACE GENERALIZATION to `[MonoidalBicategoryWeak B]` (row 5 of coord/changes/slot_kits_inplace.md; candidate by G4 hand PL/PR, 2026-11-17T20:20:34Z): the library text (md5 13313bc4) with the one binder line changed (l. 35); no other change (0 cast tokens; the right Nat kit of `gen_gamma1_slotR_nat.py`).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Gamma1R
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y : B}

local notation "cc" u => constF X Y u

/-- `srcBottomPast S (K Z)` as a natural iso in the passed event, for a content functor `K : … ⥤ (R ⟶ R')`
(`srcBottomPast_natural_right`); the right program's step A11 (`E*_8` past the slot under `𝟙 A*`). The left module states the same
cell as `srcBottomPastNatK`; this copy keeps the right set independent of its landing. -/
def srcBottomPastNatG {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (K : (X ⟶ Y) ⥤ (R ⟶ R')) :
    compPairF K (cc (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R')) ≅
      compPairF (cc (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R)) ((K ⋙ tensorLF (𝟙 z₂) R R') ⋙ tensorLF (𝟙 z₁) _ _) :=
  NatIso.ofComponents (fun Z => srcBottomPast S (K.obj Z)) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorLF_obj, tensorLF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      using srcBottomPast_natural_right S (K.map π))

/-- `tensorLeftComp₃ W (K Z) y z`, natural in the first factor, the two constants apart (the words' bracketing). Private: the left
module states the same cell as `tensorLeftComp₃NatFirstSplit`. -/
private def tensorLeftComp₃NatFirstSplitR (W : B) {a b c d : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) (y : b ⟶ c) (z : c ⟶ d) :
    compPairF (K ⋙ tensorLF (𝟙 W) a b) (compPairF (cc (𝟙 W ⊗ₘ y)) (cc (𝟙 W ⊗ₘ z))) ≅
      compPairF K (compPairF (cc y) (cc z)) ⋙ tensorLF (𝟙 W) a d :=
  NatIso.ofComponents (fun Z => tensorLeftComp₃ W (K.obj Z) y z) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, tensorLeftComp₃, Iso.trans_hom,
      whiskerLeftIso_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.assoc]
    rw [← whisker_exchange_assoc, DualPair.tensorLeftComp_natural_left])

/-- `tlComp₁₃ W` on a natural iso of one factor to three, the slot in the first factor of the result (`S → S, C, C`); its component at
`Z` is `tlComp₁₃ W (h.app Z)`. -/
def tlComp₁₃NatS_SCC (W : B) {a b c d : B} {F : (X ⟶ Y) ⥤ (a ⟶ d)} {F' : (X ⟶ Y) ⥤ (a ⟶ b)} {y : b ⟶ c} {z : c ⟶ d}
    (h : F ≅ compPairF F' (compPairF (cc y) (cc z))) :
    F ⋙ tensorLF (𝟙 W) a d ≅ compPairF (F' ⋙ tensorLF (𝟙 W) a b) (compPairF (cc (𝟙 W ⊗ₘ y)) (cc (𝟙 W ⊗ₘ z))) :=
  Functor.isoWhiskerRight h (tensorLF (𝟙 W) a d) ≪≫ (tensorLeftComp₃NatFirstSplitR W F' y z).symm

example (W : B) {a b c d : B} {F : (X ⟶ Y) ⥤ (a ⟶ d)} {F' : (X ⟶ Y) ⥤ (a ⟶ b)} {y : b ⟶ c} {z : c ⟶ d}
    (h : F ≅ compPairF F' (compPairF (cc y) (cc z))) (Z : X ⟶ Y) :
    (tlComp₁₃NatS_SCC W h).app Z = tlComp₁₃ W (h.app Z) := rfl

/-- A cancelling pair `e : v ≫ w ≅ 𝟙 b` inserted after the slot factor `F Z : a ⟶ b`: `F Z ≅ F Z ≫ v ≫ w` by
`Iso.refl _ ≪⊗≫ whiskerLeftIso (F Z) e.symm ≪⊗≫ Iso.refl _` (the right unitor's glue on the left), natural in the slot. -/
def insertCancelPairNat {a b : B} (F : (X ⟶ Y) ⥤ (a ⟶ b)) {c : B} {v : b ⟶ c} {w : c ⟶ b} (e : v ≫ w ≅ 𝟙 b) :
    F ≅ compPairF F (compPairF (cc v) (cc w)) :=
  NatIso.ofComponents (fun Z => Iso.refl _ ≪⊗≫ whiskerLeftIso (F.obj Z) e.symm ≪⊗≫ Iso.refl _) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
      bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.right'_iso, Category.assoc]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    bicategory)

example {a b : B} (F : (X ⟶ Y) ⥤ (a ⟶ b)) {c : B} {v : b ⟶ c} {w : c ⟶ b} (e : v ≫ w ≅ 𝟙 b) (Z : X ⟶ Y) :
    (insertCancelPairNat F e).app Z = (Iso.refl _ ≪⊗≫ whiskerLeftIso (F.obj Z) e.symm ≪⊗≫ Iso.refl _) := rfl

end Gamma1R

end Cattrace.MonoidalBicategory
