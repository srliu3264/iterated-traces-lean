import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.Cells
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalLetters
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalHex
import Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalFramesAbstract
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The mirror route of the source pass is natural in the second source, from its four blocks

One theorem, proved, no `sorry` (proved by SHEAF G2 hand fc for G4, 2026-12-02):

`sourcePassMirrorNatural_of_blocks (hB : SourcePassBackNatural R' A c') (hS : SourcePassSourceCellsNatural c c')
  (hA : SourcePassAbsorbNatural c c') : SourcePassMirrorNatural c c'`.

`SourcePassMirrorNatural c c'` is the proposition of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.Reduction`,
unchanged: the mirror route `sourcePassMirror c c'` of the source pass equals the frame `sourcePassFrameP₁ c c'`, the mirror route at
`(c, 𝟙 I)` whiskered by the box `(c' ⊗ U_A) ⊗ U_{R'}`, and the frame `sourcePassFrameQ₁ c c'` inverted. The three hypotheses are the
block statements of `Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalLetters`; the fourth block, the three
hexagon cells, is the theorem `sourcePassHex_isModif` (`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalHex`)
at `(𝟙 R', 𝟙 A, c')`.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, the class of the statement module.

**Proof.** The modification axiom `IsModif` (`Cattrace.Bicategory.ComponentModification`) of the route along `c'`, between the
squares "left unitor, then `sourcePassFrameP₁ c c'`" and "left unitor, then `sourcePassFrameQ₁ c c'`", is glued from the four blocks by
`IsModif.bicategoricalIsoComp`, each block whiskered by the squares of the letters beside it (`IsModif.whiskerLeft`,
`IsModif.whiskerRight`). Of the five joints the three inner ones are re-bracketings of pasted squares (the tactic `bicategory`). The
first joint compares the frame `sourcePassFrameP₁` with the pasted square of the source word: the identity letter is inserted before
or after the slide of `c'` — one interchange (`SourcePassMirrorNaturalAbstract.frameP_abs`). The last joint compares the pasted square
of the target word with the frame `sourcePassFrameQ₁`: `whiskerNatLeft_braidNat_id_id_weak c' R' A`
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c`) — the square of `U ⊗ b_{R',A}` at `c'`, built from the
pseudonaturality cell of the braiding at two identities, is the inverse interchange of `c'` with `b_{R',A}` between two unit
constraints `tensorIdRight` — and one inverse pair (`SourcePassMirrorNaturalAbstract.frameQ_abs`; both abstract lemmas:
`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNaturalFramesAbstract`). Finally the left unitor is removed on
both sides (`leftUnitor_naturality`) and the frame `sourcePassFrameQ₁` is carried to the other side.

**Source.** No document states it; it is the assembly of the proof of `sourcePassMirrorNatural`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePass.MirrorNatural`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R' A Z : B}
  (c : unitObj B ⟶ R' ⊗ A) (c' : unitObj B ⟶ Z)

/-- The mirror route is natural in the second source, from its four blocks. -/
theorem sourcePassMirrorNatural_of_blocks (hB : SourcePassBackNatural R' A c') (hS : SourcePassSourceCellsNatural c c')
    (hA : SourcePassAbsorbNatural c c') : SourcePassMirrorNatural c c' := by
  unfold SourcePassBackNatural at hB
  unfold SourcePassSourceCellsNatural at hS
  unfold SourcePassAbsorbNatural at hA
  -- the modification axiom of the route between the two frames
  have key : IsModif (λ_ (sourcePassP c c') ≪≫ sourcePassFrameP₁ c c') (λ_ (sourcePassQ c c') ≪≫ sourcePassFrameQ₁ c c')
      (sourcePassMirror c c').hom (sourcePassMirror c (𝟙 (unitObj B))).hom := by
    unfold sourcePassMirror
    refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
      -- the first block, `sourcePassBack`
      ((hB.whiskerRight (whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R'))).whiskerLeft (idNat c).symm) ?_
      (IsModif.bicategoricalIsoComp
      -- the source cells, `sourcePassSourceCells`
      (hS.whiskerRight (compNat (braidNat (𝟙 R') (𝟙 A ⊗ₘ c')) (whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')))) ?_
      (IsModif.bicategoricalIsoComp
      -- the three hexagon cells, `sourcePassHex`
      ((sourcePassHex_isModif (𝟙 R') (𝟙 A) c').whiskerLeft (sourcePassNatSqPre c c')) ?_
      (IsModif.bicategoricalIsoComp
      -- the absorption block, `sourcePassAbsorb`
      (hA.whiskerRight (compNat (whiskerNatLeft c' (braidNat (𝟙 R') (𝟙 A))) (assocInvNat c' (𝟙 A) (𝟙 R')))) ?_
      (IsModif.id _)))))
    · -- the `P`-frame: one interchange
      unfold IsModif
      have e := SourcePassMirrorNaturalAbstract.frameP_abs (pre := c ≫ braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R'))
        (sourcePassIdLetter R' A).inv (whiskerNatRight (braidNat (𝟙 A) c') (𝟙 R')).hom
      have e' := congrArg (fun θ =>
        𝟙 (𝟙 (unitObj B) ≫ sourcePassP c c') ⊗≫ θ ⊗≫
          𝟙 ((c ≫ ((braid R' A ≫ (runitInv A ⊗ₘ 𝟙 R') ≫ ((𝟙 A ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R')) ≫
            (braid A (unitObj B) ⊗ₘ 𝟙 R'))) ≫ sourcePassBox R' A c')) e
      beta_reduce at e'
      simp only [compNat_hom, sourcePassFrameP₁, sourcePassNatSqBack, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
        Iso.symm_hom, idNat_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
      refine Eq.trans ?_ (e'.trans ?_) <;> bicategory
    · unfold IsModif
      simp only [compNat_hom, Iso.symm_hom, idNat_inv]
      bicategory
    · unfold IsModif
      simp only [compNat_hom]
      bicategory
    · unfold IsModif
      simp only [compNat_hom]
      bicategory
    · -- the `Q`-frame: the square of `U ⊗ b` at identities, one inverse pair
      unfold IsModif
      have e := SourcePassMirrorNaturalAbstract.frameQ_abs (r := runitInv (unitObj B))
        (unitBlockMerge c' c).inv (blockInterchange c' (braid R' A)).inv
        (tensorIdRight c' R' A) (tensorIdRight c' A R') (whiskerNatLeft c' (braidNat (𝟙 R') (𝟙 A)))
        (assocInvNat c' (𝟙 A) (𝟙 R'))
        (by
          rw [whiskerNatLeft_braidNat_id_id_weak c' R' A]
          bicategory)
      have e' := congrArg (fun θ =>
        𝟙 (𝟙 (unitObj B) ≫ ((runitInv (unitObj B) ≫ (c' ⊗ₘ c)) ≫ ((𝟙 Z ⊗ₘ braid R' A) ≫ assocInv Z A R'))) ⊗≫ θ ⊗≫
          𝟙 (sourcePassQ c (𝟙 (unitObj B)) ≫ sourcePassBox R' A c')) e
      beta_reduce at e'
      simp only [compNat_hom, sourcePassFrameQ₁, sourcePassNatSqAbsorb, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
        Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      refine Eq.trans ?_ (e'.symm.trans ?_) <;> bicategory
  -- the unitor removed
  unfold SourcePassMirrorNatural
  unfold IsModif at key
  simp only [Iso.trans_hom] at key
  rw [← Category.assoc, leftUnitor_naturality] at key
  simp only [Category.assoc] at key
  have key' := (cancel_epi (λ_ (sourcePassP c c')).hom).mp key
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [← Category.assoc, ← key', Category.assoc, Iso.hom_inv_id, Category.comp_id]

end BraidedMonoidalBicategory

end Cattrace
