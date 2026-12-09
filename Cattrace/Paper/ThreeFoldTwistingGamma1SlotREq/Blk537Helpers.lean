import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.EqStepsRA21p8
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStrandNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxAcrossCross
import Cattrace.Bicategory.Monoidal.SlotUnitForms.WalkNormal
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry

import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNat2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.CrossOverLetters
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNested
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNestedBrick
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkUnitCarryInv
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiAssembly
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStretch
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpWalk
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.AcrossSq
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TopSinkPassNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.OpenBlock
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor

/-!
# The block `g1eRASq21Blk537` (right side A, EqStepsRA21p8:212): the two bricks of its Step D

STATEMENT FILE (G3). The block's goal after the opening (`lean/.sandbox/G3/sideRA/Test21Blk.lean`, probe of 17:00Z;
the factor listing in the G3 lead's notes) reads, at the inner level (the five common strands `A d* A d* A` stripped):
LHS `[A: jumpOverTop d* Eb @d2][B: (sinkBottomPast d.ev Cre₀).symm @d1][C: (blockInterchange M Cre₀).symm @d0]
[D: (sinkAcrossZ₀' d.ev d* d* A).symm @d2][E: unmergeT @d2][F: M across β3core @d1][G: M ⊗ 𝟙 d* across β2 @d2]`,
RHS `[A': srcBottomPast Eb E6₀ @d1][B': srcBottomPast Eb (𝟙 d* ⊗ M ⊗ 𝟙 d*) @d0][C',D',E': the three jumps @d0]
[F': merge @d1]`. Here `Eb = d.evDual : I → d* ⊗ A`, `Cre₀ = runitInv d* ≫ (𝟙 d* ⊗ Eb)` (the pair created under a strand),
`E6₀ = assocInv d* A d* ≫ (d.ev ⊗ 𝟙 d*) ≫ lunit d*` (the sink on two strands), `Ins₃ = srcIns (d* ⊗ (A ⊗ d*)) Eb`,
`Ins₁ = srcIns d* Eb`. The block is the commutation of the two movers `M` and `E6₀` with the rewrite
`Ins₃ ≅ Cre_in ≫ β3core_in ≫ β2_in` of the insertion letter (the three jumps and the merge, `g1eRASq21Blk537Jump`):
* `g1eRASq21Blk537_boxJump` (a450e): the box `M` passes the unsplit insertion (B') as it passes the three letters
  (C, F, G) — a modification along the jump rewrite on both ends;
* `g1eRASq21Blk537_sinkJump` (the sink brick, G3 / a third hand): the sink `E6₀` passes the unsplit insertion (A') as
  it passes the created pair (B) and then crosses the block crossing (the brick D) — a modification from the jump over
  the block before the sink to `jumpOverTop` after it.
The assembly (G3) moves B' and A' through the rewrite with these two statements (`IsModif.toH`, WalkNormal's
`swap_rest_of_inv`/`split_rest_of_inv`, far commutation of C past D, E), as in the bodies of 28Blk445 and 34Blk363.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
noncomputable section

/-- The two-crossing word of the merge, with the box's strand as the hole (G4's `C511Aux1` first word, `A` ↦ hole). -/
def blk21W1h (d : TwoDualizableData A) : Word (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))))) :=
  (Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (Word.comp (Word.braid (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (some d.dual))))) (Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (some d.dual)))) (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Obj.atom (some d.dual))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))))))))

/-- The hexagon-form word of the merge (G4's `C511Aux1` second word, `A` ↦ hole). -/
def blk21W2h (d : TwoDualizableData A) : Word (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))))) :=
  (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.comp (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (Word.braid (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (some d.dual))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Obj.atom (some d.dual))) (Word.assoc (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.atom (none : Option B)) (Obj.atom (some d.dual))))))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))))))

example (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rebr ((blk21W1h d).fill A) ((blk21W2h d).fill A) = d.g1eRASq21C511Aux1 M N P := rfl

example (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Word.transport M (Word.comp (Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some d.dual)))))) = d.g1eRASq21C526Aux1 M N P := rfl

set_option maxHeartbeats 1000000 in
theorem blk21_merge_isModif (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsModif (Word.transport M (blk21W1h d)) (d.g1eRASq21C526Aux1 M N P)
      (d.g1eRASq21C511Aux1 M N P ≪≫ whiskerLeftIso (assocInv A d.dual (d.dual ⊗ A)) (whiskerRightIso ((hexSVar₁ A d.dual (d.dual ⊗ A)).symm) (assoc d.dual A (A ⊗ d.dual)))).hom
      (d.g1eRASq21C511Aux1 M N P ≪≫ whiskerLeftIso (assocInv A d.dual (d.dual ⊗ A)) (whiskerRightIso ((hexSVar₁ A d.dual (d.dual ⊗ A)).symm) (assoc d.dual A (A ⊗ d.dual)))).hom := by
  have h₁ : IsModif (Word.transport M (blk21W1h d)) (Word.transport M (blk21W2h d))
      (d.g1eRASq21C511Aux1 M N P).hom (d.g1eRASq21C511Aux1 M N P).hom :=
    rebr_transport M (blk21W1h d) (blk21W2h d) rfl rfl
  have h₂ := hexSVar₁_isModif M (𝟙 d.dual) (𝟙 d.dual ⊗ₘ 𝟙 A)
  have h₃ := (IsModif.compNat_right (assocInvNat M (𝟙 d.dual) (𝟙 d.dual ⊗ₘ 𝟙 A))
    (IsModif.compNat_left (IsModif.symm_iso h₂) (assocNat (𝟙 d.dual) (𝟙 A) (M ⊗ₘ 𝟙 d.dual))))
  exact IsModif.trans' h₁ h₃

/-- **Lemma (5)**: the crossing's naturality in the tail (JumpOverNat's `crossOver_natural`, slotKappa forms) is G4's
bookkeeping cell `g1eRASq21C532Aux1` (`Word.transport (M ⊗ₘ 𝟙 d*)`, strand-wise identity movers). -/
theorem crossOver_natural_eq_g1eRASq21C532Aux1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    crossOver_natural d.dual (M ⊗ₘ 𝟙 d.dual) = d.g1eRASq21C532Aux1 M N P := by
  rw [crossOver_natural_eq_letters]; rfl

/-- The `β3core` factor's naturality in `M`, G4's two cells against the `Word.transport` of the merge's first word. -/
theorem blk21_beta3_eq (d : TwoDualizableData A) (M : A ⟶ A) :
    compNat (blockInterchange M (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)).symm
        (crossOver_strandNat (z₁ := d.dual) (z₂ := A) M d.dual) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M)
          (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))) _ ≪≫
        Word.transport M (blk21W1h d) := by
  rw [blockInterchange_braidAssoc_symm_eq_letters, crossOver_strandNat_eq_letters, compNat_conj_step]
  rfl

/-- **The jump of `Eb` over the block `d* A d*`** as G4's walk writes it on the insertion letter (inner level): the three
jumps `C' = jumpOverStrand d* (A ⊗ d*) Eb`, `D' = U_{d*} ⊗ jumpOverStrand A d* Eb`, `E' = U_{d*} ⊗ U_A ⊗ jumpOverTop d* Eb`
(each a 1→2 split of the current insertion letter) and the merge `F'` of the last two crossings into `β3core`
(`g1eRASq21C511Aux1`, a `rebr`, with `hexSVar₁ A d* (d* ⊗ A)`), with the associators that put the three letters in the
order `Cre_in ≫ (β3core_in ≫ β2_in)`. The target letters are those of the walk after `F'` (the goal's factors 10-13 of the
right side): `Cre_in = U_{d*} ⊗ U_A ⊗ Cre₀`, `β3core_in = U_{d*} ⊗ β3coreA`, `β2_in = crossOver d* A d* (A ⊗ d*)`. -/
def g1eRASq21Blk537Jump (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (lunitInv (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≅
      (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))) ≫ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A) ≫ braid (A ⊗ d.dual) (d.dual ⊗ A) ≫ assoc d.dual A (A ⊗ d.dual))) ≫ ((𝟙 d.dual ⊗ₘ assocInv d.dual A (A ⊗ d.dual)) ≫ assocInv d.dual (d.dual ⊗ A) (A ⊗ d.dual) ≫ (braid d.dual (d.dual ⊗ A) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc (d.dual ⊗ A) d.dual (A ⊗ d.dual) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual)))) :=
  jumpOverStrand d.dual (A ⊗ d.dual) d.evDual ≪≫
    whiskerRightIso (tlComp₁₂ d.dual (jumpOverStrand A d.dual d.evDual)) _ ≪≫
    whiskerRightIso (whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual))) _) _ ≪≫
    whiskerRightIso (α_ _ _ _) _ ≪≫
    whiskerRightIso (whiskerLeftIso _ (tlComp₂₁ d.dual ((d.g1eRASq21C511Aux1 M N P) ≪≫ whiskerLeftIso (assocInv A d.dual (d.dual ⊗ A)) (whiskerRightIso ((hexSVar₁ A d.dual (d.dual ⊗ A)).symm) (assoc d.dual A (A ⊗ d.dual)))))) _ ≪≫
    α_ _ _ _

set_option maxHeartbeats 1000000 in
/-- **The box passes the insertion as it passes its three letters** (a450e). Along the jump rewrite
`g1eRASq21Blk537Jump` on both ends (the box is an endomorphism, so the letters are the same before and after it), the
square `srcBottomPast Eb (U_{d*} ⊗ M ⊗ U_{d*})` (B') is a modification to the pasting of `U_{d*} ⊗ (blockInterchange M
Cre₀).symm` (C, the box passes the created pair), `(U_{d*} ⊗ (C526's core)).symm` (F, `Word.transport M` across `β3coreA`
with G4's merge of the strand identities) and `g1eRASq21C532Aux1` (G, `Word.transport (M ⊗ 𝟙 d*)` across `β2`, the hole at
the tail). Proof route: `IsModif` is `x ◁ θ ≫ n'.hom = n.hom ≫ θ' ▷ y`; unfold the jump rewrite into its five factors and
pass `M` through each: `jumpOverStrand_isModif d.dual (M ⊗ₘ 𝟙 d.dual)` (JumpOverNat, the box on the stacked strand `A ⊗ d*`
of the first jump), `jumpOverStrand_strand_isModif`-type naturality for the second jump (the box on the jumped strand `A`;
statement to be frozen by G3 — or avoid it by `Word.transport`: `d.g1eRASq21C526Aux1` is `Word.transport M` of the word
`β3coreA` with the hole at its first strand, and `Word.transport_comp`/`rebr_transport` (Words.lean) split it along the merge
`hexSVar₁` into the transports across the two single crossings, `hexSVar₁_isModif` (Hex25Unit) giving the merge's
naturality), the far commutation of `M` with `jumpOverTop d* Eb` (the box is on a strand above `d*`: `IsModif.whiskerLeft`
of `tlComp_lift`), `blockInterchange_eq_postNat`/`srcBottomPast_eq_compNat` for the interchange forms, and the
`IsModif` calculus (`compNatPaste`, `congr_sq`, `toH`/`toH'`). Close by `rfl` against G4's constants (their bodies are
`Word.transport`/`rebr` of explicit words; use `kernel_rfl` (TwoHoleTransport) if the elaborator's check is slow). -/
theorem g1eRASq21Blk537_boxJump (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsModif (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))
      (compNat (tlComp₂₂ d.dual (blockInterchange M (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm)
        (compNat (tlComp₂₂ d.dual ((d.g1eRASq21C526Aux1 M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual)))))).symm (d.g1eRASq21C532Aux1 M N P)))
      (g1eRASq21Blk537Jump d M N P).hom (g1eRASq21Blk537Jump d M N P).hom := by
  -- the five jump factors
  have h₁ : IsModif (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))
      (compNat (tlComp₂₂ d.dual (srcBottomPast d.evDual (M ⊗ₘ 𝟙 d.dual))) (d.g1eRASq21C532Aux1 M N P))
      (jumpOverStrand d.dual (A ⊗ d.dual) d.evDual).hom (jumpOverStrand d.dual (A ⊗ d.dual) d.evDual).hom := by
    have h := jumpOverStrand_isModif (S := d.evDual) d.dual (M ⊗ₘ 𝟙 d.dual)
    rw [crossOver_natural_eq_g1eRASq21C532Aux1] at h
    exact h
  have h₂ := IsModif.tlComp₁₂ d.dual (jumpOverStrand_strand_isModif (S := d.evDual) M d.dual)
  have h₃ := IsModif.tlComp₁₂ d.dual (blockInterchange_symm_split_isModif M (jumpOverTop d.dual d.evDual))
  have h₄ := IsModif.compNat_reassoc (tlComp₂₂ d.dual (blockInterchange M (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm)
    (tlComp₂₂ d.dual (blockInterchange M (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)).symm)
    (tlComp₂₂ d.dual (crossOver_strandNat (z₁ := d.dual) (z₂ := A) M d.dual))
  -- the merge
  have h₅a := tlComp₂₂_compNat_isModif d.dual (blockInterchange M (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)).symm
    (crossOver_strandNat (z₁ := d.dual) (z₂ := A) M d.dual)
  have h₅b : IsModif (compNat (blockInterchange M (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)).symm
        (crossOver_strandNat (z₁ := d.dual) (z₂ := A) M d.dual))
      ((d.g1eRASq21C526Aux1 M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))).symm
      (d.g1eRASq21C511Aux1 M N P ≪≫ whiskerLeftIso (assocInv A d.dual (d.dual ⊗ A)) (whiskerRightIso ((hexSVar₁ A d.dual (d.dual ⊗ A)).symm) (assoc d.dual A (A ⊗ d.dual)))).hom
      (d.g1eRASq21C511Aux1 M N P ≪≫ whiskerLeftIso (assocInv A d.dual (d.dual ⊗ A)) (whiskerRightIso ((hexSVar₁ A d.dual (d.dual ⊗ A)).symm) (assoc d.dual A (A ⊗ d.dual)))).hom := by
    have h := IsModif.conj_first (blk21_merge_isModif d M N P) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm))))
    refine IsModif.congr_sq h ?_ ?_
    · rw [blk21_beta3_eq]; rfl
    · rw [Iso.trans_symm, whiskerRightIso_symm'', Iso.symm_symm_eq, Iso.symm_symm_eq]; rfl
  have h₅c := tlWhisk_isModif d.dual h₅b
  rw [whiskerNatLeft_id_eq, whiskerNatLeft_id_eq] at h₅c
  have h₅ := IsModif.trans' h₅a h₅c
  have h₆ := IsModif.compNat_reassoc (tlComp₂₂ d.dual (blockInterchange M (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm)
    (tlComp₂₂ d.dual ((d.g1eRASq21C526Aux1 M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))).symm ((assocInv A d.dual (d.dual ⊗ A)) ≫ ((braid (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc d.dual A (A ⊗ d.dual))))).symm)
    (d.g1eRASq21C532Aux1 M N P)
  unfold g1eRASq21Blk537Jump
  rw [← tlComp₂₂_symm]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tlComp₂₁]
  have h₅' := IsModif.compNat_left (IsModif.compNat_right
    (tlComp₂₂ d.dual (blockInterchange M (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm) h₅)
    (d.g1eRASq21C532Aux1 M N P)
  have h₅₆ := IsModif.trans' h₅' h₆
  have h₄₆ := IsModif.trans' (IsModif.compNat_left h₄ (d.g1eRASq21C532Aux1 M N P)) h₅₆
  have h₃₆ := IsModif.trans' (IsModif.compNat_left (IsModif.compNat_left h₃
    (tlComp₂₂ d.dual (crossOver_strandNat (z₁ := d.dual) (z₂ := A) M d.dual))) (d.g1eRASq21C532Aux1 M N P)) h₄₆
  have h₂₆ := IsModif.trans' (IsModif.compNat_left h₂ (d.g1eRASq21C532Aux1 M N P)) h₃₆
  exact IsModif.trans' h₁ h₂₆

set_option maxHeartbeats 1000000 in
/-- **Three jumps and the merge are the jump over the block** (piece (ii) of the sink brick). The walk's rewrite of the
insertion `g1eRASq21Blk537Jump` followed by the inverse of the walk's `unmergeT` core (its target `Cre_in ≫ Cr₅_in`) is the
one-shot `jumpOverTop (d* ⊗ (A ⊗ d*)) Eb` with the created pair regrouped by `srcTopBlock₃ d* A d* Eb`. Proof route: all
jump cells are `jumpOf`s (`jumpOverCell_eq_jumpOf`: syllepsis, `braidNat Eb (𝟙 _)`, `braidUnitInvU`); the three single
jumps compose by the pseudonaturality of `b` in its first argument (`braidNat_comp`-type laws for `braid (y₁ ⊗ (y₂ ⊗ w)) Z`
against `braid y₁ Z`, `braid y₂ Z`, `braid w Z`, the hexagon `hexSVar₁` for the merge of two crossings into one), the
syllepses cancel pairwise (`syllepsis_naturality`), the unit cells by `braidUnitInvU` and `runitInvOfTensor` coherence; the
`rebr` cells (`g1eRASq21C511Aux1`, `g1eRASq21C522Aux1/2`) are associator bookkeeping (`rebr_transport`-type, `hexSVar₁_rebrConj`,
`hexSVar₁_symm_rebrConj`, Hex25Unit/BrickSlideHex). Mirror of the left side's `nestedJumpTop_eq` (JumpNaturality l.465-683,
two strands) extended to three strands. Close against G4's constants by `rfl`/`kernel_rfl` (TwoHoleTransport). -/
theorem g1eRASq21Blk537_jumpBlock (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eRASq21Blk537Jump d M N P ≪≫ whiskerLeftIso _ (((d.g1eRASq21C522Aux2 M N P) ≪≫ ((d.g1eRASq21C522Aux1 M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) (whiskerRightIso ((hexSVar₁ d.dual (A ⊗ d.dual) (d.dual ⊗ A)).symm) (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))).symm)).symm =
      jumpOverTop (d.dual ⊗ (A ⊗ d.dual)) d.evDual ≪≫
        whiskerRightIso (srcTopBlock₃ d.dual A d.dual d.evDual).symm
          (braid (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))) ≪⊗≫
        Iso.refl _ := by
  have hM : (d.g1eRASq21C511Aux1 M N P ≪≫ whiskerLeftIso (assocInv A d.dual (d.dual ⊗ A))
      (whiskerRightIso ((hexSVar₁ A d.dual (d.dual ⊗ A)).symm) (assoc d.dual A (A ⊗ d.dual)))) =
      mergeOverTop₂ d.dual A A d.dual := rfl
  have hE : ((d.g1eRASq21C522Aux2 M N P) ≪≫ ((d.g1eRASq21C522Aux1 M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) (whiskerRightIso ((hexSVar₁ d.dual (A ⊗ d.dual) (d.dual ⊗ A)).symm) (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))).symm).symm =
      mergeOverTop₃ d.dual A d.dual A d.dual := rfl
  have hN₁ : tlComp₁₂ d.dual (nestedJumpOverTop A d.dual d.evDual) =
      tlComp₁₂ d.dual (jumpOverStrand A d.dual d.evDual) ≪≫
        whiskerRightIso (tlComp₁₂ d.dual (tlComp₁₂ A (jumpOverTop d.dual d.evDual)))
          (𝟙 d.dual ⊗ₘ crossOver d.dual A A d.dual) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcTop d.dual d.evDual)) (tlComp₂₁ d.dual (mergeOverTop₂ d.dual A A d.dual)) := by
    rw [nestedJumpOverTop, tlComp₁₂_nested]
  have hJ : g1eRASq21Blk537Jump d M N P = jumpOverStrand d.dual (A ⊗ d.dual) d.evDual ≪≫
      whiskerRightIso (tlComp₁₂ d.dual (nestedJumpOverTop A d.dual d.evDual)) (crossOver d.dual A d.dual (A ⊗ d.dual)) ≪≫
        α_ _ _ _ := by
    rw [hN₁, whiskerRightIso_trans', whiskerRightIso_trans', whiskerRightIso_trans']
    unfold g1eRASq21Blk537Jump
    rw [hM]
    simp only [Iso.trans_assoc]
  have hN₂ : nestedJumpOverTopT d.dual A d.dual d.evDual =
      jumpOverStrand d.dual (A ⊗ d.dual) d.evDual ≪≫
        whiskerRightIso (tlComp₁₂ d.dual (jumpOverTop (A ⊗ d.dual) d.evDual)) (crossOver d.dual A d.dual (A ⊗ d.dual)) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ srcTop (A ⊗ d.dual) d.evDual)
          (mergeOverTop₂T d.dual A d.dual A d.dual) := rfl
  rw [hJ, hE, nestedJumpOverTop_eq, mergeOverTop₃_eq_mergeOverTop₂, srcTopBlock₃_eq_twice, mergedJumpOverTop,
    tlComp₁₂_jump_assoc]
  have hT : tlComp₁₂ d.dual (Iso.refl (assocInv A d.dual (d.dual ⊗ A) ≫ crossTopOver d.dual A (A ⊗ d.dual))) =
      (tensorLeftComp d.dual (assocInv A d.dual (d.dual ⊗ A)) (crossTopOver d.dual A (A ⊗ d.dual))).symm := by
    rw [tlComp₁₂, tlWhisk_refl, Iso.refl_trans]
  rw [hT]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,

    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, Category.comp_id,
    Category.id_comp, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, Iso.hom_inv_id_assoc]
  have hS := tlComp₁₂_symm_hom d.dual (srcTopBlock₂ A d.dual d.evDual)
  have hN₂' := congrArg Iso.hom (nestedJumpOverTopT_eq d.dual A d.dual d.evDual)
  rw [hN₂, mergedJumpOverTopT] at hN₂'
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hN₂'
  calc _ = (jumpOverStrand d.dual (A ⊗ d.dual) d.evDual).hom ⊗≫
        (tlComp₁₂ d.dual (jumpOverTop (A ⊗ d.dual) d.evDual)).hom ▷ crossOver d.dual A d.dual (A ⊗ d.dual) ⊗≫
        (tlComp₁₂ d.dual (srcTopBlock₂ A d.dual d.evDual).symm).hom ▷
          ((𝟙 d.dual ⊗ₘ crossTopOver d.dual A (A ⊗ d.dual)) ≫ crossOver d.dual A d.dual (A ⊗ d.dual)) ⊗≫
        ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcTop d.dual d.evDual)) ◁
            ((tensorLeftComp d.dual (assocInv A d.dual (d.dual ⊗ A)) (crossTopOver d.dual A (A ⊗ d.dual))).hom ▷
              crossOver d.dual A d.dual (A ⊗ d.dual)) ≫
          (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcTop d.dual d.evDual)) ◁
            ((tensorLeftComp d.dual (assocInv A d.dual (d.dual ⊗ A)) (crossTopOver d.dual A (A ⊗ d.dual))).inv ▷
              crossOver d.dual A d.dual (A ⊗ d.dual))) ⊗≫
        ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcTop d.dual d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A))) ◁
          (mergeOverTop₂T d.dual A d.dual A d.dual).hom ⊗≫
        𝟙 _ := by
        bicategory
    _ = (jumpOverStrand d.dual (A ⊗ d.dual) d.evDual).hom ⊗≫
        (tlComp₁₂ d.dual (jumpOverTop (A ⊗ d.dual) d.evDual)).hom ▷ crossOver d.dual A d.dual (A ⊗ d.dual) ⊗≫
        ((tlComp₁₂ d.dual (srcTopBlock₂ A d.dual d.evDual).symm).hom ▷
            ((𝟙 d.dual ⊗ₘ crossTopOver d.dual A (A ⊗ d.dual)) ≫ crossOver d.dual A d.dual (A ⊗ d.dual)) ≫
          ((𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcTop d.dual d.evDual)) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual (d.dual ⊗ A))) ◁
            (mergeOverTop₂T d.dual A d.dual A d.dual).hom) ⊗≫ 𝟙 _ := by
        rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = ((jumpOverStrand d.dual (A ⊗ d.dual) d.evDual).hom ≫
          (tlComp₁₂ d.dual (jumpOverTop (A ⊗ d.dual) d.evDual)).hom ▷ crossOver d.dual A d.dual (A ⊗ d.dual) ≫
          (α_ _ _ _).hom ≫ (𝟙 d.dual ⊗ₘ srcTop (A ⊗ d.dual) d.evDual) ◁ (mergeOverTop₂T d.dual A d.dual A d.dual).hom) ⊗≫
        (tlComp₁₂ d.dual (srcTopBlock₂ A d.dual d.evDual).symm).hom ▷ crossBlockOver₂ d.dual A d.dual (A ⊗ d.dual) ⊗≫
        𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [hN₂', hS]
        bicategory

omit [SymmetricMonoidalBicategory B] in
/-- A modification axiom with the target cell extended by an iso `K` of the rewritten letter. -/
theorem sj_isModif_extend_target {P Q R S : B} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' t'' : P ⟶ S} {y : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') (K : t' ≅ t'') :
    IsModif n (n' ≪≫ whiskerRightIso K y) θ (θ' ≫ K.hom) := by
  unfold IsModif at *
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  rw [← Category.assoc, h, Category.assoc, ← comp_whiskerRight]

set_option maxHeartbeats 1000000 in
/-- **The sink passes the insertion as it passes the created pair and crosses the block** (the sink brick). Along the jump
over the block before the sink (`g1eRASq21Blk537Jump` followed by the inverse of the walk's `unmergeT` cell
`C522Aux2 ≪≫ (C522Aux1 ≪≫ … hexSVar₁ d* (A ⊗ d*) (d* ⊗ A) …).symm : Cr₅_in ≅ β3core_in ≫ β2_in`, so that the target is
`Cre_in ≫ Cr₅_in` with `Cr₅_in` the five-strand crossing of the brick) and `jumpOverTop d* Eb` after it, the square
`srcBottomPast Eb E6₀` (A') is a modification to the pasting of `(sinkBottomPast d.ev Cre₀).symm` (B, the sink passes the
created pair) and `(sinkAcrossZ₀' d.ev d* d* A).symm` (D, the sink crosses the block crossing: BoxAcrossCross/RightBricks).
Proof route: both jumps are `jumpOf`s of the syllepsis, `braidNat Eb (𝟙 _)` and `braidUnitInvU` (`jumpOverCell_eq_jumpOf`,
JumpOverNat); `sinkAcrossZ₀'` is `sinkRegroup`, `braidNat (sinkAtF d.ev d*) (𝟙 _)` and associator naturality
(RightBricks l.60-100); `srcBottomPast`/`sinkBottomPast` are `compNat`s of unitor naturality and interchanges
(`srcBottomPast_eq_compNat`, `sinkBottomPast_eq_compNat`). The content is the compatibility of `braidNat` at `(Eb, 𝟙)` with
`braidNat` at `(sink, 𝟙)` through the hexagon `hexSVar₁` (`hexSVar₁_isModif`, `braidNat_interchange`), the syllepsis
naturality and the unit cells (`braidUnitInvU_isModif`, `lunitInvNaturality`/`runitInvNaturality` as modifications
`lunitCounit_isModif` …), assembled with the `IsModif` calculus; the `rebr` cells are `rebr_transport`-type bookkeeping
(`hexSVar₁_rebrConj`, `hexSVarFirst_eq_pre_hexS`, Hex25Unit/BrickSlideHex). Close against G4's constants by `rfl`/`kernel_rfl`. -/
theorem g1eRASq21Blk537_sinkJump (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsModif (srcBottomPast d.evDual (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))
      (compNat (sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).symm (sinkAcrossZ₀' d.ev d.dual d.dual A).symm)
      (jumpOverTop d.dual d.evDual).hom
      (g1eRASq21Blk537Jump d M N P ≪≫ whiskerLeftIso _ (((d.g1eRASq21C522Aux2 M N P) ≪≫ ((d.g1eRASq21C522Aux1 M N P) ≪≫ whiskerLeftIso ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) (whiskerRightIso ((hexSVar₁ d.dual (A ⊗ d.dual) (d.dual ⊗ A)).symm) (assoc d.dual A (d.dual ⊗ (A ⊗ d.dual))))).symm)).symm).hom := by
  have hJT := jumpOverTop_isModif d.evDual (sinkAtF d.ev d.dual)
  rw [g1eRASq21Blk537_jumpBlock]
  refine IsModif.congr_cell (IsModif.congr_sq (sj_isModif_extend_target hJT _) rfl ?EQ) rfl (Iso.trans_hom _ _).symm
  have ha := sj_sinkPassCreation d.ev d.dual d.evDual
  generalize hN₀ : compNat (runitInvNaturality (sinkAtF d.ev d.dual))
    (blockInterchange (sinkAtF d.ev d.dual) d.evDual).symm = N₀ at ha ⊢
  generalize hM : compNat (braidNat (sinkAtF d.ev d.dual) (𝟙 (d.dual ⊗ A))) (slotKappa d.dual A (sinkAtF d.ev d.dual)) = M
  have ha' := congrArg Iso.hom ha
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at ha'
  have ha'' : N₀.hom ≫ (srcTopBlock₃ d.dual A d.dual d.evDual).inv ▷ _ =
      ((sinkBottomPast d.ev (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))).inv ≫
        (𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)) ◁ (sinkRegroup d.ev d.dual (d.dual ⊗ A)).hom) ≫
        (α_ _ _ _).inv := by
    rw [← ha']; simp
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
    sj_bicategoricalIsoComp_hom, bicategoricalComp, Iso.refl_hom,
    comp_whiskerRight, Category.comp_id, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ha'']
  simp only [sinkAcrossZ₀', sinkAcrossZ₀, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  subst hM
  simp only [compNat_hom, slotKappa, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeft_comp, Category.assoc]
  bicategory

end

end Cattrace.TwoDualizableData
