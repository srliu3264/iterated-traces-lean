import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsHeadMirror

/-!
# Sorting the bottom opening, upper side (tail): the renesting and the tail of the left side, flat

DAG node `lem_three_block_openings_sort_bot_upper_levels` (G2 hand su): the mirror of bc's `SortBotLevelsTail` (b7e8722d),
generated token for token from the landed text by `gen/gen_parts.py`. `renestGenMirror` is the mirror of bc's generic `renestGen` (the three cells
of `omegaBotRebracketFrontMirror` before the strand cells, letters free: `runitInvUnitSplit`, then `a` past the three coevaluations and past the
three boxes) — a genuinely different generic isomorphism (`runitInv`, right-nested letters to left-nested with `a_{B₃,B₂,B₁}`), so it is written,
not cited. `omegaBotRebracketFrontMirror_hom` and `tail_hom_mirror`: the renesting exchanged back before `omegaBotTailMirror`,
`omegaBotTailMirror` under the six renested factors, and `cyclicShiftThreeMirrorFirstIso` under the four prefix factors.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Renest

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {A₁ A₂ A₃ B₁ B₂ B₃ : B}
  (c₁ : unitObj B ⟶ A₁) (c₂ : unitObj B ⟶ A₂) (c₃ : unitObj B ⟶ A₃) (b₁ : A₁ ⟶ B₁) (b₂ : A₂ ⟶ B₂) (b₃ : A₃ ⟶ B₃)

/-- Mirror of `renestGen` (`SortBotLevelsTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The renesting of the prefix (the three cells of `omegaBotRebracketFrontMirror` before the strand cells, letters free): the unit end
`R•_I ⊙ (U ⊗ R•_I) ≅ R•_I ⊙ (R•_I ⊗ U) ⊙ a_{I,I,I}` (`runitInvUnitSplit`), then `a` past the three coevaluations and past the three boxes
(`assocNat⁻¹` twice), so that the right-nested letters become left-nested with `a_{B₁,B₂,B₃}` after them. -/
def renestGenMirror :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (c₃ ⊗ₘ (c₂ ⊗ₘ c₁)) ≫ (b₃ ⊗ₘ (b₂ ⊗ₘ b₁)) ≅
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₃ ⊗ₘ c₂) ⊗ₘ c₁) ≫ ((b₃ ⊗ₘ b₂) ⊗ₘ b₁) ≫ assoc B₃ B₂ B₁ :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso runitInvUnitSplit ((c₃ ⊗ₘ (c₂ ⊗ₘ c₁)) ≫ (b₃ ⊗ₘ (b₂ ⊗ₘ b₁))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerRightIso (assocNat c₃ c₂ c₁).symm (b₃ ⊗ₘ (b₂ ⊗ₘ b₁)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (whiskerLeftIso ((c₃ ⊗ₘ c₂) ⊗ₘ c₁) (assocNat b₃ b₂ b₁).symm)) ≪⊗≫
    Iso.refl _

end Renest

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Mirror of `omegaBotRebracketFront_hom` (`SortBotLevelsTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `omegaBotRebracketFrontMirror` = the renesting (`renestGenMirror` at the three-block letters, whiskered by the rest of the word) followed by the two
(w5°) cells before the braiding (`rebracketPreMirror`, `braidNat`). -/
theorem omegaBotRebracketFrontMirror_hom :
    (omegaBotRebracketFrontMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
      (renestGenMirror dP.coev dS.coev dR.coev (𝟙 dP.dual ⊗ₘ Q) (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫ omegaBotSuffixMirror dR dS dP) ⊗≫
      runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).hom ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ≫ omegaBotSuffixMirror dR dS dP))))) ⊗≫
      runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((braidNat (𝟙 dR.dual) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))).hom ▷ (assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ≫ omegaBotSuffixMirror dR dS dP))))))) ⊗≫
      𝟙 _ :=
by
  simp only [omegaBotRebracketFrontMirror, renestGenMirror, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

set_option maxHeartbeats 1600000 in
/-- Mirror of `tail_hom` (`SortBotLevelsTail`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The tail of the left side (B6° → Φ₃): the renesting exchanged back before `omegaBotTailMirror`, `omegaBotTailMirror` under the six renested factors,
and `cyclicShiftThreeMirrorFirstIso` under the four prefix factors (the (w5°) cells and `omegaBotRebracketBackMirror`). -/
theorem tail_hom_mirror :
    (omegaBotCloseMirror dR dS dP M N Q ≪≫ omegaBotRebracketFrontMirror dR dS dP M N Q ≪≫ omegaBotRebracketBackMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
      (renestGenMirror dP.coev dS.coev dR.coev (𝟙 dP.dual ⊗ₘ Q) (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ⊗≫
      (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (omegaBotTailMirror dR dS dP).hom) ⊗≫
      (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ◁ ((cyclicShiftThreeMirrorFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
      𝟙 _ :=
by
  simp only [Iso.trans_hom, omegaBotCloseMirror, omegaBotRebracketBackMirror, bicategoricalIsoComp, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc]
  rw [omegaBotRebracketFrontMirror_hom]
  calc _ = 𝟙 _ ⊗≫
      ((runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)))) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (omegaBotTailMirror dR dS dP).hom) ≫ (renestGenMirror dP.coev dS.coev dR.coev (𝟙 dP.dual ⊗ₘ Q) (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ cyclicShiftMirror (P ⊗ (dP.dual ⊗ R)) dR.dual S dS.dual ≫ omegaBotSuffixMirror dR dS dP)) ⊗≫
      runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).hom ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ≫ omegaBotSuffixMirror dR dS dP))))) ⊗≫
      runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((braidNat (𝟙 dR.dual) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))).hom ▷ (assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ≫ omegaBotSuffixMirror dR dS dP))))))) ⊗≫
      runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (((rebracketPostAMirror dR.dual R dP.dual P dS.dual S).hom ≫ (rebracketPostBMirror dR.dual R dP.dual P dS.dual S).hom) ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))))))) ⊗≫
      𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
      ((renestGenMirror dP.coev dS.coev dR.coev (𝟙 dP.dual ⊗ₘ Q) (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≫ (runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ R)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (omegaBotTailMirror dR dS dP).hom)) ⊗≫
      runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((rebracketPreMirror (dP.dual ⊗ R) P dS.dual S dR.dual).hom ▷ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R)))) ≫ assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ≫ omegaBotSuffixMirror dR dS dP))))) ⊗≫
      runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ ((braidNat (𝟙 dR.dual) (assoc S (dS.dual ⊗ P) (dP.dual ⊗ R) ≫ (𝟙 S ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)))).hom ▷ (assoc S (dS.dual ⊗ (P ⊗ (dP.dual ⊗ R))) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ (dP.dual ⊗ R)) dR.dual) ≫ assocInv S dS.dual ((P ⊗ (dP.dual ⊗ R)) ⊗ dR.dual) ≫ omegaBotSuffixMirror dR dS dP))))))) ⊗≫
      runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R) ◁ (braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R)) ◁ (((rebracketPostAMirror dR.dual R dP.dual P dS.dual S).hom ≫ (rebracketPostBMirror dR.dual R dP.dual P dS.dual S).hom) ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))))))) ⊗≫
      𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [cyclicShiftThreeMirrorFirstIso, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc]
        bicategory

end Cattrace.ShadowDatum
