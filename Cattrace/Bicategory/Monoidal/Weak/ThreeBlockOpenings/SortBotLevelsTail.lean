import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsHead

/-!
# Sorting the bottom opening, part 3 (tail): the renesting, the (w5) cells, the assembly

DAG node `lem_three_block_openings_sort_bot_levels` (G2 hand bc; PLAN.md §3 item 3). The tail of the left side is
`omegaBotClose ≪≫ omegaBotRebracketFront ≪≫ omegaBotRebracketBack` (B6 → Φ₃). Here:
* `renestGen` (generic, `MonoidalBicategoryWeak`): the three RENESTING cells of `omegaBotRebracketFront` — `lunitInvUnitSplit`,
  `assocInvNat⁻¹` at three coevaluations, `assocInvNat⁻¹` at three boxes — as one isomorphism on the prefix
  `L•_I ⊙ (L•_I ⊗ U) ⊙ ((c₁ ⊗ c₂) ⊗ c₃) ⊙ ((b₁ ⊗ b₂) ⊗ b₃) ≅ L•_I ⊙ (U ⊗ L•_I) ⊙ (c₁ ⊗ (c₂ ⊗ c₃)) ⊙ (b₁ ⊗ (b₂ ⊗ b₃)) ⊙ a•`, with the letters free
  (the object of G3; `nestedCoevConv`'s part (iii) is its inverse at `c = (cP, cS, cR)`, `b = (𝟙 (P⊗P'), N ⊗ 1, M ⊗ 1)`).
* `omegaBotRebracketFront_hom`: the front is `renestGen` at `(dP.coev, dS.coev, dR.coev; Q ⊗ 1, N ⊗ 1, M ⊗ 1)` whiskered by the rest, then the two
  (w5) cells before the braiding (`rebracketPre`, `braidNat`).
* `tail_hom`: the whole tail with the renesting EXCHANGED back before `omegaBotTail` (disjoint letters, `whisker_exchange`), `omegaBotTail` under
  the six renested factors (where `evalCloseBot` has it), and the (w5) cells + `omegaBotRebracketBack` read as `cyclicShiftThreeFirstIso`
  under the four prefix factors (the cells of `Strands.cyclicShiftThreeFirstIso`, verbatim) — which is what `assemblyBot` contributes after
  `evalCloseBot`'s `botAssembly⁻¹` cancels its `botAssembly` (`Iso.symm_self_id`).
Words: PLAN.md §1a (B6, B7, B8). Every cell is a landed cell; the glue is `⊗≫`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Renest

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {A₁ A₂ A₃ B₁ B₂ B₃ : B}
  (c₁ : unitObj B ⟶ A₁) (c₂ : unitObj B ⟶ A₂) (c₃ : unitObj B ⟶ A₃) (b₁ : A₁ ⟶ B₁) (b₂ : A₂ ⟶ B₂) (b₃ : A₃ ⟶ B₃)

/-- The renesting of the prefix (the three cells of `omegaBotRebracketFront` before the strand cells, letters free): the unit end
`L•_I ⊙ (L•_I ⊗ U) ≅ L•_I ⊙ (U ⊗ L•_I) ⊙ a•_{I,I,I}` (`lunitInvUnitSplit`), then `a•` past the three coevaluations and past the three boxes
(`assocInvNat⁻¹` twice), so that the left-nested letters become right-nested with `a•_{B₁,B₂,B₃}` after them. -/
def renestGen :
    lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₁ ⊗ₘ c₂) ⊗ₘ c₃) ≫ ((b₁ ⊗ₘ b₂) ⊗ₘ b₃) ≅
      lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (c₁ ⊗ₘ (c₂ ⊗ₘ c₃)) ≫ (b₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ≫
        assocInv B₁ B₂ B₃ :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso lunitInvUnitSplit (((c₁ ⊗ₘ c₂) ⊗ₘ c₃) ≫ ((b₁ ⊗ₘ b₂) ⊗ₘ b₃)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerRightIso (assocInvNat c₁ c₂ c₃).symm ((b₁ ⊗ₘ b₂) ⊗ₘ b₃))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
      (whiskerLeftIso (c₁ ⊗ₘ (c₂ ⊗ₘ c₃)) (assocInvNat b₁ b₂ b₃).symm)) ≪⊗≫
    Iso.refl _

end Renest

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `omegaBotRebracketFront` = the renesting (`renestGen` at the three-block letters, whiskered by the rest of the word) followed by the two
(w5) cells before the braiding (`rebracketPre`, `braidNat`). -/
theorem omegaBotRebracketFront_hom :
    (omegaBotRebracketFront dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
      (renestGen dP.coev dS.coev dR.coev (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫ omegaBotSuffix dR dS dP) ⊗≫
      lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).hom ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ omegaBotSuffix dR dS dP))))) ⊗≫
      lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (𝟙 dR.dual)).hom ▷ (assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ omegaBotSuffix dR dS dP))))))) ⊗≫
      𝟙 _ := by
  simp only [omegaBotRebracketFront, renestGen, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id]
  bicategory

set_option maxHeartbeats 1600000 in
/-- The tail of the left side (B6 → Φ₃): the renesting exchanged back before `omegaBotTail`, `omegaBotTail` under the six renested factors,
and `cyclicShiftThreeFirstIso` under the four prefix factors (the (w5) cells and `omegaBotRebracketBack`). -/
theorem tail_hom :
    (omegaBotClose dR dS dP M N Q ≪≫ omegaBotRebracketFront dR dS dP M N Q ≪≫ omegaBotRebracketBack dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
      (renestGen dP.coev dS.coev dR.coev (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (omegaBotTail dR dS dP).hom) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) ◁ ((cyclicShiftThreeFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
      𝟙 _ := by
  simp only [Iso.trans_hom, omegaBotClose, omegaBotRebracketBack, bicategoricalIsoComp, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc]
  rw [omegaBotRebracketFront_hom]
  calc _ = 𝟙 _ ⊗≫
      ((lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (omegaBotTail dR dS dP).hom) ≫ (renestGen dP.coev dS.coev dR.coev (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫ omegaBotSuffix dR dS dP)) ⊗≫
      lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).hom ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ omegaBotSuffix dR dS dP))))) ⊗≫
      lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (𝟙 dR.dual)).hom ▷ (assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ omegaBotSuffix dR dS dP))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (((rebracketPostA dR.dual R dP.dual P dS.dual S).hom ≫ (rebracketPostB dR.dual R dP.dual P dS.dual S).hom) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))))))))) ⊗≫
      𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
      ((renestGen dP.coev dS.coev dR.coev (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (omegaBotTail dR dS dP).hom)) ⊗≫
      lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((rebracketPre (R ⊗ dP.dual) P dS.dual S dR.dual).hom ▷ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ omegaBotSuffix dR dS dP))))) ⊗≫
      lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ ((braidNat (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (𝟙 dR.dual)).hom ▷ (assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ≫ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ≫ omegaBotSuffix dR dS dP))))))) ⊗≫
      lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ (assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁ (braid ((R ⊗ dP.dual) ⊗ ((P ⊗ dS.dual) ⊗ S)) dR.dual ◁ (((rebracketPostA dR.dual R dP.dual P dS.dual S).hom ≫ (rebracketPostB dR.dual R dP.dual P dS.dual S).hom) ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))))))))) ⊗≫
      𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [cyclicShiftThreeFirstIso, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Category.id_comp, Category.comp_id, Category.assoc]
        bicategory

end Cattrace.ShadowDatum
