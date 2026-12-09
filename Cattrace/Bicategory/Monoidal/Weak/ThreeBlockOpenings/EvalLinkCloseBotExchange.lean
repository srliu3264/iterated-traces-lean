import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCloseBot
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkCloseTop
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkBraidGrouping

/-!
# The evaluation link, B3: the bottom route's exchanges and the crossing of the composite closing word

For `lem_three_block_openings_eval_link` (design CANONICAL_FORMS.md v3.3 §3 row 3; EVAL_LINK_PLAN.md §3b, rightB's handoff of 2026-11-14 12:5xZ):
`(evalCloseBot dR dS dP).hom` (rightB's `EvalLinkCloseBot`) is rewritten so that its two crossings of the braiding `b_{−,R'}` — the crossing of
`blockClose dS R` (k14 of `evalTailLower dR dS`, the FIRST crossing `τ`) and the crossing of `(blockClose dP R ⊗ U_{S'}) ⊗ U_S` (`strandShiftFirst`
in `omegaBotTail`, the SECOND crossing `σ`) — stand adjacent and are read as the ONE crossing `braidNat (closingCompBot dS dP) (𝟙 dR.dual)` of the
composite closing word (`EvalLinkBraidGrouping.squarePaste_closingCompBot_hom`), with the tensorators `χ`, `χ'` and the unit `λ_{U_{R'}}` around it.

Steps (each a theorem, each proved by `rw` with the hom lemmas and one `bicategory` call):
1. `evalCloseBot_hom_groupS1`: `evalTailLower dR dS` split at the braid (`evalTailLower_hom_split`; `psi2Inner` = its cells after the braid, Ψ₂),
   `omegaBotTail` flattened, and the chain regrouped so that S1 (`strandShiftFirst`'s first cell) and the whole of Ψ stand as `(X₀ ⊙ a•) ◁ Ψ ≫ S1 ▷ T₁`;
2. `evalCloseBot_hom_groupS2`: S1 exchanged past Ψ (`whisker_exchange`), S2 and Ψ₂ regrouped as `(P'' ⊙ b) ◁ Ψ₂ ≫ S2 ▷ T₃`;
3. `evalCloseBot_hom_groupS3`: S2 exchanged past Ψ₂; the two crossings adjacent in the block `P'' ◁ τ ≫ α⁻¹ ≫ σ ▷ (U_{R'} ⊗ blockClose dS R)`;
4. `bot_crossings_recognised`: that block is `α⁻¹ ≫ χ⁻¹ ▷ b ≫ map₂ (𝟙 ×ₘ λ) ▷ b ≫ braidNat (closingCompBot) 𝟙 ≫ b ◁ map₂ (λ⁻¹ ×ₘ 𝟙) ≫ b ◁ χ' ≫ α⁻¹`;
5. `evalCloseBot_hom_grouped` (the B3 lemma of BRICKS.md): the grouped form as one `⊗≫`-chain, Ψ₂ expanded under its new prefix.
Over `[SymmetricMonoidalBicategoryWeak B]`, no cast; every theorem sorry-free. Compiles in ~25 s against rightB's set3 farm (G2 hand et).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
/-- The cells of `evalTailLower dR dS` acting AFTER the braid `b_{(R⊗S')⊗S,R'}`: χ₃'⁻¹ then k15-k20 at the pair `S`, as one `⊗≫`-chain
`(𝟙 R' ⊗ blockClose dS R) ⊙ E'_R ⟶ a•_{R',R⊗S',S} ⊙ (a•_{R',R,S'} ⊗ U_S) ⊙ a_{R'⊗R,S',S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I` (Ψ₂ of EVAL_LINK_PLAN.md §3b). -/
def psi2Inner {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) :
    (𝟙 dR.dual ⊗ₘ blockClose dS R) ≫ dR.ev ⟶
      assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫
        (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) :=
  𝟙 _ ⊗≫ (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).inv ▷ dR.ev ⊗≫
    (pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev) ⊗≫
    assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
      ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
    assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
      (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev) ⊗≫
    assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
      (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (k18 dR).hom ⊗≫
    assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
      ((unitBlockMerge dR.ev dS.ev).hom ▷ runit (unitObj B)) ⊗≫
    assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
      (dR.ev ⊗ₘ dS.ev) ◁ unitorsAgreeIso.inv ⊗≫ 𝟙 _

/-- `evalTailLower dR dS` split at the braid: the triple tensorator χ₃ of `blockClose dS R`, the crossing `braidNat (blockClose dS R) 𝟙`, then
`psi2Inner` under the braid — all under `a•_{R⊗S',S,R'} ◁`. -/
theorem evalTailLower_hom_split {R S : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) :
    (evalTailLower dR dS).hom =
      𝟙 _ ⊗≫ assocInv (R ⊗ dS.dual) S dR.dual ◁
        (((tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev ⊗≫
          (braidNat (blockClose dS R) (𝟙 dR.dual)).hom ▷ dR.ev ⊗≫
          braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ psi2Inner dR dS) ⊗≫ 𝟙 _ := by
  rw [evalTailLower_hom_flat]
  simp only [psi2Inner]
  bicategory


variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- RECOGNITION (B3 step (4)): the first crossing `τ = braidNat (blockClose dS R) 𝟙` under `((bcP⊗U)⊗U) ⊗ U_{R'}`, then the second crossing
`σ = braidNat ((bcP⊗U)⊗U) 𝟙` with `U_{R'} ⊗ blockClose dS R` behind, equals `braidNat (closingCompBot dS dP) 𝟙` conjugated by the tensorators
`χ`, `χ'` and the unit `λ_{U_{R'}}` (`squarePaste_closingCompBot_hom` conjugated by the two associators of `squarePaste_hom`). -/
theorem bot_crossings_recognised :
    ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (braidNat (blockClose dS R) (𝟙 dR.dual)).hom ≫ (α_ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (𝟙 dR.dual ⊗ₘ blockClose dS R)).inv ≫ (braidNat ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (𝟙 dR.dual)).hom ▷ (𝟙 dR.dual ⊗ₘ blockClose dS R)) =
    (α_ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (blockClose dS R ⊗ₘ 𝟙 dR.dual) (braid R dR.dual)).inv ≫
      ((tensorFun B).mapComp (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ×ₘ 𝟙 dR.dual) (blockClose dS R ×ₘ 𝟙 dR.dual)).inv ▷ braid R dR.dual ≫
      (tensorFun B).map₂ (𝟙 (closingCompBot dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ▷ braid R dR.dual ≫
      (braidNat (closingCompBot dS dP) (𝟙 dR.dual)).hom ≫
      braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompBot dS dP)) ≫
      braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (𝟙 dR.dual ×ₘ blockClose dS R)).hom ≫
      (α_ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual) (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ blockClose dS R)).inv := by
  have h := squarePaste_closingCompBot_hom dR dS dP
  rw [squarePaste_hom] at h
  have h' := congrArg (fun x => (α_ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (blockClose dS R ⊗ₘ 𝟙 dR.dual) (braid R dR.dual)).inv ≫ x ≫ (α_ (braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual) (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (𝟙 dR.dual ⊗ₘ blockClose dS R)).inv) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h'
  exact h'

set_option maxHeartbeats 1600000 in
/-- STEP 1 of B3 (see EVAL_LINK_PLAN.md §3b): `evalCloseBot` with `evalTailLower` split at the braid and `omegaBotTail` flattened, regrouped
so that S1 and the whole of Ψ stand as `(X₀ ⊙ a•) ◁ Ψ ≫ S1 ▷ T₁`. -/
theorem evalCloseBot_hom_groupS1 :
    (evalCloseBot dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((slotCloseSplit dR dS dP).hom ▷
            (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((slotToCarried dR dS dP).hom ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
            ((boxPastClose dR dS dP).hom ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (prefixRegroup dR dS dP).hom ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual) ◁ (((tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev ⊗≫
            (braidNat (blockClose dS R) (𝟙 dR.dual)).hom ▷ dR.ev ⊗≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ psi2Inner dR dS)) ≫ (((tensorIdRight (blockClose dP R ⊗ₘ 𝟙 dS.dual) S dR.dual).inv ▷ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assocInvNat (blockClose dP R ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).hom) ▷ (braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫
            assoc (dR.dual ⊗ R) dS.dual S ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁
          ((braidNat (((blockClose dP R) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (𝟙 dR.dual)).hom ▷
            (assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S))) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((assocInvNat (𝟙 dR.dual) ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) (𝟙 S)).hom ▷ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S))) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁
          (((tensorRightComp (𝟙 dR.dual ⊗ₘ ((blockClose dP R) ⊗ₘ 𝟙 dS.dual)) (assocInv dR.dual R dS.dual) S).hom ≫
              (tensorFun B).map₂ ((assocInvNat (𝟙 dR.dual) (blockClose dP R) (𝟙 dS.dual)).hom ×ₘ 𝟙 (𝟙 S)) ≫
              (tensorRightComp (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual) ((𝟙 dR.dual ⊗ₘ (blockClose dP R)) ⊗ₘ 𝟙 dS.dual) S).inv) ▷ assoc (dR.dual ⊗ R) dS.dual S)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ◁
          ((assocNat (𝟙 dR.dual ⊗ₘ (blockClose dP R)) (𝟙 dS.dual) (𝟙 S)).hom ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ◁ (tensorIdRight (𝟙 dR.dual ⊗ₘ (blockClose dP R)) dS.dual S).hom)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev).hom ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorFun B).map₂ ((closeOpen dR dP).hom ×ₘ 𝟙 dS.ev) ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          (((tensorIdCompRight dS.ev (assocInv dR.dual (R ⊗ dP.dual) P)
                ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
              (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                ((tensorIdCompRight dS.ev (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
                    (assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                  ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                    ((tensorIdCompRight dS.ev (assoc (dR.dual ⊗ R) dP.dual P) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                      (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                        (compTensorRightId dS.ev (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B))).inv))) ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
              (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom ▷
            (((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ
            𝟙 (dS.dual ⊗ S)) ◁ (evalTail dR dS dP).hom) ⊗≫
        (botAssembly R dR.dual P dP.dual S dS.dual).inv ▷
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
        𝟙 _ := by
  rw [evalCloseBot_hom, evalTailLower_hom_split, omegaBotTail_hom_flat]
  bicategory

set_option maxHeartbeats 1600000 in
/-- STEPS 2-3 of B3: S1 exchanged past Ψ (`whisker_exchange`), the chain regrouped so that S2 and Ψ₂ (`psi2Inner`) stand as
`(P'' ⊙ b) ◁ Ψ₂ ≫ S2 ▷ T₃`; the two crossings χ₃, τ now precede them under the new prefix a• ◁ P'' ◁. -/
theorem evalCloseBot_hom_groupS2 :
    (evalCloseBot dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((slotCloseSplit dR dS dP).hom ▷
            (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((slotToCarried dR dS dP).hom ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
            ((boxPastClose dR dS dP).hom ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (prefixRegroup dR dS dP).hom ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (((tensorIdRight (blockClose dP R ⊗ₘ 𝟙 dS.dual) S dR.dual).inv ▷ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assocInvNat (blockClose dP R ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).hom) ▷ ((((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (((tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ ((braidNat (blockClose dS R) (𝟙 dR.dual)).hom ▷ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ (((((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ braid ((R ⊗ dS.dual) ⊗ S) dR.dual) ◁ psi2Inner dR dS)) ≫ ((braidNat ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (𝟙 dR.dual)).hom ▷ (assocInv dR.dual (R ⊗ dS.dual) S ≫ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S ≫
            (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((assocInvNat (𝟙 dR.dual) ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) (𝟙 S)).hom ▷ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S))) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁
          (((tensorRightComp (𝟙 dR.dual ⊗ₘ ((blockClose dP R) ⊗ₘ 𝟙 dS.dual)) (assocInv dR.dual R dS.dual) S).hom ≫
              (tensorFun B).map₂ ((assocInvNat (𝟙 dR.dual) (blockClose dP R) (𝟙 dS.dual)).hom ×ₘ 𝟙 (𝟙 S)) ≫
              (tensorRightComp (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual) ((𝟙 dR.dual ⊗ₘ (blockClose dP R)) ⊗ₘ 𝟙 dS.dual) S).inv) ▷ assoc (dR.dual ⊗ R) dS.dual S)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ◁
          ((assocNat (𝟙 dR.dual ⊗ₘ (blockClose dP R)) (𝟙 dS.dual) (𝟙 S)).hom ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ◁ (tensorIdRight (𝟙 dR.dual ⊗ₘ (blockClose dP R)) dS.dual S).hom)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev).hom ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorFun B).map₂ ((closeOpen dR dP).hom ×ₘ 𝟙 dS.ev) ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          (((tensorIdCompRight dS.ev (assocInv dR.dual (R ⊗ dP.dual) P)
                ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
              (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                ((tensorIdCompRight dS.ev (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
                    (assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                  ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                    ((tensorIdCompRight dS.ev (assoc (dR.dual ⊗ R) dP.dual P) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                      (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                        (compTensorRightId dS.ev (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B))).inv))) ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
              (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom ▷
            (((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ
            𝟙 (dS.dual ⊗ S)) ◁ (evalTail dR dS dP).hom) ⊗≫
        (botAssembly R dR.dual P dP.dual S dS.dual).inv ▷
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
        𝟙 _ := by
  rw [evalCloseBot_hom_groupS1, whisker_exchange]
  bicategory

set_option maxHeartbeats 1600000 in
/-- STEP 3 of B3: S2 exchanged past Ψ₂ (`whisker_exchange`); the two crossings now stand adjacent in the block
`P'' ◁ τ ≫ α⁻¹ ≫ σ ▷ (U_{R'} ⊗ blockClose dS R)` (the left-hand side of `bot_crossings_recognised`), Ψ₂ after them under `b ⊙ (U_{R'} ⊗ P')`. -/
theorem evalCloseBot_hom_groupS3 :
    (evalCloseBot dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((slotCloseSplit dR dS dP).hom ▷
            (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((slotToCarried dR dS dP).hom ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
            ((boxPastClose dR dS dP).hom ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (prefixRegroup dR dS dP).hom ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (((tensorIdRight (blockClose dP R ⊗ₘ 𝟙 dS.dual) S dR.dual).inv ▷ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assocInvNat (blockClose dP R ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).hom) ▷ ((((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (((tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ (((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (braidNat (blockClose dS R) (𝟙 dR.dual)).hom ≫ (α_ (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (braid ((R ⊗ dS.dual) ⊗ S) dR.dual) (𝟙 dR.dual ⊗ₘ blockClose dS R)).inv ≫ (braidNat ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (𝟙 dR.dual)).hom ▷ (𝟙 dR.dual ⊗ₘ blockClose dS R)) ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ≫ (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S))) ◁ psi2Inner dR dS) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((assocInvNat (𝟙 dR.dual) ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) (𝟙 S)).hom ▷ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S))) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁
          (((tensorRightComp (𝟙 dR.dual ⊗ₘ ((blockClose dP R) ⊗ₘ 𝟙 dS.dual)) (assocInv dR.dual R dS.dual) S).hom ≫
              (tensorFun B).map₂ ((assocInvNat (𝟙 dR.dual) (blockClose dP R) (𝟙 dS.dual)).hom ×ₘ 𝟙 (𝟙 S)) ≫
              (tensorRightComp (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual) ((𝟙 dR.dual ⊗ₘ (blockClose dP R)) ⊗ₘ 𝟙 dS.dual) S).inv) ▷ assoc (dR.dual ⊗ R) dS.dual S)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ◁
          ((assocNat (𝟙 dR.dual ⊗ₘ (blockClose dP R)) (𝟙 dS.dual) (𝟙 S)).hom ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ◁ (tensorIdRight (𝟙 dR.dual ⊗ₘ (blockClose dP R)) dS.dual S).hom)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev).hom ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorFun B).map₂ ((closeOpen dR dP).hom ×ₘ 𝟙 dS.ev) ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          (((tensorIdCompRight dS.ev (assocInv dR.dual (R ⊗ dP.dual) P)
                ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
              (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                ((tensorIdCompRight dS.ev (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
                    (assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                  ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                    ((tensorIdCompRight dS.ev (assoc (dR.dual ⊗ R) dP.dual P) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                      (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                        (compTensorRightId dS.ev (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B))).inv))) ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
              (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom ▷
            (((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ
            𝟙 (dS.dual ⊗ S)) ◁ (evalTail dR dS dP).hom) ⊗≫
        (botAssembly R dR.dual P dP.dual S dS.dual).inv ▷
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
        𝟙 _ := by
  rw [evalCloseBot_hom_groupS2, whisker_exchange (braidNat ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) (𝟙 dR.dual)).hom (psi2Inner dR dS)]
  bicategory

set_option maxHeartbeats 1600000 in
/-- **B3 (EVAL_LINK_PLAN.md §3b).** `(evalCloseBot dR dS dP).hom` with the bottom route's two crossings recognised as the ONE crossing
`braidNat (closingCompBot dS dP) (𝟙 dR.dual)` of the composite closing word: `p₀ … p₁₃`, S1 in its context, χ₃ of `blockClose dS R`, then
`χ⁻¹ ▷ b`, `map₂ (𝟙 ×ₘ λ) ▷ b`, THE CROSSING, `b ◁ map₂ (λ⁻¹ ×ₘ 𝟙)`, `b ◁ χ'`, then Ψ₂ (χ₃'⁻¹, k15–k20 at `S`) under the new prefix
`a• ◁ b ◁ (U_{R'} ⊗ ((bcP ⊗ U) ⊗ U)) ◁`, then `p₂₅ … p₃₃`. -/
theorem evalCloseBot_hom_grouped :
    (evalCloseBot dR dS dP).hom =
      𝟙 _ ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((slotCloseSplit dR dS dP).hom ▷
            (assocInv (R ⊗ dP.dual) P dR.dual ≫ (blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
          ((slotToCarried dR dS dP).hom ▷ ((blockClose dP R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ⊗≫
        (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁ assocInv (R ⊗ dP.dual) ((P ⊗ dS.dual) ⊗ S) dR.dual ◁
          (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ⊗ₘ 𝟙 dR.dual) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁
            ((boxPastClose dR dS dP).hom ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (prefixRegroup dR dS dP).hom ▷
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (((tensorIdRight (blockClose dP R ⊗ₘ 𝟙 dS.dual) S dR.dual).inv ▷ assocInv (R ⊗ dS.dual) S dR.dual ≫ (assocInvNat (blockClose dP R ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).hom) ▷ ((((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual)) ≫ braid R dR.dual) ≫ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (((tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual).hom ▷ braid R dR.dual) ▷ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((((tensorFun B).mapComp (((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ×ₘ 𝟙 dR.dual) (blockClose dS R ×ₘ 𝟙 dR.dual)).inv ▷ braid R dR.dual) ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ (((tensorFun B).map₂ (𝟙 (closingCompBot dS dP) ×ₘ (λ_ (𝟙 dR.dual)).hom) ▷ braid R dR.dual) ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((braidNat (closingCompBot dS dP) (𝟙 dR.dual)).hom ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (tensorFun B).map₂ ((λ_ (𝟙 dR.dual)).inv ×ₘ 𝟙 (closingCompBot dS dP))) ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ ((braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ ((tensorFun B).mapComp (𝟙 dR.dual ×ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) (𝟙 dR.dual ×ₘ blockClose dS R)).hom) ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ ((tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).inv ▷ dR.ev) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ ((pentagonInvPair dR.dual R dS.dual S).hom ▷ ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ ((k16 dR dS).hom ▷ ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ ((rightTwoUnitor dR.dual R).inv ▷ dR.ev)) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ◁ (k18 dR).hom) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ ((unitBlockMerge dR.ev dS.ev).hom ▷ runit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ (𝟙 dR.dual ⊗ₘ ((blockClose dP R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S)) ◁ (assocInv dR.dual (R ⊗ dS.dual) S ◁ (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁ (dR.ev ⊗ₘ dS.ev) ◁ unitorsAgreeIso.inv) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁
          ((assocInvNat (𝟙 dR.dual) ((blockClose dP R) ⊗ₘ 𝟙 dS.dual) (𝟙 S)).hom ▷ ((assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dR.dual ⊗ R) dS.dual S))) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁
          (((tensorRightComp (𝟙 dR.dual ⊗ₘ ((blockClose dP R) ⊗ₘ 𝟙 dS.dual)) (assocInv dR.dual R dS.dual) S).hom ≫
              (tensorFun B).map₂ ((assocInvNat (𝟙 dR.dual) (blockClose dP R) (𝟙 dS.dual)).hom ×ₘ 𝟙 (𝟙 S)) ≫
              (tensorRightComp (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual) ((𝟙 dR.dual ⊗ₘ (blockClose dP R)) ⊗ₘ 𝟙 dS.dual) S).inv) ▷ assoc (dR.dual ⊗ R) dS.dual S)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ ((assocInv (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S dR.dual ◁ braid ((((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) S ◁ (assocInv dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual ⊗ₘ 𝟙 S) ◁
          ((assocNat (𝟙 dR.dual ⊗ₘ (blockClose dP R)) (𝟙 dS.dual) (𝟙 S)).hom ≫ assoc (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) dS.dual S ◁ (tensorIdRight (𝟙 dR.dual ⊗ₘ (blockClose dP R)) dS.dual S).hom)) ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ blockClose dP R) dR.ev).hom ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorFun B).map₂ ((closeOpen dR dP).hom ×ₘ 𝟙 dS.ev) ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          (((tensorIdCompRight dS.ev (assocInv dR.dual (R ⊗ dP.dual) P)
                ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
              (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                ((tensorIdCompRight dS.ev (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
                    (assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                  ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                    ((tensorIdCompRight dS.ev (assoc (dR.dual ⊗ R) dP.dual P) ((dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv ≫
                      (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁
                        (compTensorRightId dS.ev (dR.ev ⊗ₘ dP.ev) (lunit (unitObj B))).inv))) ▷ lunit (unitObj B))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P)
              (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom ▷
            (((dR.ev ⊗ₘ dP.ev) ⊗ₘ dS.ev) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)))) ⊗≫
        assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ◁ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
          ((assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P) ⊗ₘ
            𝟙 (dS.dual ⊗ S)) ◁ (evalTail dR dS dP).hom) ⊗≫
        (botAssembly R dR.dual P dP.dual S dS.dual).inv ▷
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
        𝟙 _ := by
  rw [evalCloseBot_hom_groupS3, bot_crossings_recognised]
  simp only [psi2Inner]
  bicategory

end Cattrace.ShadowDatum
