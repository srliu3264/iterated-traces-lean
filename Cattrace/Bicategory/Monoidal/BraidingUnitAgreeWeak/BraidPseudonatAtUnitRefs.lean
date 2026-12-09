import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidPseudonatAtUnitMain
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.LetterStock

/-!
# Region C1, the bundled form: `RefData`, the forced references as definitions, and `braidUnitAgreeW_iff_M_d`

DAG node `lem_braiding_unit_agree_weak_braid_pseudonat_at_unit` (G3, hand NL; C1_LEDGER_PLAN.md §9 (i)). The parametric main theorem
`braidUnitAgreeW_iff_M` of `BraidPseudonatAtUnitMain` and the chain totals `phi_total`, `phi'_total`, `psi_total`, `psi'_total` take their bases,
letter-level references and forced chain references as separate binders (about a hundred). Here they are bundled:

* `RefData B`: the seven bases `V₁ … V₇` with inverse data and every letter-level reference of the (W) ledgers — one field per letter occurrence
  class (`ρe` for `ε^a`, `ρa` for `η^a`, `ρh`/`ρh'` for the whiskered `η^b`, `ρη` for `η^b`, `ρSS ρST ρRS ρRT` for the hexagon modifications,
  `ρρ ρμ ρla` for the 2-unitors, `ρΩ` for `Ω_I`, `ρR ρL` for `R_{b•}`, `L_{b•}`, `ρRb` for `R_b`, `ρb ρb'` for the braiding naturality cells,
  `ρχ ρχ'` for the tensorators, `ρLn ρLL ρRn ρRR` for the unitor naturality cells, `ρθ` for `θ₃`) and the source references `ρ₀Φ`, `ρ₀Φ'` of
  `Φ_I`, `Φ'_I`. BU's `LetterStock` is one instance of it (the canonical stock); the field list is the interface.
* The FORCED chain references as definitions over `d : RefData B` (`phiRef1 … phiRef11`, `phi'Ref1 … phi'Ref10`, `psiRef1 … psiEnd`,
  `psi'Ref1 … wEndR`, `wRef1 … wEndL`): each is `Y ≪≫ (X⁻¹ ≪≫ (γ⁻¹ ≪≫ previous))` for the letter's shapes `(X, Y)`, exactly the right-hand sides
  of the hypotheses of the parametric theorems, so that those apply with `rfl`.
* The sums `SigmaPhi d`, `SigmaPhi' d`, `SigmaPsi d`, `SigmaPsi' d`, the class `thetaHat d` of `θ₃`, and the MISMATCH CLASS
  `mW d := relClass wCounit (wEndR d) (wEndL d) (Iso.refl _)` — the holonomy of the reference loop at the final word `R_{I⊗I} ⊙ R_I`
  (PLAN §7; BU's PLAN.md §12.3–12.4): an explicit 2-cell, C2's object.
* `braidUnitAgreeW_iff_M_d (d) : braidUnitAgreeW B ↔ SigmaPsi d + thetaHat d + tr_{b⊗U}(thetaHat d) − SigmaPsi' d − mW d = 0`.

Conventions as in `BraidPseudonatAtUnitMain`; `I := unitObj B`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

variable (B : Type u) [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-- All bases and letter-level references of the (W) ledgers, bundled; one reference per letter (shared across its occurrences). -/
structure RefData where
  V₁ : (I ⊗ I) ⊗ I ⟶ I ⊗ I
  V₁' : I ⊗ I ⟶ (I ⊗ I) ⊗ I
  ε₁ : V₁ ≫ V₁' ≅ 𝟙 ((I ⊗ I) ⊗ I)
  η₁ : 𝟙 (I ⊗ I) ≅ V₁' ≫ V₁
  V₂ : I ⊗ (I ⊗ I) ⟶ I ⊗ (I ⊗ I)
  V₂' : I ⊗ (I ⊗ I) ⟶ I ⊗ (I ⊗ I)
  ε₂ : V₂ ≫ V₂' ≅ 𝟙 (I ⊗ (I ⊗ I))
  η₂ : 𝟙 (I ⊗ (I ⊗ I)) ≅ V₂' ≫ V₂
  V₃ : (I ⊗ I) ⊗ I ⟶ (I ⊗ I) ⊗ I
  V₃' : (I ⊗ I) ⊗ I ⟶ (I ⊗ I) ⊗ I
  ε₃ : V₃ ≫ V₃' ≅ 𝟙 ((I ⊗ I) ⊗ I)
  η₃ : 𝟙 ((I ⊗ I) ⊗ I) ≅ V₃' ≫ V₃
  V₄ : I ⊗ I ⟶ I ⊗ I
  V₄' : I ⊗ I ⟶ I ⊗ I
  ε₄ : V₄ ≫ V₄' ≅ 𝟙 (I ⊗ I)
  η₄ : 𝟙 (I ⊗ I) ≅ V₄' ≫ V₄
  V₅ : I ⊗ (I ⊗ I) ⟶ I ⊗ I
  V₅' : I ⊗ I ⟶ I ⊗ (I ⊗ I)
  ε₅ : V₅ ≫ V₅' ≅ 𝟙 (I ⊗ (I ⊗ I))
  η₅ : 𝟙 (I ⊗ I) ≅ V₅' ≫ V₅
  V₆ : I ⊗ (I ⊗ I) ⟶ I
  V₆' : I ⟶ I ⊗ (I ⊗ I)
  ε₆ : V₆ ≫ V₆' ≅ 𝟙 (I ⊗ (I ⊗ I))
  η₆ : 𝟙 I ≅ V₆' ≫ V₆
  V₇ : (I ⊗ I) ⊗ I ⟶ I
  V₇' : I ⟶ (I ⊗ I) ⊗ I
  ε₇ : V₇ ≫ V₇' ≅ 𝟙 ((I ⊗ I) ⊗ I)
  η₇ : 𝟙 I ≅ V₇' ≫ V₇
  ρe₁ : assocInv I I I ≫ assoc I I I ≅ V₂
  ρe₂ : 𝟙 (I ⊗ (I ⊗ I)) ≅ V₂
  ρa₁ : 𝟙 ((I ⊗ I) ⊗ I) ≅ V₃
  ρa₂ : assoc I I I ≫ assocInv I I I ≅ V₃
  ρh₁ : 𝟙 ((I ⊗ I) ⊗ I) ≅ V₃
  ρh₂ : (braid I I ⊗ₘ 𝟙 I) ≫ (braidInv I I ⊗ₘ 𝟙 I) ≅ V₃
  ρh'₁ : 𝟙 (I ⊗ (I ⊗ I)) ≅ V₂
  ρh'₂ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ braidInv I I) ≅ V₂
  ρη₁ : 𝟙 (I ⊗ I) ≅ V₄
  ρη₂ : braid I I ≫ braidInv I I ≅ V₄
  ρSS : hexSSrc I I I ≅ assocInv I I I
  ρST : hexSTgt I I I ≅ assocInv I I I
  ρRS : hexRSrc I I I ≅ assoc I I I
  ρRT : hexRTgt I I I ≅ assoc I I I
  ρρ₁ : runit (I ⊗ I) ≅ V₁
  ρρ₂ : assoc I I I ≫ (𝟙 I ⊗ₘ runit I) ≅ V₁
  ρμ₁ : runit I ⊗ₘ 𝟙 I ≅ V₁
  ρμ₂ : assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≅ V₁
  ρla₁ : lunit I ⊗ₘ 𝟙 I ≅ V₁
  ρla₂ : assoc I I I ≫ lunit (I ⊗ I) ≅ V₁
  ρΩ₁ : runit (I ⊗ I) ≅ V₁
  ρΩ₂ : assoc I I I ≫ lunit (I ⊗ I) ≅ V₁
  ρR₁ : (braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ V₁
  ρR₂ : runit (I ⊗ I) ≫ braidInv I I ≅ V₁
  ρRb₁ : (braid I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ V₁
  ρRb₂ : runit (I ⊗ I) ≫ braid I I ≅ V₁
  ρb₁ : (runit I ⊗ₘ 𝟙 I) ≫ braid I I ≅ V₁
  ρb₂ : braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ runit I) ≅ V₁
  ρL₁ : (𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I) ≅ V₅
  ρL₂ : lunit (I ⊗ I) ≫ braidInv I I ≅ V₅
  ρb'₁ : (𝟙 I ⊗ₘ lunit I) ≫ braid I I ≅ V₅
  ρb'₂ : braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ V₅
  ρχ₁ : 𝟙 I ⊗ₘ (braid I I ≫ runit I) ≅ V₅
  ρχ₂ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ V₅
  ρχ'₁ : (braid I I ≫ lunit I) ⊗ₘ 𝟙 I ≅ V₁
  ρχ'₂ : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ V₁
  ρLn₁ : (𝟙 I ⊗ₘ (braid I I ≫ runit I)) ≫ lunit I ≅ V₆
  ρLn₂ : lunit (I ⊗ I) ≫ (braid I I ≫ runit I) ≅ V₆
  ρLL₁ : (𝟙 I ⊗ₘ lunit I) ≫ lunit I ≅ V₆
  ρLL₂ : lunit (I ⊗ I) ≫ lunit I ≅ V₆
  ρRn₁ : ((braid I I ≫ lunit I) ⊗ₘ 𝟙 I) ≫ runit I ≅ V₇
  ρRn₂ : runit (I ⊗ I) ≫ (braid I I ≫ lunit I) ≅ V₇
  ρRR₁ : (runit I ⊗ₘ 𝟙 I) ≫ runit I ≅ V₇
  ρRR₂ : runit (I ⊗ I) ≫ runit I ≅ V₇
  ρθ₁ : runit (I ⊗ I) ≫ lunit I ≅ V₇
  ρθ₂ : runit (I ⊗ I) ≫ runit I ≅ V₇
  ρ₀Φ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ 𝟙 I ⊗ₘ lunit I
  ρ₀Φ' : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit I ⊗ₘ 𝟙 I

variable {B}

namespace RefData

variable (d : RefData B)

/-! ### The forced references of the Φ-chain (the hypotheses `h₁ … h₁₁` of `phi_total`) -/

def phiRef1 : ((𝟙 I ⊗ₘ braid I I) ≫ (assocInv I I I ≫ assoc I I I)) ≫ (𝟙 I ⊗ₘ runit I) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) d.ρe₁) (𝟙 I ⊗ₘ runit I) ≪≫
    ((whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) d.ρe₂) (𝟙 I ⊗ₘ runit I)).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.ρ₀Φ))
def phiRef2 : ((𝟙 I ⊗ₘ braid I I) ≫ (assocInv I I I ≫ ((braid I I ⊗ₘ 𝟙 I) ≫ (braidInv I I ⊗ₘ 𝟙 I)))) ≫ (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) (whiskerLeftIso (assocInv I I I) d.ρh₂)) (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≪≫
    ((whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) (whiskerLeftIso (assocInv I I I) d.ρh₁)) (assoc I I I ≫ (𝟙 I ⊗ₘ runit I))).symm ≪≫
      (BicategoricalCoherence.iso.symm ≪≫ d.phiRef1))
def phiRef3 : hexSSrc I I I ≫ phi3Ctx (B := B) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerRightIso d.ρSS (phi3Ctx (B := B)) ≪≫
    ((whiskerRightIso d.ρST (phi3Ctx (B := B))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phiRef2))
def phiRef4 : hexSSrc I I I ≫ ((braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerLeftIso (hexSSrc I I I) (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) d.ρρ₁) ≪≫
    ((whiskerLeftIso (hexSSrc I I I) (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) d.ρρ₂)).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phiRef3))
def phiRef5 : hexSSrc I I I ≫ (runit (I ⊗ I) ≫ braidInv I I) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerLeftIso (hexSSrc I I I) d.ρR₂ ≪≫
    ((whiskerLeftIso (hexSSrc I I I) d.ρR₁).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phiRef4))
def phiRef6 : hexSSrc I I I ≫ ((assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≫ braidInv I I) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerLeftIso (hexSSrc I I I) (whiskerRightIso d.ρρ₂ (braidInv I I)) ≪≫
    ((whiskerLeftIso (hexSSrc I I I) (whiskerRightIso d.ρρ₁ (braidInv I I))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phiRef5))
def phiRef7 : (assocInv I I I ≫ braid (I ⊗ I) I) ≫ (𝟙 (I ⊗ (I ⊗ I)) ≫ ((𝟙 I ⊗ₘ runit I) ≫ braidInv I I)) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerLeftIso (assocInv I I I ≫ braid (I ⊗ I) I) (whiskerRightIso d.ρe₂ ((𝟙 I ⊗ₘ runit I) ≫ braidInv I I)) ≪≫
    ((whiskerLeftIso (assocInv I I I ≫ braid (I ⊗ I) I) (whiskerRightIso d.ρe₁ ((𝟙 I ⊗ₘ runit I) ≫ braidInv I I))).symm ≪≫
      (BicategoricalCoherence.iso.symm ≪≫ d.phiRef6))
def phiRef8 : assocInv I I I ≫ (((runit I ⊗ₘ 𝟙 I) ≫ braid I I) ≫ braidInv I I) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerLeftIso (assocInv I I I) (whiskerRightIso d.ρb₁ (braidInv I I)) ≪≫
    ((whiskerLeftIso (assocInv I I I) (whiskerRightIso d.ρb₂ (braidInv I I))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phiRef7))
def phiRef9 : (assocInv I I I ≫ (runit I ⊗ₘ 𝟙 I)) ≫ 𝟙 (I ⊗ I) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerLeftIso (assocInv I I I ≫ (runit I ⊗ₘ 𝟙 I)) d.ρη₁ ≪≫
    ((whiskerLeftIso (assocInv I I I ≫ (runit I ⊗ₘ 𝟙 I)) d.ρη₂).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phiRef8))
def phiRef10 : assocInv I I I ≫ (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerLeftIso (assocInv I I I) d.ρμ₂ ≪≫
    ((whiskerLeftIso (assocInv I I I) d.ρμ₁).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phiRef9))
def phiRef11 : 𝟙 (I ⊗ (I ⊗ I)) ≫ (𝟙 I ⊗ₘ lunit I) ≅ 𝟙 I ⊗ₘ lunit I :=
  whiskerRightIso d.ρe₂ (𝟙 I ⊗ₘ lunit I) ≪≫
    ((whiskerRightIso d.ρe₁ (𝟙 I ⊗ₘ lunit I)).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phiRef10))
/-- The forced END reference of `Φ_I` (its target word `U ⊗ L_I` read back to itself). -/
def phiEnd : 𝟙 I ⊗ₘ lunit I ≅ 𝟙 I ⊗ₘ lunit I := BicategoricalCoherence.iso.symm ≪≫ d.phiRef11

/-! ### The forced references of the Φ'-chain -/

def phi'Ref1 : ((braid I I ⊗ₘ 𝟙 I) ≫ (assoc I I I ≫ assocInv I I I)) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit I ⊗ₘ 𝟙 I :=
  whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) d.ρa₂) (lunit I ⊗ₘ 𝟙 I) ≪≫
    ((whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) d.ρa₁) (lunit I ⊗ₘ 𝟙 I)).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.ρ₀Φ'))
def phi'Ref2 : ((braid I I ⊗ₘ 𝟙 I) ≫ (assoc I I I ≫ ((𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ braidInv I I)))) ≫ (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ≅ runit I ⊗ₘ 𝟙 I :=
  whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) (whiskerLeftIso (assoc I I I) d.ρh'₂)) (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ≪≫
    ((whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) (whiskerLeftIso (assoc I I I) d.ρh'₁)) (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I))).symm ≪≫
      (BicategoricalCoherence.iso.symm ≪≫ d.phi'Ref1))
def phi'Ref3 : hexRSrc I I I ≫ phi'3Ctx (B := B) ≅ runit I ⊗ₘ 𝟙 I :=
  whiskerRightIso d.ρRS (phi'3Ctx (B := B)) ≪≫
    ((whiskerRightIso d.ρRT (phi'3Ctx (B := B))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phi'Ref2))
def phi'Ref4 : hexRSrc I I I ≫ ((𝟙 I ⊗ₘ braidInv I I) ≫ (assocInv I I I ≫ (assoc I I I ≫ lunit (I ⊗ I)))) ≅ runit I ⊗ₘ 𝟙 I :=
  whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerLeftIso (assocInv I I I) d.ρla₂)) ≪≫
    ((whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerLeftIso (assocInv I I I) d.ρla₁))).symm ≪≫
      (BicategoricalCoherence.iso.symm ≪≫ d.phi'Ref3))
def phi'Ref5 : hexRSrc I I I ≫ ((𝟙 I ⊗ₘ braidInv I I) ≫ (𝟙 (I ⊗ (I ⊗ I)) ≫ lunit (I ⊗ I))) ≅ runit I ⊗ₘ 𝟙 I :=
  whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerRightIso d.ρe₂ (lunit (I ⊗ I)))) ≪≫
    ((whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerRightIso d.ρe₁ (lunit (I ⊗ I))))).symm ≪≫
      (BicategoricalCoherence.iso.symm ≪≫ d.phi'Ref4))
def phi'Ref6 : hexRSrc I I I ≫ (lunit (I ⊗ I) ≫ braidInv I I) ≅ runit I ⊗ₘ 𝟙 I :=
  whiskerLeftIso (hexRSrc I I I) d.ρL₂ ≪≫
    ((whiskerLeftIso (hexRSrc I I I) d.ρL₁).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phi'Ref5))
def phi'Ref7 : (assoc I I I ≫ braid I (I ⊗ I)) ≫ ((lunit I ⊗ₘ 𝟙 I) ≫ braidInv I I) ≅ runit I ⊗ₘ 𝟙 I :=
  whiskerLeftIso (assoc I I I ≫ braid I (I ⊗ I)) (whiskerRightIso d.ρla₁ (braidInv I I)) ≪≫
    ((whiskerLeftIso (assoc I I I ≫ braid I (I ⊗ I)) (whiskerRightIso d.ρla₂ (braidInv I I))).symm ≪≫
      (BicategoricalCoherence.iso.symm ≪≫ d.phi'Ref6))
def phi'Ref8 : assoc I I I ≫ (((𝟙 I ⊗ₘ lunit I) ≫ braid I I) ≫ braidInv I I) ≅ runit I ⊗ₘ 𝟙 I :=
  whiskerLeftIso (assoc I I I) (whiskerRightIso d.ρb'₁ (braidInv I I)) ≪≫
    ((whiskerLeftIso (assoc I I I) (whiskerRightIso d.ρb'₂ (braidInv I I))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phi'Ref7))
def phi'Ref9 : (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ≫ 𝟙 (I ⊗ I) ≅ runit I ⊗ₘ 𝟙 I :=
  whiskerLeftIso (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) d.ρη₁ ≪≫
    ((whiskerLeftIso (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) d.ρη₂).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phi'Ref8))
def phi'Ref10 : runit I ⊗ₘ 𝟙 I ≅ runit I ⊗ₘ 𝟙 I :=
  d.ρμ₁ ≪≫ (d.ρμ₂.symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ d.phi'Ref9))
/-- The forced END reference of `Φ'_I`. -/
def phi'End : runit I ⊗ₘ 𝟙 I ≅ runit I ⊗ₘ 𝟙 I := BicategoricalCoherence.iso.symm ≪≫ d.phi'Ref10

/-! ### The forced references of the top level and of the Ψ-levels (from `Iso.refl` at the base word `R_{I⊗I} ⊙ b ⊙ R_I`) -/

def wRef1 : (assoc I I I ≫ lunit (I ⊗ I)) ≫ (braid I I ≫ runit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerRightIso d.ρΩ₂ (braid I I ≫ runit I) ≪≫
    ((whiskerRightIso d.ρΩ₁ (braid I I ≫ runit I)).symm ≪≫ Iso.refl (runit (I ⊗ I) ≫ (braid I I ≫ runit I)))
def wRef2 : assoc I I I ≫ (lunit (I ⊗ I) ≫ (braid I I ≫ runit I)) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  (α_ (assoc I I I) (lunit (I ⊗ I)) (braid I I ≫ runit I)).symm ≪≫ d.wRef1
def psiRef1 : assoc I I I ≫ ((𝟙 I ⊗ₘ (braid I I ≫ runit I)) ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerLeftIso (assoc I I I) d.ρLn₁ ≪≫ ((whiskerLeftIso (assoc I I I) d.ρLn₂).symm ≪≫ d.wRef2)
def psiRef2 : assoc I I I ≫ (((𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I)) ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerLeftIso (assoc I I I) (whiskerRightIso d.ρχ₂ (lunit I)) ≪≫
    ((whiskerLeftIso (assoc I I I) (whiskerRightIso d.ρχ₁ (lunit I))).symm ≪≫ d.psiRef1)
def psiRef3 : assoc I I I ≫ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerLeftIso (assoc I I I) (whiskerRightIso d.phiEnd (lunit I)) ≪≫
    ((whiskerLeftIso (assoc I I I) (whiskerRightIso d.ρ₀Φ (lunit I))).symm ≪≫ d.psiRef2)
/-- The forced reference of `a ⊙ L_{I⊗I} ⊙ L_I` after `L3 = a ◁ Ψ_I`. -/
def psiEnd : assoc I I I ≫ (lunit (I ⊗ I) ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerLeftIso (assoc I I I) d.ρLL₂ ≪≫ ((whiskerLeftIso (assoc I I I) d.ρLL₁).symm ≪≫ d.psiRef3)
def wRef4 : (assoc I I I ≫ lunit (I ⊗ I)) ≫ lunit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  (α_ (assoc I I I) (lunit (I ⊗ I)) (lunit I)).symm.symm ≪≫ d.psiEnd
def wRef5 : runit (I ⊗ I) ≫ lunit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerRightIso d.ρΩ₁ (lunit I) ≪≫ ((whiskerRightIso d.ρΩ₂ (lunit I)).symm ≪≫ d.wRef4)
/-- The forced reference of the final word `R_{I⊗I} ⊙ R_I` reached along `wL`. -/
def wEndL : runit (I ⊗ I) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) := d.ρθ₂ ≪≫ (d.ρθ₁.symm ≪≫ d.wRef5)

def wRef'1 : (runit (I ⊗ I) ≫ braid I I) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  (α_ (runit (I ⊗ I)) (braid I I) (runit I)).symm.symm ≪≫ Iso.refl (runit (I ⊗ I) ≫ (braid I I ≫ runit I))
def wRef'2 : ((braid I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerRightIso d.ρRb₁ (runit I) ≪≫ ((whiskerRightIso d.ρRb₂ (runit I)).symm ≪≫ (wRef'1 (B := B)))
def wRef'3 : (braid I I ⊗ₘ 𝟙 I) ≫ (runit (I ⊗ I) ≫ runit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  (α_ (braid I I ⊗ₘ 𝟙 I) (runit (I ⊗ I)) (runit I)).symm ≪≫ d.wRef'2
def wRef'4 : (braid I I ⊗ₘ 𝟙 I) ≫ (runit (I ⊗ I) ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) d.ρθ₁ ≪≫ ((whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) d.ρθ₂).symm ≪≫ d.wRef'3)
def wRef'5 : ((braid I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I)) ≫ lunit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  (α_ (braid I I ⊗ₘ 𝟙 I) (runit (I ⊗ I)) (lunit I)).symm.symm ≪≫ d.wRef'4
def wRef'6 : (runit (I ⊗ I) ≫ braid I I) ≫ lunit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerRightIso d.ρRb₂ (lunit I) ≪≫ ((whiskerRightIso d.ρRb₁ (lunit I)).symm ≪≫ d.wRef'5)
def wRef'7 : runit (I ⊗ I) ≫ (braid I I ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  (α_ (runit (I ⊗ I)) (braid I I) (lunit I)).symm ≪≫ d.wRef'6
def psi'Ref1 : ((braid I I ≫ lunit I) ⊗ₘ 𝟙 I) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) := d.ρRn₁ ≪≫ (d.ρRn₂.symm ≪≫ d.wRef'7)
def psi'Ref2 : ((braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I)) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerRightIso d.ρχ'₂ (runit I) ≪≫ ((whiskerRightIso d.ρχ'₁ (runit I)).symm ≪≫ d.psi'Ref1)
def psi'Ref3 : (runit I ⊗ₘ 𝟙 I) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) :=
  whiskerRightIso d.phi'End (runit I) ≪≫ ((whiskerRightIso d.ρ₀Φ' (runit I)).symm ≪≫ d.psi'Ref2)
/-- The forced reference of the final word `R_{I⊗I} ⊙ R_I` reached along `wR`. -/
def wEndR : runit (I ⊗ I) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I) := d.ρRR₂ ≪≫ (d.ρRR₁.symm ≪≫ d.psi'Ref3)

/-! ### The sums and the mismatch class -/

/-- The eleven letter classes of `Φ_I` at the references of `d` (the right-hand side of `phi_total`). -/
def SigmaPhi : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  (autTransport ubCounit (relClass d.ε₂ d.ρe₁ d.ρe₂ (assocCounit I I I))).symm ≪≫
    autTransport ubCounit (autTransport (assocCounit I I I) (relClass d.ε₃ d.ρh₁ d.ρh₂ (whiskerRightEquivUnit (braidUnit I I) I))) ≪≫
    (sHat d.ρSS d.ρST).symm ≪≫
    (autTransport hexSSrcCounit (autTransport bInvUCounit (relClass d.ε₁ d.ρρ₁ d.ρρ₂ (rightTwoUnitor I I)))).symm ≪≫
    autTransport hexSSrcCounit (relClass d.ε₁ d.ρR₁ d.ρR₂ (runitNat (braidInv I I))) ≪≫
    autTransport hexSSrcCounit (relClass d.ε₁ d.ρρ₁ d.ρρ₂ (rightTwoUnitor I I)) ≪≫
    autTransport (compCounit (assocCounit I I I) (braidUnit (I ⊗ I) I).symm) (relClass d.ε₂ d.ρe₁ d.ρe₂ (assocCounit I I I)) ≪≫
    autTransport (assocCounit I I I) (relClass d.ε₁ d.ρb₁ d.ρb₂ (braidNat (runit I) (𝟙 I))).symm ≪≫
    autTransport (compCounit (assocCounit I I I) (phi'Counit (B := B))) (relClass d.ε₄ d.ρη₁ d.ρη₂ (braidUnit I I)).symm ≪≫
    autTransport (assocCounit I I I) (relClass d.ε₁ d.ρμ₁ d.ρμ₂ (middleTwoUnitor I I)) ≪≫
    relClass d.ε₂ d.ρe₁ d.ρe₂ (assocCounit I I I)

/-- The ten letter classes of `Φ'_I` (the right-hand side of `phi'_total`). -/
def SigmaPhi' : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  autTransport buCounit (relClass d.ε₃ d.ρa₁ d.ρa₂ (assocUnit I I I)) ≪≫
    autTransport buCounit (autTransport (assocUnit I I I).symm (relClass d.ε₂ d.ρh'₁ d.ρh'₂ (whiskerLeftEquivUnit I (braidUnit I I)))) ≪≫
    (rHat d.ρRS d.ρRT).symm ≪≫
    autTransport hexRSrcCounit (autTransport ubInvCounit (autTransport (assocCounit I I I) (relClass d.ε₁ d.ρla₁ d.ρla₂ (leftTwoUnitor I I)))) ≪≫
    autTransport hexRSrcCounit (autTransport ubInvCounit (relClass d.ε₂ d.ρe₁ d.ρe₂ (assocCounit I I I))) ≪≫
    autTransport hexRSrcCounit (relClass d.ε₅ d.ρL₁ d.ρL₂ (lunitNat (braidInv I I))) ≪≫
    (autTransport (compCounit (assocUnit I I I).symm (braidUnit I (I ⊗ I)).symm) (relClass d.ε₁ d.ρla₁ d.ρla₂ (leftTwoUnitor I I))).symm ≪≫
    autTransport (assocUnit I I I).symm (relClass d.ε₅ d.ρb'₁ d.ρb'₂ (braidNat (𝟙 I) (lunit I))).symm ≪≫
    autTransport (compCounit (assocUnit I I I).symm (phiCounit (B := B))) (relClass d.ε₄ d.ρη₁ d.ρη₂ (braidUnit I I)).symm ≪≫
    (relClass d.ε₁ d.ρμ₁ d.ρμ₂ (middleTwoUnitor I I)).symm

/-- The class of `a ◁ Ψ_I` (the right-hand side of `psi_total`). -/
def SigmaPsi : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  (trA (relClass d.ε₆ d.ρLn₁ d.ρLn₂ (lunitNat (braid I I ≫ runit I)))).symm ≪≫
    trA (relClass d.ε₅ d.ρχ₁ d.ρχ₂ (braidUnitUChi I)) ≪≫ trA d.SigmaPhi ≪≫ trA (relClass d.ε₆ d.ρLL₁ d.ρLL₂ (lunitNat (lunit I)))

/-- The class of `Ψ'_I` (the right-hand side of `psi'_total`). -/
def SigmaPsi' : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  (relClass d.ε₇ d.ρRn₁ d.ρRn₂ (runitNat (braid I I ≫ lunit I))).symm ≪≫ relClass d.ε₁ d.ρχ'₁ d.ρχ'₂ (braidUnitZetaChi I) ≪≫
    d.SigmaPhi' ≪≫ relClass d.ε₇ d.ρRR₁ d.ρRR₂ (runitNat (runit I))

/-- The letter class of `θ₃ = unitorsAgreeStep₃` at the references of `d`. -/
def thetaHat : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) := relClass d.ε₇ d.ρθ₁ d.ρθ₂ (unitorsAgreeStep₃ (B := B))

/-- **The mismatch class** `m = cl((ρ₆R)⁻¹ ; ρ₆L)` of the two forced references of the final word `R_{I⊗I} ⊙ R_I`: the holonomy of the loop of
references (PLAN §7). -/
def mW : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) := relClass (wCounit (B := B)) d.wEndR d.wEndL (Iso.refl (runit (I ⊗ I) ≫ runit I))

/-! ### The totals over `d` -/

theorem phi_total_d : relClass (phiCounit (B := B)) d.ρ₀Φ d.phiEnd (braidUnitUPhiIso I) = d.SigmaPhi :=
  phi_total d.ε₁ d.η₁ d.ε₂ d.η₂ d.ε₃ d.η₃ d.ε₄ d.η₄ d.ρe₁ d.ρe₂ d.ρh₁ d.ρh₂ d.ρSS d.ρST d.ρρ₁ d.ρρ₂ d.ρR₁ d.ρR₂ d.ρb₁ d.ρb₂ d.ρη₁ d.ρη₂ d.ρμ₁ d.ρμ₂
    d.ρ₀Φ d.phiRef1 d.phiRef2 d.phiRef3 d.phiRef4 d.phiRef5 d.phiRef6 d.phiRef7 d.phiRef8 d.phiRef9 d.phiRef10 d.phiRef11
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem phi'_total_d : relClass (phi'Counit (B := B)) d.ρ₀Φ' d.phi'End (braidUnitZetaPhiIso I) = d.SigmaPhi' :=
  phi'_total d.ε₁ d.η₁ d.ε₂ d.η₂ d.ε₃ d.η₃ d.ε₄ d.η₄ d.ε₅ d.η₅ d.ρa₁ d.ρa₂ d.ρh'₁ d.ρh'₂ d.ρRS d.ρRT d.ρla₁ d.ρla₂ d.ρe₁ d.ρe₂ d.ρL₁ d.ρL₂
    d.ρb'₁ d.ρb'₂ d.ρη₁ d.ρη₂ d.ρμ₁ d.ρμ₂ d.ρ₀Φ' d.phi'Ref1 d.phi'Ref2 d.phi'Ref3 d.phi'Ref4 d.phi'Ref5 d.phi'Ref6 d.phi'Ref7 d.phi'Ref8
    d.phi'Ref9 d.phi'Ref10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem psi_total_d :
    relClass (wCounit (B := B)) d.wRef2 d.psiEnd (whiskerLeftIso (assoc I I I) (braidUnitUPsiIso I)) = d.SigmaPsi :=
  psi_total d.ε₆ d.η₆ d.ε₅ d.η₅ d.ρLn₁ d.ρLn₂ d.ρχ₁ d.ρχ₂ d.ρLL₁ d.ρLL₂ d.ρ₀Φ d.phiEnd d.SigmaPhi d.phi_total_d d.wRef2 d.psiRef1 d.psiRef2
    d.psiRef3 d.psiEnd rfl rfl rfl rfl

theorem psi'_total_d : relClass (wCounit (B := B)) d.wRef'7 d.wEndR (braidUnitZetaPsiIso I) = d.SigmaPsi' :=
  psi'_total d.ε₇ d.η₇ d.ε₁ d.η₁ d.ρRn₁ d.ρRn₂ d.ρχ'₁ d.ρχ'₂ d.ρRR₁ d.ρRR₂ d.ρ₀Φ' d.phi'End d.SigmaPhi' d.phi'_total_d d.wRef'7 d.psi'Ref1
    d.psi'Ref2 d.psi'Ref3 d.wEndR rfl rfl rfl rfl

open scoped Cattrace.Bicategory.AutId in
/-- **(W) ⟺ (M) over bundled reference data**: `braidUnitAgreeW B ↔ Σ_Ψ + θ̂₃ + tr_{b⊗U}(θ̂₃) − Σ_Ψ' − m = 0` (`braidUnitAgreeW_iff_M` with the
forced references of `d`). -/
theorem braidUnitAgreeW_iff_M_d :
    braidUnitAgreeW B ↔ d.SigmaPsi + d.thetaHat + autTransport buCounit d.thetaHat - d.SigmaPsi' - d.mW = 0 :=
  braidUnitAgreeW_iff_M d.ε₁ d.η₁ d.ε₇ d.η₇ d.ρΩ₁ d.ρΩ₂ d.ρθ₁ d.ρθ₂ d.ρRb₁ d.ρRb₂ d.wRef1 d.wRef2 d.psiEnd d.wRef4 d.wRef5 d.wEndL
    (wRef'1 (B := B)) d.wRef'2 d.wRef'3 d.wRef'4 d.wRef'5 d.wRef'6 d.wRef'7 d.wEndR d.SigmaPsi d.SigmaPsi' d.psi_total_d d.psi'_total_d
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end RefData

/-! ### The canonical transport `tr_a` is additive (for `abel`) -/

open scoped Cattrace.Bicategory.AutId in
theorem trA_add (u v : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I))) : trA (u + v) = trA u + trA v := autTransport_add _ u v
open scoped Cattrace.Bicategory.AutId in
theorem trA_neg (u : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I))) : trA (-u) = -trA u := autTransport_neg _ u
open scoped Cattrace.Bicategory.AutId in
theorem trA_zero : trA (0 : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I))) = 0 := autTransport_zero _

/-! ### The canonical stock (BU's `LetterStock`) as reference data, and the WRITTEN (M) -/

section Stock
open LetterStock

-- (`unitObj B` spelled out: a local notation naming a section variable is not available inside a `variable` command)
variable (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B))
  (b₂a : braid (unitObj B ⊗ unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))
  (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B))

/-- **The canonical stock as reference data**: BU's `LetterStock` bases, units and references (its module docstring is the field → name table),
the equivalence data self-referenced on the identity bases `(𝟙, λ_ (𝟙 _))`. -/
def stockData : RefData B where
  V₁ := runit (I ⊗ I)
  V₁' := runitInv (I ⊗ I)
  ε₁ := runitIICounit
  η₁ := runitIIUnit
  V₂ := 𝟙 _
  V₂' := 𝟙 _
  ε₂ := λ_ (𝟙 _)
  η₂ := (λ_ (𝟙 _)).symm
  V₃ := 𝟙 _
  V₃' := 𝟙 _
  ε₃ := λ_ (𝟙 _)
  η₃ := (λ_ (𝟙 _)).symm
  V₄ := 𝟙 _
  V₄' := 𝟙 _
  ε₄ := λ_ (𝟙 _)
  η₄ := (λ_ (𝟙 _)).symm
  V₅ := lunit (I ⊗ I)
  V₅' := lunitInv (I ⊗ I)
  ε₅ := lunitIICounit
  η₅ := lunitIIUnit
  V₆ := lunit (I ⊗ I) ≫ runit I
  V₆' := runitInv I ≫ lunitInv (I ⊗ I)
  ε₆ := baseLRCounit
  η₆ := baseLRUnit
  V₇ := runit (I ⊗ I) ≫ runit I
  V₇' := runitInv I ≫ runitInv (I ⊗ I)
  ε₇ := baseRRCounit
  η₇ := baseRRUnit
  ρe₁ := assocCounit I I I ≪≫ Iso.refl _
  ρe₂ := Iso.refl _
  ρa₁ := Iso.refl _
  ρa₂ := (assocUnit I I I).symm ≪≫ Iso.refl _
  ρh₁ := Iso.refl _
  ρh₂ := (whiskerRightEquivUnit (braidUnit I I) I).symm ≪≫ Iso.refl _
  ρh'₁ := Iso.refl _
  ρh'₂ := (whiskerLeftEquivUnit I (braidUnit I I)).symm ≪≫ Iso.refl _
  ρη₁ := Iso.refl _
  ρη₂ := (braidUnit I I).symm ≪≫ Iso.refl _
  ρSS := refSSrc b₂a
  ρST := refSTgt β
  ρRS := refRSrc b₂'ā
  ρRT := refRTgt β
  ρρ₁ := Iso.refl _
  ρρ₂ := refAUR
  ρμ₁ := refRU
  ρμ₂ := refAUL
  ρla₁ := refLU
  ρla₂ := refAL
  ρΩ₁ := Iso.refl _
  ρΩ₂ := refAL
  ρR₁ := refbInvUR β
  ρR₂ := refRbInv β
  ρRb₁ := refbUR β
  ρRb₂ := refRb β
  ρb₁ := refRUb β
  ρb₂ := refB₂UR b₂a
  ρL₁ := refUbInvL β
  ρL₂ := refLbInv β
  ρb'₁ := refULb β
  ρb'₂ := refB₂'LU b₂'ā
  ρχ₁ := refUbR β
  ρχ₂ := refUbUR β
  ρχ'₁ := refbLU β
  ρχ'₂ := refbULU β
  ρLn₁ := refUbRL β
  ρLn₂ := refLbR β
  ρLL₁ := refULL
  ρLL₂ := refLL
  ρRn₁ := refbLUR β
  ρRn₂ := refRbL β
  ρRR₁ := refRUR
  ρRR₂ := Iso.refl _
  ρθ₁ := refRL
  ρθ₂ := Iso.refl _
  ρ₀Φ := refPhi₀ β
  ρ₀Φ' := refPhi'₀ β

/-- The class of the tensorator `χ = braidUnitUChi I` at the stock (`U ⊗ (b ⊙ R_I) ≅ (U ⊗ b) ⊙ (U ⊗ R_I)`, read to `L_{I⊗I}`). -/
def chiHat : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) := relClass lunitIICounit (refUbR β) (refUbUR β) (braidUnitUChi I)
/-- The class of the tensorator `χ' = braidUnitZetaChi I` at the stock (read to `R_{I⊗I}`). -/
def chiHat' : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) := relClass runitIICounit (refbLU β) (refbULU β) (braidUnitZetaChi I)
/-- The class of `L_{b⊙R_I}` (Ψ1) at the stock (base `L_{I⊗I} ⊙ R_I`). -/
def lHatBR : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I)) := relClass baseLRCounit (refUbRL β) (refLbR β) (lunitNat (braid I I ≫ runit I))
/-- The class of `R_{b⊙L_I}` (Ψ'1) at the stock (base `R_{I⊗I} ⊙ R_I`). -/
def rHatBL : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) := relClass baseRRCounit (refbLUR β) (refRbL β) (runitNat (braid I I ≫ lunit I))
/-- **The mismatch class at the stock**, `m = cl((ρ₆R)⁻¹ ; ρ₆L)`: the holonomy of the loop of stock references at `R_{I⊗I} ⊙ R_I` (C2's object). -/
def mStock : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I) := (stockData β b₂a b₂'ā).mW

open scoped Cattrace.Bicategory.AutId in
/-- **(W) ⟺ (M) at the canonical stock — the written (M)** (to be checked against BU's PLAN.md §12.4):
`braidUnitAgreeW B ↔ −tr_a(L̂_{b⊙R_I}) + tr_a(χ̂) − tr_a(ŝ) + R̂_{b•} − b̂_{(R_I,U)} + tr_a(L̂_{L_I}) + 2·θ̂₃ + R̂_{b⊙L_I} − χ̂' + r̂ − tr_a(L̂_{b•}) + tr_a(b̂_{(U,L_I)}) − R̂_{R_I} − m = 0`
in `Aut(𝟙 ((I⊗I)⊗I))`. The self-referenced equivalence letters and the reference letters `ρ̂, μ̂, λ̂` have vanished (`relClass_self_src/tgt`, BU's
`…_eq_refl`); every context has become `tr_a`, `tr_{a•}` or the identity (`autTransport_A3`, `autTransport_B3`, `trA_trAInv`, `autTransport_bu`);
`Ω̂_I` and `R̂_b` cancelled already in `braidUnitAgreeW_iff_M`. -/
theorem braidUnitAgreeW_iff_M_stock :
    braidUnitAgreeW B ↔
      -trA (lHatBR β) + trA (chiHat β) - trA (sHatOf β b₂a) + rHatBInv β - bHatRU β b₂a + trA lHatLI + (thetaHat₃ + thetaHat₃) +
        rHatBL β - chiHat' β + rHatOf β b₂'ā - trA (lHatBInv β) + trA (bHatUL β b₂'ā) - rHatRI - mStock β b₂a b₂'ā = 0 := by
  rw [(stockData β b₂a b₂'ā).braidUnitAgreeW_iff_M_d]
  apply Iff.of_eq
  congr 1
  simp only [RefData.SigmaPsi, RefData.SigmaPhi, RefData.SigmaPsi', RefData.SigmaPhi', RefData.thetaHat, stockData, mStock, chiHat, chiHat',
    lHatBR, rHatBL, rHatBInv, lHatBInv, bHatRU, bHatUL, lHatLI, rHatRI, thetaHat₃, sHatOf, rHatOf]
  rw [relClass_self_src (λ_ (𝟙 (I ⊗ (I ⊗ I)))) (Iso.refl _) (assocCounit I I I),
    relClass_self_tgt (λ_ (𝟙 ((I ⊗ I) ⊗ I))) (Iso.refl _) (whiskerRightEquivUnit (braidUnit I I) I),
    relClass_self_tgt (λ_ (𝟙 (I ⊗ I))) (Iso.refl _) (braidUnit I I),
    relClass_self_tgt (λ_ (𝟙 ((I ⊗ I) ⊗ I))) (Iso.refl _) (assocUnit I I I),
    relClass_self_tgt (λ_ (𝟙 (I ⊗ (I ⊗ I)))) (Iso.refl _) (whiskerLeftEquivUnit I (braidUnit I I)),
    show relClass runitIICounit (Iso.refl _) refAUR (rightTwoUnitor I I) = Iso.refl _ from rhoHat_eq_refl,
    show relClass runitIICounit refRU refAUL (middleTwoUnitor I I) = Iso.refl _ from muHat_eq_refl,
    show relClass runitIICounit refLU refAL (leftTwoUnitor I I) = Iso.refl _ from lambdaHat_eq_refl]
  simp only [autTransport_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  rw [autTransport_A3 b₂a, autTransport_B3 b₂'ā, autTransport_bu β]
  simp only [trAInv, AutId.trans_eq_add, AutId.symm_eq_neg, AutId.refl_eq_zero, trA_add, trA_neg, autTransport_neg]
  have h1 : trA (autTransport (assocCounit I I I) (relClass runitIICounit (refbInvUR β) (refRbInv β) (runitNat (braidInv I I)))) =
      relClass runitIICounit (refbInvUR β) (refRbInv β) (runitNat (braidInv I I)) := trA_trAInv _
  have h2 : trA (autTransport (assocCounit I I I) (relClass runitIICounit (refRUb β) (refB₂UR b₂a) (braidNat (runit I) (𝟙 I)))) =
      relClass runitIICounit (refRUb β) (refB₂UR b₂a) (braidNat (runit I) (𝟙 I)) := trA_trAInv _
  have h3 : autTransport (assocUnit I I I).symm (relClass lunitIICounit (refULb β) (refB₂'LU b₂'ā) (braidNat (𝟙 I) (lunit I))) =
      trA (relClass lunitIICounit (refULb β) (refB₂'LU b₂'ā) (braidNat (𝟙 I) (lunit I))) := rfl
  rw [h1, h2, h3]
  abel

end Stock

end Cattrace.BraidedMonoidalBicategory
