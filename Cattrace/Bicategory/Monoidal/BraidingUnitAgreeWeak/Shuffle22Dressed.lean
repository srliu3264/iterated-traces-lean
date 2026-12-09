import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexFacesL
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexFaceR2
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HexFaceR3
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22AFacesLeft
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22AFacesRight
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassAbel

/-!
# (H) in class form: `R_{I,I,I}` against `S_{I,I,I}`, dressed — region B3c, the output of step 5

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c): `hexR_III_eq_hexS_dressed_class`. Stay's axiom (5) at
`I⁴` in the additive reading of `Aut(𝟙 ((I⊗(I⊗I))⊗I))` (`AutClassAbel`): `H_class` says the two sides of the shuffle polytope have
the same class; the sums `autClass_Dleft_eq_sum`, `autClass_Dright_eq_sum` write each side as the sum of its face classes at the
stock references (`Shuffle22Refs`, `Shuffle22HexRefs`); every face class is evaluated —

* the braiding-interchanger face R6 and the six `a`-naturality faces R4, R5, R9–R12 are `0` (`relClass_fR6`, `Shuffle22AFacesLeft`,
  `Shuffle22AFacesRight`); the pentagonator faces R1, R15 are `0` at the routed references (`relClass_fR1_symm`, `relClass_fR15`);
  the trivialisations `tR₁`, `tR₂`, `tL₁`, `tL₂` are `0` (they are the references);
* R2, R3 are `ŝ = sHat (refSSrc b₂a) (refSTgt β)` transported (`relClass_fR2`, `relClass_fR3`); R13, R14 are `−r̂`,
  `r̂ = rHat (refRSrc b₂'ā) (refRTgt β)`, transported (`relClass_fR13`, `relClass_fR14`);
* L1, L4 are the hexagon letters at `(I⊗I,I,I)`, `(I,I,I⊗I)`: `−r̂₂`, `−ŝ₂` transported, plus the junction classes `jP`, `jQ`
  (`relClass_fL1`, `relClass_fL4_symm`); the two α/β junctions `jR3`, `jR12` sit at `wR3`, `wR12` —

and the result is **`r̂` transported into `Aut(𝟙 X₀)` along the two paths of R13, R14, minus `ŝ` along the two paths of R2, R3,
equals the dressing `jR12 − jR3 + jQ − jP + tr(r̂₂) − tr(ŝ₂)`**. The transports are along the paths the faces produce (`a₂ ⊙ L`,
`P₁₄ ⊙ R`, `P₃ ⊙ L`, `R`), with the counits of the unit 1-cells pinned as named definitions (`εRI2`, `εLI2`, `εRI3`, `εLI3`);
moving the four transports to one canonical path `T_W` is `autTransport_eq_of_iso` with stock cells (the next module). `rHatOf β b₂'ā = rHat (refRSrc b₂'ā) (refRTgt β)` and `sHatOf β b₂a = sHat (refSSrc b₂a) (refSTgt β)`
by definition (`HexagonClassesAtUnit`): `hexR_III_eq_hexS_dressed_class_of`.

Hypotheses as everywhere in B3c: `β : b ≅ U`, `bb : b₂₂ ≅ U`, `b₂a : b₂ ≅ a`, `b₂'ā : b₂' ≅ a•` (BU's
`lem_braiding_unit_agree_weak_braid_unit_word_trivialization` instantiates them); the chain counits `ε₁`, `ε₂` and the unit `η₁` of
`H_class`. Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-! ### The pinned counits of the unit 1-cells at the `I⁴` level (named, with their objects written out) -/

/-- Counit of `R_{I⊗(I⊗I)} : (I⊗(I⊗I))⊗I ⟶ I⊗(I⊗I)` (the path of R2). -/
def εRI2 : runit (I ⊗ (I ⊗ I)) ≫ runitInv (I ⊗ (I ⊗ I)) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) :=
  (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (I ⊗ (I ⊗ I))).symm
/-- Counit of `L_{I⊗(I⊗I)} : I⊗(I⊗(I⊗I)) ⟶ I⊗(I⊗I)` (the path of R3). -/
def εLI2 : lunit (I ⊗ (I ⊗ I)) ≫ lunitInv (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ (I ⊗ I))) :=
  (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (I ⊗ (I ⊗ I))).symm
/-- Counit of `R_{(I⊗I)⊗I} : ((I⊗I)⊗I)⊗I ⟶ (I⊗I)⊗I` (the path of R14). -/
def εRI3 : runit ((I ⊗ I) ⊗ I) ≫ runitInv ((I ⊗ I) ⊗ I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) :=
  (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) ((I ⊗ I) ⊗ I)).symm
/-- Counit of `L_{(I⊗I)⊗I} : I⊗((I⊗I)⊗I) ⟶ (I⊗I)⊗I` (the path of R13). -/
def εLI3 : lunit ((I ⊗ I) ⊗ I) ≫ lunitInv ((I ⊗ I) ⊗ I) ≅ 𝟙 (I ⊗ ((I ⊗ I) ⊗ I)) :=
  (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) ((I ⊗ I) ⊗ I)).symm

/-- **(H) in class form, dressed.** In `Aut(𝟙 ((I⊗(I⊗I))⊗I))`, with `r̂ = rHat (refRSrc b₂'ā) (refRTgt β)` and
`ŝ = sHat (refSSrc b₂a) (refSTgt β)`:
`tr_{a₂}(tr_L r̂) + tr_{P₁₄}(tr_R r̂) − tr_{P₃}(tr_L ŝ) − tr_R ŝ = jR12 − jR3 + jQ − jP + tr_{a•⊗U}(r̂₂) − tr_{a₂⊙(U⊗a)}(ŝ₂)`. -/
theorem hexR_III_eq_hexS_dressed_class (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    (b₂a : Lb₂ B ≅ La B) (b₂'ā : Lb₂' B ≅ Lā B)
    {W₁' W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) (η₁ : 𝟙 _ ≅ W₁' ≫ wW₁ B) (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    autTransport εC2 (autTransport εLI3 (rHat (refRSrc b₂'ā) (refRTgt β))) +
      autTransport εP₁₄ (autTransport εRI3 (rHat (refRSrc b₂'ā) (refRTgt β))) -
      autTransport εP₃ (autTransport εLI2 (sHat (refSSrc b₂a) (refSTgt β))) -
      autTransport εRI2 (sHat (refSSrc b₂a) (refSTgt β)) =
    jR12 β ε₂ - jR3 β ε₁ + jQ b₂'ā ε₂ - jP b₂a ε₁ +
      autTransport (whiskerRightEquivCounit (assocCounit I I I) I) (rHat₂ b₂a bb) -
      autTransport (compCounit εC2 εUa) (sHat₂ b₂'ā bb) := by
  have hH := H_class β bb ε₁ η₁ ε₂
  rw [autClass_Dleft_eq_sum β bb ε₁ (tR₁ β) (refR5 β) (refR4 β) (refR3 β) (ρR2 β b₂a) (ρR1 b₂a) (ρP b₂a) (tL₁ bb),
    autClass_Dright_eq_sum β bb ε₂ (tR₂ β) (refR9 β) (refR10 β) (refR11 β) (refR12 β) (ρR13 β b₂'ā) (ρR14 b₂'ā)
      (ρQ b₂'ā) (tL₂ bb)] at hH
  -- the trivialisations are the references
  have t1 : relClass ε₁ (Iso.refl _) (tR₁ β) (tR₁ β).symm = Iso.refl _ := by
    have h := relClass_self_tgt ε₁ (Iso.refl (wW₁ B)) (tR₁ β).symm
    simpa only [Iso.symm_symm_eq, Iso.trans_refl] using h
  have t9 : relClass ε₁ (tL₁ bb) (Iso.refl _) (tL₁ bb) = Iso.refl _ := by
    have h := relClass_self_src ε₁ (Iso.refl (wW₁ B)) (tL₁ bb)
    simpa only [Iso.trans_refl] using h
  have s1 : relClass ε₂ (Iso.refl _) (tR₂ β) (tR₂ β).symm = Iso.refl _ := by
    have h := relClass_self_tgt ε₂ (Iso.refl (wW₂ B)) (tR₂ β).symm
    simpa only [Iso.symm_symm_eq, Iso.trans_refl] using h
  have s10 : relClass ε₂ (tL₂ bb) (Iso.refl _) (tL₂ bb) = Iso.refl _ := by
    have h := relClass_self_src ε₂ (Iso.refl (wW₂ B)) (tL₂ bb)
    simpa only [Iso.trans_refl] using h
  -- the junctions at wR3 and wR12
  have t5 : relClass ε₁ (refR3 β) (ρR2 β b₂a) fR3.symm =
      jR3 β ε₁ ≪≫ relClass ε₁ (ρR3α β) (ρR2 β b₂a) fR3.symm := by
    have h := relClass_trans ε₁ (refR3 β) (ρR3α β) (ρR2 β b₂a) (Iso.refl _) fR3.symm
    rw [Iso.refl_trans] at h
    exact h
  have s6 : relClass ε₂ (refR12 β) (ρR13 β b₂'ā) fR13 =
      jR12 β ε₂ ≪≫ relClass ε₂ (ρR12α β) (ρR13 β b₂'ā) fR13 := by
    have h := relClass_trans ε₂ (refR12 β) (ρR12α β) (ρR13 β b₂'ā) (Iso.refl _) fR13
    rw [Iso.refl_trans] at h
    exact h
  -- the hexagon faces, their transports through the pinned counits
  have h2 : relClass ε₁ (ρR1 b₂a) (ρR2 β b₂a) fR2 = autTransport εRI2 (sHat (refSSrc b₂a) (refSTgt β)) :=
    relClass_fR2 β b₂a ε₁
  have h3 : relClass ε₁ (ρR2 β b₂a) (ρR3α β) fR3 =
      autTransport εP₃ (autTransport εLI2 (sHat (refSSrc b₂a) (refSTgt β))) :=
    relClass_fR3 β b₂a ε₁
  have h13 : relClass ε₂ (ρR12α β) (ρR13 β b₂'ā) fR13 =
      autTransport εC2 (autTransport εLI3 (rHat (refRSrc b₂'ā) (refRTgt β))).symm :=
    relClass_fR13 β b₂'ā ε₂
  have h14 : relClass ε₂ (ρR13 β b₂'ā) (ρR14 b₂'ā) fR14 =
      autTransport εP₁₄ (autTransport εRI3 (rHat (refRSrc b₂'ā) (refRTgt β))).symm :=
    relClass_fR14 β b₂'ā ε₂
  -- evaluate every face
  rw [t1, relClass_fR6 β ε₁, relClass_symm ε₁ (refR4 β) (refR5 β) fR5, relClass_fR5 β ε₁,
    relClass_symm ε₁ (refR3 β) (refR4 β) fR4, relClass_fR4 β ε₁, t5, relClass_symm ε₁ (ρR2 β b₂a) (ρR3α β) fR3,
    h3, relClass_symm ε₁ (ρR1 b₂a) (ρR2 β b₂a) fR2, h2,
    relClass_fR1_symm b₂a ε₁, relClass_fL1 b₂a bb ε₁, t9,
    s1, relClass_fR9 β ε₂, relClass_fR10 β ε₂, relClass_fR11 β ε₂, relClass_fR12 β ε₂, s6,
    h13, h14, relClass_fR15 b₂'ā ε₂, relClass_fL4_symm b₂'ā bb ε₂, s10] at hH
  -- to the additive group and rearrange
  simp only [AutId.trans_eq_add, AutId.symm_eq_neg, AutId.refl_eq_zero, autTransport_neg] at hH
  rw [← sub_eq_zero] at hH
  rw [← sub_eq_zero]
  convert hH using 1
  abel

/-- The same with the letter classes written as `rHatOf β b₂'ā`, `sHatOf β b₂a` (the names of `HexagonClassesAtUnit` and
`LetterStock`). -/
theorem hexR_III_eq_hexS_dressed_class_of (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    (b₂a : Lb₂ B ≅ La B) (b₂'ā : Lb₂' B ≅ Lā B)
    {W₁' W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) (η₁ : 𝟙 _ ≅ W₁' ≫ wW₁ B) (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    autTransport εC2 (autTransport εLI3 (rHatOf β b₂'ā)) + autTransport εP₁₄ (autTransport εRI3 (rHatOf β b₂'ā)) -
      autTransport εP₃ (autTransport εLI2 (sHatOf β b₂a)) - autTransport εRI2 (sHatOf β b₂a) =
    jR12 β ε₂ - jR3 β ε₁ + jQ b₂'ā ε₂ - jP b₂a ε₁ +
      autTransport (whiskerRightEquivCounit (assocCounit I I I) I) (rHat₂ b₂a bb) -
      autTransport (compCounit εC2 εUa) (sHat₂ b₂'ā bb) :=
  hexR_III_eq_hexS_dressed_class β bb b₂a b₂'ā ε₁ η₁ ε₂

end Cattrace.BraidedMonoidalBicategory.Shuffle22
