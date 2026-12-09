import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22AtUnit
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassTransport

/-!
# (H) additively: the class of `D` is the sum of the face classes — region B3c of `lem_braiding_unit_2cells_agree_weak`, part 1

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit`, step 5 (B3c), first part. The output of B3b is `H_class`
(`Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22AtUnit`): for any `β : b_{I,I} ≅ U`, `bb : b_{I⊗I,I⊗I} ≅ U` and inverse data
of the trivialized words `W₁ᵗ`, `W₂ᵗ`, `cl(Dleft β bb) = cl(Dright β bb)` in the abelian group `A = Aut(𝟙 ((I⊗(I⊗I))⊗I))`, where
`Dleft = tR₁⁻¹ ; R6⁻¹ ; … ; R1⁻¹ ; L1 ; tL₁ : W₁ᵗ ≅ W₁ᵗ` and `Dright = tR₂⁻¹ ; R9 ; … ; R15 ; L4⁻¹ ; tL₂ : W₂ᵗ ≅ W₂ᵗ`.

This module performs the additive reading of PLAN.md §11.4 (BU) on these two automorphisms, in its reference-independent part:
**the class of a composite is the sum of the classes of its factors, each read through reference isos `ρ_w : w ≅ W₁ᵗ`
(resp. `W₂ᵗ`) of the intermediate words** (`relClass`, `relClass_trans` of the (EH) brick
`lem_braiding_unit_agree_weak_aut_class_conj_invariant`). `autClass_Dleft_eq_sum`, `autClass_Dright_eq_sum` hold for ANY choice of
the references; the choice (β- and bb-trivialisations of the braiding letters, counits of `a`, the constraints `χ`, `ι`, and the faces
`R1`, `R15` themselves for the pentagonator-shaped steps `P'' → W₁ᵗ`, `Q'' → W₂ᵗ`) and the evaluation of the face classes — the
hexagon faces L1, L4, R2, R3, R13, R14 as transports of the two unknowns `r̂ = cl R_{I,I,I}`, `ŝ = cl S_{I,I,I}` by
`lem_braiding_unit_agree_weak_hexagon_faces_at_unit` and the transport brick `lem_braiding_unit_agree_weak_aut_class_transport`, the
interchanger R6 by `lem_braiding_unit_agree_weak_braid_interchanger_at_unit`, the `a`-naturality faces as `ι`/`χ`-classes — are the
second part (`B3c_DESIGN.md` in the sandbox of hand BL; the node's `hexR_III_eq_hexS_dressed`).

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Bicategory

variable {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C}

/-- Through the trivial references the relative class of an automorphism is its class. -/
theorem relClass_refl_refl {V : X ⟶ Y} {V' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) (θ : V ≅ V) :
    relClass ε (Iso.refl V) (Iso.refl V) θ = autClass ε θ := by
  unfold relClass
  simp only [Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]

end Cattrace.Bicategory

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-- `Dleft` written out: `tR₁⁻¹ ; R6⁻¹ ; R5⁻¹ ; R4⁻¹ ; R3⁻¹ ; R2⁻¹ ; R1⁻¹ ; L1 ; tL₁`. -/
theorem Dleft_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) :
    Dleft β bb =
      (tR₁ β).symm ≪≫ fR6.symm ≪≫ fR5.symm ≪≫ fR4.symm ≪≫ fR3.symm ≪≫ fR2.symm ≪≫ fR1.symm ≪≫ fL1 ≪≫ tL₁ bb := by
  simp only [Dleft, XR, XL, Iso.trans_symm, Iso.trans_assoc]

/-- `Dright` written out: `tR₂⁻¹ ; R9 ; R10 ; R11 ; R12 ; R13 ; R14 ; R15 ; L4⁻¹ ; tL₂`. -/
theorem Dright_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) :
    Dright β bb =
      (tR₂ β).symm ≪≫ fR9 ≪≫ fR10 ≪≫ fR11 ≪≫ fR12 ≪≫ fR13 ≪≫ fR14 ≪≫ fR15 ≪≫ fL4.symm ≪≫ tL₂ bb := by
  simp only [Dright, YR, YL, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

/-- **The class of `Dleft` is the sum of the classes of its nine factors**, each read through reference isos of the intermediate
words to `W₁ᵗ` (any references: `ρR6 : wR6 ≅ W₁ᵗ`, …, `ρP : P'' ≅ W₁ᵗ`, `ρL1 : wL1 ≅ W₁ᵗ`; `relClass_trans`). -/
theorem autClass_Dleft_eq_sum (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _)
    (ρR6 : wR6 B ≅ wW₁ B) (ρR5 : wR5 B ≅ wW₁ B) (ρR4 : wR4 B ≅ wW₁ B) (ρR3 : wR3 B ≅ wW₁ B)
    (ρR2 : wR2 B ≅ wW₁ B) (ρR1 : wR1 B ≅ wW₁ B) (ρP : wP B ≅ wW₁ B) (ρL1 : wL1 B ≅ wW₁ B) :
    autClass ε₁ (Dleft β bb) =
      relClass ε₁ (Iso.refl _) ρR6 (tR₁ β).symm ≪≫ relClass ε₁ ρR6 ρR5 fR6.symm ≪≫
        relClass ε₁ ρR5 ρR4 fR5.symm ≪≫ relClass ε₁ ρR4 ρR3 fR4.symm ≪≫ relClass ε₁ ρR3 ρR2 fR3.symm ≪≫
        relClass ε₁ ρR2 ρR1 fR2.symm ≪≫ relClass ε₁ ρR1 ρP fR1.symm ≪≫ relClass ε₁ ρP ρL1 fL1 ≪≫
        relClass ε₁ ρL1 (Iso.refl _) (tL₁ bb) := by
  rw [Dleft_eq, ← relClass_refl_refl ε₁, relClass_trans ε₁ (Iso.refl _) ρR6, relClass_trans ε₁ ρR6 ρR5,
    relClass_trans ε₁ ρR5 ρR4, relClass_trans ε₁ ρR4 ρR3, relClass_trans ε₁ ρR3 ρR2, relClass_trans ε₁ ρR2 ρR1,
    relClass_trans ε₁ ρR1 ρP, relClass_trans ε₁ ρP ρL1]

/-- **The class of `Dright` is the sum of the classes of its ten factors**, each read through reference isos of the intermediate
words to `W₂ᵗ` (any references). -/
theorem autClass_Dright_eq_sum (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _)
    (ρR8 : wR8 B ≅ wW₂ B) (ρR9 : wR9 B ≅ wW₂ B) (ρR10 : wR10 B ≅ wW₂ B) (ρR11 : wR11 B ≅ wW₂ B)
    (ρR12 : wR12 B ≅ wW₂ B) (ρR13 : wR13 B ≅ wW₂ B) (ρR14 : wR14 B ≅ wW₂ B) (ρQ : wQ B ≅ wW₂ B)
    (ρL3 : wL3 B ≅ wW₂ B) :
    autClass ε₂ (Dright β bb) =
      relClass ε₂ (Iso.refl _) ρR8 (tR₂ β).symm ≪≫ relClass ε₂ ρR8 ρR9 fR9 ≪≫ relClass ε₂ ρR9 ρR10 fR10 ≪≫
        relClass ε₂ ρR10 ρR11 fR11 ≪≫ relClass ε₂ ρR11 ρR12 fR12 ≪≫ relClass ε₂ ρR12 ρR13 fR13 ≪≫
        relClass ε₂ ρR13 ρR14 fR14 ≪≫ relClass ε₂ ρR14 ρQ fR15 ≪≫ relClass ε₂ ρQ ρL3 fL4.symm ≪≫
        relClass ε₂ ρL3 (Iso.refl _) (tL₂ bb) := by
  rw [Dright_eq, ← relClass_refl_refl ε₂, relClass_trans ε₂ (Iso.refl _) ρR8, relClass_trans ε₂ ρR8 ρR9,
    relClass_trans ε₂ ρR9 ρR10, relClass_trans ε₂ ρR10 ρR11, relClass_trans ε₂ ρR11 ρR12,
    relClass_trans ε₂ ρR12 ρR13, relClass_trans ε₂ ρR13 ρR14, relClass_trans ε₂ ρR14 ρQ, relClass_trans ε₂ ρQ ρL3]

end Cattrace.BraidedMonoidalBicategory.Shuffle22
