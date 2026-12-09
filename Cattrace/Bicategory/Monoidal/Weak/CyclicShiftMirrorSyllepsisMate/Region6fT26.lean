import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT26fp
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT18

/-!
# Region 6f (mirror), Θ-half, Stage 3, part 26 — (Θ-headᵐ): `Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Reduce₀ᵐ`

Head module of the family Region6fT26aa… (G1 hand BB2, 2026-12-02; statement stub by hand CR). Part module of
`lem_cyclic_shift_braiding_syllepsis_compat_mirror` (the mirror kit). `thetaHeadMirror_eq_reduce₀` is the hypothesis `hH` of
`middleThetaMirror_eq_canon_of_halves'` (mirror Region6fT18): the head of the mirror Θ middle behind the dressing, followed by `Ωᵐ`, is the
canonical reduction `cyclicShiftMirrorReduce₀` (= `cyclicShiftMirrorFrame₀ ≪≫ Step1ᵐ ≪≫ … ≪≫ Step6ᵐ`) of the mirror `Word₀` to the mirror
minimal word. The lower twin is `thetaHead_eq_reduce₀` (lower Region6fT27p).

Proof (one run of the chain engine on the mirror statement, the parts Region6fT26aa… of this directory): stage (i)–(iii)
`dressing₀_headThetaMirror₁₀_eq₃ : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadM₃` (the far move of the dressing against Γ′ᵐ's, the
window lemma `kybSecondR_tensorRight_block_window`, the junction with Frame₀ᵐ, r1ᵐ, r2ᵐ by SL-mid); stage (iv)
`dressing₀_headThetaMirror₁₀_omega_eq : Dᵐ₀ ≪≫ HeadΘᵐ₁₀ ≪≫ Ωᵐ = Frame₀ᵐ ≪≫ Step1ᵐ ≪≫ Step2ᵐ ≪≫ HeadE₁` (the three slides of `R` across the
block in elementary cells: `braidNatR_assoc_eq_free`, `braidNatR_assocInv_symm_eq_free`, `whiskerNatLeft_braidNatFstViaBreenR_eq`; SL-mid in
its `a•` form); stage (v) `headE₁Mirror_eq_steps : HeadE₁ = Step3ᵐ ≪≫ Step4ᵐ ≪≫ Step5ᵐ ≪≫ Step6ᵐ` (KYB′#2ᵐ
`braid_killR_through_yangBaxter_second_eq_tensorLeft`, SL-L `whiskerLeftEquivCounit_nested_eq`, FNᵐ
`braid_kill_through_interchange_right_eq`). Here the three are composed; `cyclicShiftMirrorReduce₀` and the copy
`cyclicShiftMirrorThetaStep6E` of its last step unfold by definition.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Θ-headᵐ)** — the hypothesis `hH` of `middleThetaMirror_eq_canon_of_halves'`: the head of the mirror Θ middle behind the dressing,
followed by `Ωᵐ`, is the canonical reduction of the mirror `Word₀` to the mirror minimal word. -/
theorem thetaHeadMirror_eq_reduce₀ (R R' S S' : B) :
    cyclicShiftMirrorDressing₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftMirrorThetaOmega R R' S S' =
      cyclicShiftMirrorReduce₀ R R' S S' :=
  (dressing₀_headThetaMirror₁₀_omega_eq R R' S S').trans
    (congrArg (fun x => cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step1 R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step2 R R' S S' ≪≫ x)
      (headE₁Mirror_eq_steps R R' S S'))

end BraidedMonoidalBicategory
end Cattrace
