import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Bridges

/-!
# `lem_left_composite_eq_3_fold_twisting`, the opening bridge (F1)/(F3)/(F4), part 1 of 4

The identity `leftComposite_opening` of `Bridges` (the left side `κ_csh ; (θ1 ▷ Q) ; (ι ▷ Q) ; A3-open` against the right side
`twistStage1 ; gamma1Stage1 ; C1-open⁻¹ ; (△* ⊗ U)⁻¹ ; π₀` on the slot) is proved by bringing both sides to one `⊗≫` normal form `C`:
`X_{(M ⊙ N) ⊙ P}` split, the left part `L` (split `X_{M ⊙ N}`, insert `δ ⊗ U` after `X_M`, open it, insert `T ⊗ U` after `X_N`, open it)
whiskered by `X_P ⊙ C*`, then `Z₀ = b ⊙ E_x ⊙ E*_8 ⊙ b'` inserted on the pair by `π₀`. Each step is one `bicategory` normalisation or
one rewrite by a core lemma or by the interchange law (`congrArg` on the explicit context, which keeps the elaboration cheap);
the steps are separate theorems so that each stays within the default heartbeat budget, in four parts of at most about 15 s.
This part: the left side opened (L1) and the first triangle's core (`leftComposite_insertD1_core`, L2).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- (L1) The left side opened: `κ_csh`'s cells, `(θ1)` as `⟨M ◁ (l°⁻¹ ; △ ▷ N)⟩`, `ι`'s splittings and insertions, `S` opened,
all whiskered by `Q = E*_8 ⊙ b' ⊙ X_P ⊙ C*_2`, as one `⊗≫`-chain with the first triangle's cells grouped. -/
theorem leftComposite_opening_L1 : d.kappaCsh (M ≫ N) P ≫ ((pentLTheta1 d M N).hom ▷ pentLQplus d M N P) ≫ ((pentLIota d M N P).hom ▷ pentLQplus d M N P) ≫ (pentLA3Open d M N P).hom = 𝟙 (d.coev ≫ ((((M ≫ N) ≫ P) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ d.coev ◁ ((tensorRightComp (M ≫ N) P d.dual).inv ▷ d.coevDual) ⊗≫
          d.coev ◁ (((M ≫ N) ⊗ₘ 𝟙 d.dual) ◁ (pentLPiZ0 d ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
          d.coev ◁ (((tensorFun B).map₂ ((M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M (d.T ≫ N) d.dual).inv ≫
            (M ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp d.T N d.dual).inv ≫ (M ⊗ₘ 𝟙 d.dual) ◁ ((tensorRightIso₁₁ ((ρ_ d.T).symm ≪≫ whiskerLeftIso d.T d.triangleStarIso) d.dual).hom ▷ (N ⊗ₘ 𝟙 d.dual))) ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ◁ (((N ⊗ₘ 𝟙 d.dual) ◁ (triangleTensor d).hom) ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((tensorRightComp d.T d.TStar d.dual).inv ≫ (lowerTriangleOpen d d.dual).hom ▷ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ (upperTriangleOpen d d.dual).hom) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lowerTriangleOpen d d.dual).hom ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))))))) ⊗≫ 𝟙 (twistC1Slot d M N P (pentLZ0 d)) := by
  simp only [pentLIota, pentLA3Open, pentLSOpen, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.hom, Iso.refl_hom]
  rw [eqToHom_sh_comp, whiskerLeft_eqToHom_dsh_comp]
  dsimp only [kappaCsh, pentLTheta1_hom, sh_map, pentLQplus, dsh_obj, pentLPiZ0]
  bicategory

/-- (L2) The first triangle's cells replaced by `twistStage1`'s (`leftComposite_insertD1_core`). -/
theorem leftComposite_opening_L2 : 𝟙 (d.coev ≫ ((((M ≫ N) ≫ P) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ d.coev ◁ ((tensorRightComp (M ≫ N) P d.dual).inv ▷ d.coevDual) ⊗≫
          d.coev ◁ (((M ≫ N) ⊗ₘ 𝟙 d.dual) ◁ (pentLPiZ0 d ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
          d.coev ◁ (((tensorFun B).map₂ ((M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M (d.T ≫ N) d.dual).inv ≫
            (M ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp d.T N d.dual).inv ≫ (M ⊗ₘ 𝟙 d.dual) ◁ ((tensorRightIso₁₁ ((ρ_ d.T).symm ≪≫ whiskerLeftIso d.T d.triangleStarIso) d.dual).hom ▷ (N ⊗ₘ 𝟙 d.dual))) ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ◁ (((N ⊗ₘ 𝟙 d.dual) ◁ (triangleTensor d).hom) ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((tensorRightComp d.T d.TStar d.dual).inv ≫ (lowerTriangleOpen d d.dual).hom ▷ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ (upperTriangleOpen d d.dual).hom) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lowerTriangleOpen d d.dual).hom ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))))))) ⊗≫ 𝟙 (twistC1Slot d M N P (pentLZ0 d)) = 𝟙 (d.coev ≫ ((((M ≫ N) ≫ P) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ d.coev ◁ ((tensorRightComp (M ≫ N) P d.dual).inv ▷ d.coevDual) ⊗≫
          d.coev ◁ (((M ≫ N) ⊗ₘ 𝟙 d.dual) ◁ (pentLPiZ0 d ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
          d.coev ◁ (((tensorRightComp M N d.dual).inv ≫ (M ⊗ₘ 𝟙 d.dual) ◁ ((λ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ (twistDeltaTensor d).hom ▷ (N ⊗ₘ 𝟙 d.dual))) ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ◁ (((N ⊗ₘ 𝟙 d.dual) ◁ (triangleTensor d).hom) ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((tensorRightComp d.T d.TStar d.dual).inv ≫ (lowerTriangleOpen d d.dual).hom ▷ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ (upperTriangleOpen d d.dual).hom) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lowerTriangleOpen d d.dual).hom ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))))))) ⊗≫ 𝟙 (twistC1Slot d M N P (pentLZ0 d)) :=
  congrArg (fun (z : ((M ≫ N) ⊗ₘ 𝟙 d.dual) ⟶ (M ⊗ₘ 𝟙 d.dual) ≫ (((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual))) => 𝟙 (d.coev ≫ ((((M ≫ N) ≫ P) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫ d.coev ◁ ((tensorRightComp (M ≫ N) P d.dual).inv ▷ d.coevDual) ⊗≫
          d.coev ◁ (((M ≫ N) ⊗ₘ 𝟙 d.dual) ◁ (pentLPiZ0 d ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
          d.coev ◁ (z ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ◁ (((N ⊗ₘ 𝟙 d.dual) ◁ (triangleTensor d).hom) ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((tensorRightComp d.T d.TStar d.dual).inv ≫ (lowerTriangleOpen d d.dual).hom ▷ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ (upperTriangleOpen d d.dual).hom) ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
          d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lowerTriangleOpen d d.dual).hom ▷ (pentLZ0 d ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))))))) ⊗≫ 𝟙 (twistC1Slot d M N P (pentLZ0 d))) (leftComposite_insertD1_core d M N)

end TwoDualizableData

end Cattrace
