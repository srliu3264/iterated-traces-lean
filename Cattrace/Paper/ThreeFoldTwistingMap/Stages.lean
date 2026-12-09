import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage2
import Cattrace.Paper.ThreeFoldTwistingGamma1.Words
import Cattrace.Paper.ThreeFoldTwistingGamma2.Stage2
import Cattrace.Paper.ThreeFoldTwistingGamma2.Words
import Cattrace.Paper.PenumbraFunctorsB

/-!
# The five stages of the 3-fold twisting map `τ_{M,N,P}` (`def_3_fold_twisting_map`), the part module `Stages`

The `section Stages` of `Cattrace.Paper.ThreeFoldTwistingMap` (l. 41–118 of the library text, md5 `30c172d6a0dd7e8f5d98f7e2b06e2777`),
moved here BYTE FOR BYTE by the next in-place set (`coord/changes/next_inplace_set.md`, row S; SHEAF G4 hand S1, 2026-11-15T08:57:14Z): the twelve
declarations `twistDelta`, `twistDeltaTensor`, `twistStage1`, `lunitUnitIso`, `pairCancel`, `twistWord3a`, `twistStage3a`, `twistStage3b`,
`twistStage3`, `twistTStarRemove`, `twistTRemove`, `twistStage5`, over `[SymmetricMonoidalBicategoryWeak B]` since G1's LATER in-place set
(`coord/changes/later_inplace_set.md` row 11). Their meaning is documented in the head module, which imports this one; the head keeps
`threeFoldTwistingMap` (quasistrict, through `gamma1`, `gamma2`). The purpose of the cut: the weak head `Cattrace.Paper.ThreeFoldTwistingMapWeak`
(`def_3_fold_twisting_map_weak`) uses only `twistStage1`, `twistStage3`, `twistStage5` and now imports this module, so its import closure no
longer holds the quasistrict Gamma heads and the `rebr` cast kit under them. Imports: the words `twistC1` (`ThreeFoldTwistingGamma1.Stage2`),
`twistC2` (`ThreeFoldTwistingGamma1.Words`), `twistC4` (`ThreeFoldTwistingGamma2.Words`), `twistC5` (`ThreeFoldTwistingGamma2.Stage2`) and the
penumbra functors `csh`, `esh` (`PenumbraFunctorsB`); everything else the section uses (`Struct`, `TwoDualizable`, `TriangleStar`) is in their closure.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Stages

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `δ_A = △_A ; (△*_A on the strand leaving C) : U_A ≅ T_A ⊙ T*_A`, the 2-cell the figure labels `△(△*)`. -/
def twistDelta : 𝟙 A ≅ d.T ≫ d.TStar :=
  d.triangle ≪≫ (ρ_ d.T).symm ≪≫ whiskerLeftIso d.T d.triangleStarIso

/-- `δ_A ⊗ U_{A*}` from the unit 1-cell of `A ⊗ A*`: `U_{A⊗A*} ≅ (T_A ⊙ T*_A) ⊗ U_{A*}` (the unit constraint of `⊗`). -/
def twistDeltaTensor : 𝟙 (A ⊗ d.dual) ≅ (d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual :=
  ((tensorFun B).mapId (A, d.dual)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod (twistDelta d) (Iso.refl (𝟙 d.dual)))

/-- Stage (1): `⟨⟨(M ⊙ N) ⊙ P⟩ = C ⊙ (((M ⊙ N) ⊙ P) ⊗ U) ⊙ C* ≅ C1 = C ⊙ (M ⊗ U) ⊙ (D ⊗ U) ⊙ (N ⊗ U) ⊙ (D ⊗ U) ⊙ (P ⊗ U) ⊙ C*`,
`D = T_A ⊙ T*_A`: the interchange and `δ_A` between `M` and `N` and between `N` and `P`. -/
def twistStage1 : d.csh.obj ((M ≫ N) ≫ P) ≅ twistC1 d M N P :=
  eqToIso (d.csh_obj ((M ≫ N) ≫ P)) ≪≫
    whiskerLeftIso d.coev (whiskerRightIso ((tensorRightComp (M ≫ N) P d.dual).symm ≪≫
      whiskerRightIso (tensorRightComp M N d.dual).symm (P ⊗ₘ 𝟙 d.dual)) d.coevDual) ≪⊗≫
    whiskerLeftIso d.coev (whiskerRightIso ((ρ_ (M ⊗ₘ 𝟙 d.dual)).symm ≪≫ whiskerLeftIso (M ⊗ₘ 𝟙 d.dual) (twistDeltaTensor d))
      ((N ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≪⊗≫
    whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual) (whiskerLeftIso ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual)
      (whiskerRightIso ((ρ_ (N ⊗ₘ 𝟙 d.dual)).symm ≪≫ whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (twistDeltaTensor d))
        ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ≪⊗≫
    Iso.refl _

/-- The unit of the left unitor's adjoint equivalence at `R`, typed: `U_{I⊗R} ≅ L_R ⊙ L•_R`. -/
def lunitUnitIso (R : B) : 𝟙 (unitObj B ⊗ R) ≅ lunit R ≫ lunitInv R :=
  Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) R

/-- A sink `F` on `(y₁, y₂)` at the bottom of the stacking followed by a source `S` into the same place, with
`η : F ⊙ S ⇒ U_{y₁⊗y₂}` (the counit `P_C` of a dual pair), cancelled: `a• ⊙ (F ⊗ U_R) ⊙ L_R ⊙ L•_R ⊙ (S ⊗ U_R) ⊙ a ⇒ U`
(the unit of `L`, the tensorator, `η` under `− ⊗ U_R`, the unit constraint of `⊗`, the counit of `a`). -/
def pairCancel {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ y₁ ⊗ y₂) (η : F ≫ S ⟶ 𝟙 (y₁ ⊗ y₂)) :
    (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ⟶ 𝟙 (y₁ ⊗ (y₂ ⊗ R)) :=
  𝟙 _ ⊗≫
    (assocInv y₁ y₂ R ◁ ((F ⊗ₘ 𝟙 R) ◁ ((lunitUnitIso R).inv ▷ ((S ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R)))) ⊗≫
    (assocInv y₁ y₂ R ◁ ((tensorRightComp F S R).hom ▷ assoc y₁ y₂ R)) ⊗≫
    (assocInv y₁ y₂ R ◁ (((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 R)) ≫ ((tensorFun B).mapId (y₁ ⊗ y₂, R)).hom) ▷
      assoc y₁ y₂ R)) ⊗≫
    (assocCounit y₁ y₂ R).hom

/-- The word between the two cancellations of stage (3): `C2` with `C*_7 ⊙ C_1` cancelled (the strands of `C_1`
inherited by `C_c`'s `A` and `E*_8`'s `A*`). -/
abbrev twistWord3a : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Stage (3), first half: `P_C` on `C*_7 ⊙ C_1`. -/
noncomputable def twistStage3a : twistC2 d M N P ⟶ twistWord3a d M N P :=
  (_ ◁ (_ ◁ ((α_ _ _ _).inv ≫ (pairCancel d.coevDual d.coev d.coevCounit ▷ _) ≫ (λ_ _).hom)))

/-- Stage (3), second half: `P_C` on `C*_2 ⊙ C_5`, landing on `twistC4` of `def_3_fold_twisting_gamma2`. -/
noncomputable def twistStage3b : twistWord3a d M N P ⟶ twistC4 d M N P :=
  (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ ((α_ _ _ _).inv ≫ (pairCancel d.coevDual d.coev d.coevCounit ▷ _) ≫ (λ_ _).hom)))))))))))

/-- Stage (3): `(P_C)^2 : C2 ⟶ C4`. -/
noncomputable def twistStage3 : twistC2 d M N P ⟶ twistC4 d M N P :=
  twistStage3a d M N P ≫ twistStage3b d M N P

/-- `U_{A*} ⊗ T*_A ≅ U_{A*⊗A}` by `(△*_A)⁻¹` and the unit constraint of `⊗`. -/
def twistTStarRemove : 𝟙 d.dual ⊗ₘ d.TStar ≅ 𝟙 (d.dual ⊗ A) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) d.triangleStarIso.symm) ≪≫ (tensorFun B).mapId (d.dual, A)

/-- `U_{A*} ⊗ T_A ≅ U_{A*⊗A}` by `△_A⁻¹` and the unit constraint of `⊗`. -/
def twistTRemove : 𝟙 d.dual ⊗ₘ d.T ≅ 𝟙 (d.dual ⊗ A) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) d.triangle.symm) ≪≫ (tensorFun B).mapId (d.dual, A)

/-- Stage (5): `C5 = E* ⊙ (U ⊗ P) ⊙ (U ⊗ T*_A) ⊙ (U ⊗ N) ⊙ (U ⊗ T_A) ⊙ (U ⊗ M) ⊙ E ≅ ⟨P ⊙ (N ⊙ M)⟩⟩`, the inverse of the 2-cell
`(△*)△` inserting `△*_A` between `P` and `N` and `△_A` between `N` and `M`, then the interchange. -/
def twistStage5 : twistC5 d M N P ≅ d.esh.obj (P ≫ (N ≫ M)) :=
  whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerRightIso (twistTStarRemove d)
    ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerLeftIso (𝟙 d.dual ⊗ₘ N)
      (whiskerRightIso (twistTRemove d) ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)))) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerRightIso (tensorLeftComp₃ d.dual P N M) d.ev) ≪⊗≫
    eqToIso (d.esh_obj (P ≫ (N ≫ M))).symm

end Stages

end TwoDualizableData

end Cattrace
