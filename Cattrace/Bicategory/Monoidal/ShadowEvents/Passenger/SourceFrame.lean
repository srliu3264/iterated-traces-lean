import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The frame of the SOURCE passenger forms of the raw lower rearrangement: four squares, and the two statements from them

Two cells, four propositions and two theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (typed and
proved by SHEAF G4 hand PS, successor of hand PK, 2026-12-02). Two data `dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes
`M : R ⟶ S`, `N : S ⟶ R`, a passenger `z`. The source twin of the sink frame `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`.

## In words

`Γ(dR; dS; M, N) = κ_{R,S}(M, N) ; σ ; κ_{S,R}(N, M)⁻¹` is `gammaLower`, with `κ = kappaLower`, `σ = sigmaLower`, between the shadows
of the two data through the necklace `necklaceLower`. A passenger `z` read inside a SOURCE event `C' ⊙ (z ⊗ U)` (`withSource`) is the
same as `z` joined, from the LEFT, to the box that the source feeds. On the necklace the source factor is next to the box factor: the
passenger leaves the source factor (one tensorator) and joins its box (two tensorators); no strand of the cyclic shift is crossed.

* `neckPassSrcIn dR dS z M N : necklaceLower dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N ≅ necklaceLower dR dS M (z ≫ N)` — the
  passenger in the source of the SECOND datum joins `N`; `neckPassSrcOut dR dS z M N` — the passenger in the source of the FIRST datum
  joins `M`.
* Four squares, stated here as propositions and not proved in this module:
  `KappaPassInnerSrc` — `κ` with the passenger in its inner source:
  `κ(dR; dS[C'_S ⊙ (z ⊗ U)]; M, N) ; neckPassSrcIn = sh_R(M ◁ ((LC)⁻¹ ▷ N ; a)) ; κ(dR; dS; M, z ⊙ N)`, where (LC) is `Cattrace.ZigzagBraided.passLoSrc`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`) and `sh_R` the action `shMapIso` of the shadow on 2-isomorphisms;
  `KappaPassOuterSrc` — `κ` with the passenger in its outer source:
  `κ(dR[C'_R ⊙ (z ⊗ U)]; dS; M, N) ; neckPassSrcOut = shPassSrc ; sh_R(a⁻¹) ; κ(dR; dS; z ⊙ M, N)` (`shPassSrc`:
  `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`);
  `SigmaPassSrcInOut`, `SigmaPassSrcOutIn` — `σ` carries one necklace source passenger isomorphism to the other.
* Proved here from them, by composing the three squares and cancelling: `gammaPassSrcSnd_of` (hypotheses `KappaPassInnerSrc dR dS M N z`,
  `SigmaPassSrcInOut dR dS M N z`, `KappaPassOuterSrc dS dR N M z`; conclusion `GammaPassSrcSnd dR dS z M N` of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`: the passenger in the source of the second datum) and `gammaPassSrcFst_of` (hypotheses
  `KappaPassOuterSrc dR dS M N z`, `SigmaPassSrcOutIn dR dS M N z`, `KappaPassInnerSrc dS dR N M z`; the passenger in the source of the
  first datum: `Γ((C'_R ⊙ (z ⊗ U), E'_R); dS; M, N) = shPassSrc ; sh_R(a⁻¹) ; Γ(dR; dS; z ⊙ M, N) ; sh_S(N ◁ ((LC)⁻¹ ▷ M ; a))⁻¹`, the
  body of a proposition that a later module states under a name of its own). The two `κ`
  squares serve both statements, with the two data exchanged.

**Source.** No document states it; for the passenger squares of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)

/-- **The necklace passenger iso, inner source**: the passenger `z` in the source of the SECOND datum leaves the factor
`((C'_S ⊙ (z ⊗ U)) ⊗ C'_R)` and joins the box `N` from the left. Three tensorators. -/
def neckPassSrcIn (z : S ⟶ S) (M : R ⟶ S) (N : S ⟶ R) :
    necklaceLower dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N ≅ necklaceLower dR dS M (z ≫ N) :=
  show lunitInv (unitObj B) ≫ ((dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual)) ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ (((z ≫ N) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) from
    whiskerLeftIso (lunitInv (unitObj B))
      (whiskerRightIso (compTensorRightId dR.coev dS.coev (z ⊗ₘ 𝟙 dS.dual)).symm
        (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso
        (tensorIdCompRight (M ⊗ₘ 𝟙 dR.dual) (z ⊗ₘ 𝟙 dS.dual) (N ⊗ₘ 𝟙 dS.dual) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (tensorRightComp z N dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual))))
        (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))

/-- **The necklace passenger iso, outer source**: the passenger `z` in the source of the FIRST datum leaves the factor
`(C'_S ⊗ (C'_R ⊙ (z ⊗ U)))` and joins the box `M` from the left. Three tensorators. -/
def neckPassSrcOut (z : R ⟶ R) (M : R ⟶ S) (N : S ⟶ R) :
    necklaceLower (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N ≅ necklaceLower dR dS (z ≫ M) N :=
  show lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((z ≫ M) ⊗ₘ 𝟙 dR.dual)) ≫
        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) from
    whiskerLeftIso (lunitInv (unitObj B))
      (whiskerRightIso (compTensorLeftId dS.coev dR.coev (z ⊗ₘ 𝟙 dR.dual)).symm
        (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso
        (tensorIdCompLeft (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dR.dual) (M ⊗ₘ 𝟙 dR.dual) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (N ⊗ₘ 𝟙 dS.dual)) (tensorRightComp z M dR.dual)))
        (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))

section Squares

variable (M : R ⟶ S) (N : S ⟶ R)

/-- **`κ` with the passenger in its INNER source** (a proposition; NOT proved here). -/
def KappaPassInnerSrc (z : S ⟶ S) : Prop :=
  kappaLower dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N ≪≫ neckPassSrcIn dR dS z M N =
    dR.shMapIso (whiskerLeftIso M (whiskerRightIso (Cattrace.ZigzagBraided.passLoSrc dS.coev dS.ev z).symm N ≪≫ α_ dS.T z N)) ≪≫
      kappaLower dR dS M (z ≫ N)

/-- **`κ` with the passenger in its OUTER source** (a proposition; NOT proved here). -/
def KappaPassOuterSrc (z : R ⟶ R) : Prop :=
  kappaLower (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N ≪≫ neckPassSrcOut dR dS z M N =
    dR.shPassSrc z (M ≫ (dS.T ≫ N)) ≪≫ dR.shMapIso (α_ z M (dS.T ≫ N)).symm ≪≫ kappaLower dR dS (z ≫ M) N

/-- **`σ` carries the inner necklace source passenger iso to the outer one** (a proposition; NOT proved here). -/
def SigmaPassSrcInOut (z : S ⟶ S) : Prop :=
  sigmaLower dR (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) M N ≪≫ neckPassSrcOut dS dR z N M =
    neckPassSrcIn dR dS z M N ≪≫ sigmaLower dR dS M (z ≫ N)

/-- **`σ` carries the outer necklace source passenger iso to the inner one** (a proposition; NOT proved here). -/
def SigmaPassSrcOutIn (z : R ⟶ R) : Prop :=
  sigmaLower (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N ≪≫ neckPassSrcIn dS dR z N M =
    neckPassSrcOut dR dS z M N ≪≫ sigmaLower dR dS (z ≫ M) N

/-- **The passenger in the source of the second datum, from its three squares** (`GammaPassSrcSnd` of `Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`). -/
theorem gammaPassSrcSnd_of (z : S ⟶ S) (hA : KappaPassInnerSrc dR dS M N z) (hB : SigmaPassSrcInOut dR dS M N z)
    (hC : KappaPassOuterSrc dS dR N M z) : GammaPassSrcSnd dR dS z M N := by
  have a := congrArg Iso.hom hA
  have b := congrArg Iso.hom hB
  have c := congrArg Iso.hom hC
  simp only [Iso.trans_hom] at a b c
  have c' : (kappaLower (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) dR N M).inv =
      (neckPassSrcOut dS dR z N M).hom ≫ (kappaLower dS dR (z ≫ N) M).inv ≫
        (dS.shMapIso (α_ z N (dR.T ≫ M)).symm).inv ≫ (dS.shPassSrc z (N ≫ (dR.T ≫ M))).inv := by
    rw [← cancel_epi (kappaLower (dS.withSource (dS.coev ≫ (z ⊗ₘ 𝟙 dS.dual))) dR N M).hom, Iso.hom_inv_id,
      reassoc_of% c, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  have hβ : (dS.shMapIso (α_ z N (dR.T ≫ M))).hom = (dS.shMapIso (α_ z N (dR.T ≫ M)).symm).inv := rfl
  unfold GammaPassSrcSnd
  apply Iso.ext
  simp only [gammaLower, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [c', reassoc_of% b, reassoc_of% a, hβ]

/-- **The passenger in the source of the first datum, from its three squares.** The conclusion is, word for word, the statement that a later module names for the passenger in the source of the first datum:
`Γ((C'_R ⊙ (z ⊗ U), E'_R); dS; M, N) = shPassSrc ; sh_R(a⁻¹) ; Γ(dR; dS; z ⊙ M, N) ; sh_S(N ◁ ((LC)⁻¹ ▷ M ; a))⁻¹`. -/
theorem gammaPassSrcFst_of (z : R ⟶ R) (hA : KappaPassOuterSrc dR dS M N z) (hB : SigmaPassSrcOutIn dR dS M N z)
    (hC : KappaPassInnerSrc dS dR N M z) :
    gammaLower (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) dS M N =
      dR.shPassSrc z (M ≫ (dS.T ≫ N)) ≪≫ dR.shMapIso (α_ z M (dS.T ≫ N)).symm ≪≫
        gammaLower dR dS (z ≫ M) N ≪≫
        (dS.shMapIso
          (whiskerLeftIso N (whiskerRightIso (Cattrace.ZigzagBraided.passLoSrc dR.coev dR.ev z).symm M ≪≫ α_ dR.T z M))).symm := by
  have a := congrArg Iso.hom hA
  have b := congrArg Iso.hom hB
  have c := congrArg Iso.hom hC
  simp only [Iso.trans_hom] at a b c
  have c' : (kappaLower dS (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) N M).inv =
      (neckPassSrcIn dS dR z N M).hom ≫ (kappaLower dS dR N (z ≫ M)).inv ≫
        (dS.shMapIso
          (whiskerLeftIso N (whiskerRightIso (Cattrace.ZigzagBraided.passLoSrc dR.coev dR.ev z).symm M ≪≫ α_ dR.T z M))).inv := by
    rw [← cancel_epi (kappaLower dS (dR.withSource (dR.coev ≫ (z ⊗ₘ 𝟙 dR.dual))) N M).hom, Iso.hom_inv_id,
      reassoc_of% c, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  apply Iso.ext
  simp only [gammaLower, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [c', reassoc_of% b, reassoc_of% a]

end Squares

end Cattrace.ShadowEvents
