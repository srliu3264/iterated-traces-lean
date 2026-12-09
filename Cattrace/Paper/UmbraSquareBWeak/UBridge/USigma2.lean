import Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace
import Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaAbstract
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# (σ2): the box square of the swap square (A-σ) — the second mirror swap cell against the second lower swap cell, through the box transports

One theorem, proved, no `sorry` (proved by SHEAF G4 hand UD, 2026-12-02): `ShadowEventsUpper.sigma2Square dR dS M N`. The events enter
only through their 0-cells `R' = dR.dual`, `S' = dS.dual`: no datum, no triangle 2-cell.

## In words

`U_W` is the identity 1-cell, `b` the braiding; `M : R ⟶ S`, `N : S ⟶ R` are the two boxes. (A-σ) is the proposition
`ShadowEventsUpper.SigmaSquare` of `Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`: the mirror swap is the lower swap at the
braided events with the data exchanged, between two necklace bridges; (σ2) is its local square at the second swap cells. The
theorem is an equation between two 2-isomorphisms

`b_{S'⊗S,R'⊗R} ⊙ ((U_{R'} ⊗ M) ⊗ (U_{S'} ⊗ N)) ⊙ (b_{R',S} ⊗ b_{S',R})  ≅  (b_{S',S} ⊗ b_{R',R}) ⊙ ((N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'})) ⊙ b_{R⊗S',S⊗R'}`:

* the mirror side: `s2Mirror dR dS M N` before the pair braidings; the inverse of the pseudonaturality square of `b` at
  `(b_{S',R}, b_{R',S})` behind the boxes; the box transport `neckBoxes S' R' N M` before the block braiding;
* the lower side: the box transport `neckBoxes R' S' M N` behind the block braiding; the inverse of the pseudonaturality square of
  `b` at `(b_{S',S}, b_{R',R})` before the boxes; `ŝ2 = ShadowEvents.s2 dS.braided dR.braided N M` behind the pair braidings.

## The class and the proof

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class its cells are typed over. The pseudonaturality square of the braiding
at `u = (U_{S'} ⊗ N) ⊙ b_{S',R}`, `v = (U_{R'} ⊗ M) ⊙ b_{R',S}` is decomposed twice by the landed composition axiom
`braidNat_comp_conj_weak` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a`): at the identities of `u`, `v`
(with `xtb_map₂Iso_prod_refl_refl`, `Cattrace.Bicategory.Monoidal.ShadowThreeBlockCastsMap2`) and at the pair
`(braidNat (𝟙 S') N, braidNat (𝟙 R') M)`. The two decompositions are the two sides, by `Cattrace.USigmaAbstract.sigma2_abs`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaAbstract`: any bicategory); the cells `s2Mirror`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`), `ShadowEvents.s2` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) and
`squarePaste` (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`) are unfolded, and `neckBoxes`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.Necklace`) is by definition the composite the abstract lemma asks for.

## Where it stands

One of the three local squares (σ1), (σ2), (σ4) from which `Cattrace.Paper.UmbraSquareBWeak.UBridge.USigmaSquare` assembles (A-σ)
in the bridge (U) of G4's direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEventsUpper R) (dS : ShadowEventsUpper S) (M : R ⟶ S) (N : S ⟶ R)

/-- **(σ2)**: the square of the two box transports — `s2Mirror`, the connecting slide and `neckBoxes S' R' N M` against
`neckBoxes R' S' M N`, the connecting slide and `ŝ2`. Raw cells, no triangle 2-cell. -/
theorem sigma2Square :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (s2Mirror dR dS M N) (braid dR.dual S ⊗ₘ braid dS.dual R) ≪⊗≫
        whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) (braidNat (braid dS.dual R) (braid dR.dual S)).symm ≪⊗≫
        whiskerRightIso (neckBoxes dS.dual dR.dual N M) (braid (R ⊗ dS.dual) (S ⊗ dR.dual)) ≪⊗≫ Iso.refl _ :
      braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ (braid dR.dual S ⊗ₘ braid dS.dual R) ≅
        (braid dS.dual S ⊗ₘ braid dR.dual R) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
          braid (R ⊗ dS.dual) (S ⊗ dR.dual)) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (braid (dS.dual ⊗ S) (dR.dual ⊗ R)) (neckBoxes dR.dual dS.dual M N) ≪⊗≫
        whiskerRightIso (braidNat (braid dS.dual S) (braid dR.dual R)).symm ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≪⊗≫
        whiskerLeftIso (braid dS.dual S ⊗ₘ braid dR.dual R) (ShadowEvents.s2 dS.braided dR.braided N M) ≪⊗≫
        Iso.refl _ := by
  have key := Cattrace.USigmaAbstract.sigma2_abs
    (braidNat ((𝟙 dS.dual ⊗ₘ N) ≫ braid dS.dual R) ((𝟙 dR.dual ⊗ₘ M) ≫ braid dR.dual S))
    ((tensorFun B).mapComp ((𝟙 dS.dual ⊗ₘ N) ×ₘ (𝟙 dR.dual ⊗ₘ M)) (braid dS.dual R ×ₘ braid dR.dual S))
    ((tensorFun B).mapComp ((𝟙 dR.dual ⊗ₘ M) ×ₘ (𝟙 dS.dual ⊗ₘ N)) (braid dR.dual S ×ₘ braid dS.dual R))
    ((tensorFun B).map₂Iso (Iso.prod (braidNat (𝟙 dS.dual) N) (braidNat (𝟙 dR.dual) M)) ≪≫
      (tensorFun B).mapComp (braid dS.dual S ×ₘ braid dR.dual R) ((N ⊗ₘ 𝟙 dS.dual) ×ₘ (M ⊗ₘ 𝟙 dR.dual)))
    ((tensorFun B).map₂Iso (Iso.prod (braidNat (𝟙 dR.dual) M) (braidNat (𝟙 dS.dual) N)) ≪≫
      (tensorFun B).mapComp (braid dR.dual R ×ₘ braid dS.dual S) ((M ⊗ₘ 𝟙 dR.dual) ×ₘ (N ⊗ₘ 𝟙 dS.dual)))
    (braidNat (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)) (braidNat (braid dS.dual R) (braid dR.dual S))
    (braidNat (braid dS.dual S) (braid dR.dual R)) (braidNat (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))
    (by
      have h : braidNat ((𝟙 dS.dual ⊗ₘ N) ≫ braid dS.dual R) ((𝟙 dR.dual ⊗ₘ M) ≫ braid dR.dual S) = _ :=
        braidNat_comp_conj_weak (Iso.refl ((𝟙 dS.dual ⊗ₘ N) ≫ braid dS.dual R))
          (Iso.refl ((𝟙 dR.dual ⊗ₘ M) ≫ braid dR.dual S))
      rw [h, xtb_map₂Iso_prod_refl_refl, xtb_map₂Iso_prod_refl_refl]
      simp only [squarePaste, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.refl_inv, Iso.refl_hom,
        whiskerRightIso_inv, whiskerLeftIso_inv]
      bicategory)
    (by
      have h : braidNat ((𝟙 dS.dual ⊗ₘ N) ≫ braid dS.dual R) ((𝟙 dR.dual ⊗ₘ M) ≫ braid dR.dual S) = _ :=
        braidNat_comp_conj_weak (braidNat (𝟙 dS.dual) N) (braidNat (𝟙 dR.dual) M)
      rw [h]
      simp only [squarePaste, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
      bicategory)
    (neckBoxes dS.dual dR.dual N M) (neckBoxes dR.dual dS.dual M N) rfl rfl
  apply Iso.ext
  simp only [s2Mirror, ShadowEvents.s2, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  refine Eq.trans ?_ (key.trans ?_) <;> bicategory

end ShadowEventsUpper

end Cattrace
