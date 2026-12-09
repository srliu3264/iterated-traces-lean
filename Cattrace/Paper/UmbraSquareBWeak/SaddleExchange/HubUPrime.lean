import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSnk
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts

/-!
# (HUB-U′): the tail conversion `u′` of the saddle exchange through the hub word

Two theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXD, 2026-12-02). (HUB-U′) is the proposition
`Cattrace.TwoDualizableData.SXHubU' d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub` (the statement module
of the hub form of the corner identity `SXCurl'`), for a 2-dualizable datum `d` on `A` and two boxes `P`, `M : A ⟶ A`. `sxHubU' d P M` proves it; `sx_hub_u'`
is its form in an arbitrary bicategory.

## The cells

`A* = d.dual`, `X = A* ⊗ A`, `U_Y = 𝟙 Y`, `b_{Y,Z} = braid Y Z`, `b = b_{A,A*}`, `E = d.ev : X ⟶ I`, `X_M = M ⊗ U_{A*}`, `L_A = lunit A`,
`ν_{Y,Z} = syllepsis Y Z`; `𝖰 = d.splitQ` is a half-frame, and `tl′ = sxTailUp d P M` is the tail of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame`.

* `u′ = sxU' d P M : Y_R ⊙ 𝖰 ≅ tl′`, with `Y_R = sxFrameR d P M` (both of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`)
  — the tail conversion: the box `P` out through `𝖰` (`sxBoxTail E P` inverted), the strand past the sink `E` (`sxSnkPass E`
  inverted), the syllepsis `ν_{X,A}`, the tensorator of `− ⊗ U_A` at `(K′, E)` (`K′ = sxK' d M`) and one re-bracketing.
* The cells of the statement module: the stripped sink event `tl = sxEvTl d = (E ⊗ U_A) ⊙ L_A`, the sink pass
  `snkE = sxSnkE d : b_{A,X} ⊙ tl ≅ 𝖰`, `regU′ = sxRegU' d P M : Y_R ⊙ b_{A,X} ≅ S₀` and `close = sxCloseSnk d P M : S₀ ⊙ tl ≅ tl′`
  (`S₀ = sxHubS d P M`).

## The theorems

* `sxHubU' d P M : SXHubU' d P M` — `u′` is the composite of `Y_R ◁ snkE⁻¹`, the associator inverted, `regU′ ▷ tl` and `close`.
* `sx_hub_u'` (any bicategory): the same equation on abstract letters, with every cell written out. On the left: the box out
  through the tail (`bt⁻¹`), the sink pass inverted (`s⁻¹`), a cancellation `ν : bb ⊙ dd ≅ 𝟙`, the isomorphism `τ_{K′E}` followed by
  `φ`. On the right: `s⁻¹` whiskered; then the box through `dd` (the square `k`), `ν`, `τ_{Mb}⁻¹`; then the box past `e_L` (the
  square `i₂`) and through `L` (the square `l_N`), `τ_{bE}`, `τ_{M,bE}`. Hypotheses: `hP`, the conclusion of `sx_pass_snk`
  (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSnk`) with `bt` for the box through the tail; `hA`:
  `τ_{K′E} ; φ = τ_{Mb}⁻¹ ▷ e_L ; α ; x_M ◁ τ_{bE} ; τ_{M,bE}`.

**The class.** `sx_hub_u'` binds a bicategory, nothing else. `sxHubU'` is typed over and binds `SymmetricMonoidalBicategoryWeak`, with
`d : TwoDualizableData A`.

**Proof.** `sx_hub_u'`: `hP` inverted and `hA` are substituted; two uses of the interchange law (`whisker_exchange`, Mathlib) carry
`ν` and `τ_{Mb}⁻¹` past the box squares `i₂`, `l_N`; the tactic `bicategory` between these steps. `sxHubU'`: `sx_hub_u'` at
`bt = sxBoxTail E P`, `s = sxSnkPass E`, `ν = ν_{X,A}`, `k = braidNat P (𝟙 X)`, `i₂ = blockInterchange E P`, `l_N = lunitNat P`, the
tensorators `tensorRightComp` of `− ⊗ U_A` at `(K′, E)`, `(X_M, b)`, `(b, E)`, `(X_M, b ⊙ E)`, and `φ` the image under `− ⊗ U_A` of the
associator of `X_M`, `b`, `E`. Its `hP` is `sxPassSnk d.ev P` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSnk`); its
`hA` is the landed `tensorRightComp_comp_assoc` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms`), the
associativity of the tensorator of `− ⊗ U_A`, at `(X_M, b, E)`.

**The consumer.** `sxCurl'_of_hub` of the statement module takes `SXHubU' d P M` as its hypothesis `hU'`.

**Source.** No document states it; (HUB-U′) is a proposition of the statement module of the hub form, and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- **(HUB-U′), in any bicategory.** The conclusion is the text of `SXHubU'` on abstract letters: on the left `u′` (the box
`P` out through the lower tail `bt⁻¹`, the sink pass inverted `s⁻¹`, `ν`, the tensorator `τ_{K′E}` with the re-bracketing `φ`), on the
right `Y_R ◁ s⁻¹`, then `regU′` (`k`: the box through `b_{A,X}`; `ν`; `τ_{Mb}⁻¹`), then `close` (`i₂`: the box past `E ⊗ U`; `l_N`: the
box through `L`; `τ_{bE}`, `τ_{M,bE}`). From (PASS-snk) `hP` and the associativity `hA` of the tensorator. -/
theorem sx_hub_u' {C : Type u} [Bicategory.{w, v} C] {oW oV oX oI oR oA : C}
    {ai : oW ⟶ oV} {kK' : oV ⟶ oX} {bb : oX ⟶ oW} {pX : oW ⟶ oW} {eR : oW ⟶ oR} {R : oR ⟶ oA} {P : oA ⟶ oA}
    {dd : oW ⟶ oX} {eL : oX ⟶ oI} {L : oI ⟶ oA} {pP : oX ⟶ oX} {PI : oI ⟶ oI} {xM : oV ⟶ oV} {p : oV ⟶ oX}
    {bE kE g : oV ⟶ oI}
    (bt : (eR ≫ R) ≫ P ≅ pX ≫ (eR ≫ R)) (s : dd ≫ (eL ≫ L) ≅ eR ≫ R) (ν : bb ≫ dd ≅ 𝟙 oX)
    (τKE : kK' ≫ eL ≅ kE) (φ : kE ≅ g) (k : pX ≫ dd ≅ dd ≫ pP) (τMb : xM ≫ p ≅ kK')
    (i₂ : pP ≫ eL ≅ eL ≫ PI) (lN : PI ≫ L ≅ L ≫ P) (τbE : p ≫ eL ≅ bE) (τMbE : xM ≫ bE ≅ g)
    (hP : whiskerRightIso s P ≪≫ bt =
      Iso.refl ((dd ≫ (eL ≫ L)) ≫ P) ≪⊗≫ whiskerLeftIso (dd ≫ eL) lN.symm ≪⊗≫
        whiskerLeftIso dd (whiskerRightIso i₂.symm L) ≪⊗≫ whiskerRightIso k.symm (eL ≫ L) ≪⊗≫
        whiskerLeftIso pX s ≪⊗≫ Iso.refl (pX ≫ (eR ≫ R)))
    (hA : τKE.hom ≫ φ.hom = τMb.inv ▷ eL ≫ (α_ xM p eL).hom ≫ xM ◁ τbE.hom ≫ τMbE.hom) :
    (Iso.refl ((ai ≫ (kK' ≫ (bb ≫ pX))) ≫ (eR ≫ R)) ≪⊗≫
        whiskerLeftIso (ai ≫ kK' ≫ bb) bt.symm ≪⊗≫
        whiskerLeftIso (ai ≫ kK' ≫ bb) (whiskerRightIso s.symm P) ≪⊗≫
        whiskerLeftIso (ai ≫ kK') (whiskerRightIso ν ((eL ≫ L) ≫ P)) ≪⊗≫
        whiskerLeftIso ai (whiskerRightIso (τKE ≪≫ φ) (L ≫ P)) ≪⊗≫
        Iso.refl ((ai ≫ (g ≫ L)) ≫ P)).hom =
      (ai ≫ (kK' ≫ (bb ≫ pX))) ◁ s.inv ≫ (α_ (ai ≫ (kK' ≫ (bb ≫ pX))) dd (eL ≫ L)).inv ≫
        (Iso.refl ((ai ≫ (kK' ≫ (bb ≫ pX))) ≫ dd) ≪⊗≫
          whiskerLeftIso (ai ≫ kK' ≫ bb) k ≪⊗≫
          whiskerLeftIso (ai ≫ kK') (whiskerRightIso ν pP) ≪⊗≫
          whiskerLeftIso ai (whiskerRightIso τMb.symm pP) ≪⊗≫
          Iso.refl (ai ≫ (xM ≫ (p ≫ pP)))).hom ▷ (eL ≫ L) ≫
        (Iso.refl ((ai ≫ (xM ≫ (p ≫ pP))) ≫ (eL ≫ L)) ≪⊗≫
          whiskerLeftIso (ai ≫ xM ≫ p) (whiskerRightIso i₂ L) ≪⊗≫
          whiskerLeftIso (ai ≫ xM ≫ p ≫ eL) lN ≪⊗≫
          whiskerLeftIso (ai ≫ xM) (whiskerRightIso τbE (L ≫ P)) ≪⊗≫
          whiskerLeftIso ai (whiskerRightIso τMbE (L ≫ P)) ≪⊗≫
          Iso.refl ((ai ≫ (g ≫ L)) ≫ P)).hom := by
  -- (PASS-snk) inverted, as an equation of 2-cells
  have hP' : bt.inv ≫ s.inv ▷ P =
      𝟙 _ ⊗≫ pX ◁ s.inv ⊗≫ k.hom ▷ (eL ≫ L) ⊗≫ dd ◁ (i₂.hom ▷ L) ⊗≫ (dd ≫ eL) ◁ lN.hom ⊗≫
        𝟙 ((dd ≫ (eL ≫ L)) ≫ P) := by
    have h := congrArg Iso.inv hP
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp,
      BicategoricalCoherence.iso] at h
    exact h.trans (by bicategory)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ (ai ≫ kK' ≫ bb) ◁ (bt.inv ≫ s.inv ▷ P) ⊗≫ (ai ≫ kK') ◁ (ν.hom ▷ ((eL ≫ L) ≫ P)) ⊗≫
          ai ◁ ((τKE.hom ≫ φ.hom) ▷ (L ≫ P)) ⊗≫ 𝟙 ((ai ≫ (g ≫ L)) ≫ P) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (ai ≫ kK' ≫ bb ≫ pX) ◁ s.inv ⊗≫ (ai ≫ kK' ≫ bb) ◁ (k.hom ▷ (eL ≫ L)) ⊗≫
          (ai ≫ kK') ◁ ((bb ≫ dd) ◁ ((α_ pP eL L).inv ≫ i₂.hom ▷ L ≫ (α_ eL PI L).hom ≫ eL ◁ lN.hom) ≫
            ν.hom ▷ (eL ≫ (L ≫ P))) ⊗≫
          ai ◁ ((τMb.inv ▷ eL ≫ (α_ xM p eL).hom ≫ xM ◁ τbE.hom ≫ τMbE.hom) ▷ (L ≫ P)) ⊗≫
          𝟙 ((ai ≫ (g ≫ L)) ≫ P) := by
        rw [hP', hA]
        bicategory
    _ = 𝟙 _ ⊗≫ (ai ≫ kK' ≫ bb ≫ pX) ◁ s.inv ⊗≫ (ai ≫ kK' ≫ bb) ◁ (k.hom ▷ (eL ≫ L)) ⊗≫
          (ai ≫ kK') ◁ (ν.hom ▷ (pP ≫ (eL ≫ L)) ≫
            𝟙 oX ◁ ((α_ pP eL L).inv ≫ i₂.hom ▷ L ≫ (α_ eL PI L).hom ≫ eL ◁ lN.hom)) ⊗≫
          ai ◁ ((τMb.inv ▷ eL ≫ (α_ xM p eL).hom ≫ xM ◁ τbE.hom ≫ τMbE.hom) ▷ (L ≫ P)) ⊗≫
          𝟙 ((ai ≫ (g ≫ L)) ≫ P) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (ai ≫ kK' ≫ bb ≫ pX) ◁ s.inv ⊗≫ (ai ≫ kK' ≫ bb) ◁ (k.hom ▷ (eL ≫ L)) ⊗≫
          (ai ≫ kK') ◁ (ν.hom ▷ (pP ≫ (eL ≫ L))) ⊗≫
          ai ◁ (kK' ◁ ((α_ pP eL L).inv ≫ i₂.hom ▷ L ≫ (α_ eL PI L).hom ≫ eL ◁ lN.hom) ≫
            τMb.inv ▷ (eL ≫ (L ≫ P))) ⊗≫
          ai ◁ (((α_ xM p eL).hom ≫ xM ◁ τbE.hom ≫ τMbE.hom) ▷ (L ≫ P)) ⊗≫
          𝟙 ((ai ≫ (g ≫ L)) ≫ P) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (ai ≫ kK' ≫ bb ≫ pX) ◁ s.inv ⊗≫ (ai ≫ kK' ≫ bb) ◁ (k.hom ▷ (eL ≫ L)) ⊗≫
          (ai ≫ kK') ◁ (ν.hom ▷ (pP ≫ (eL ≫ L))) ⊗≫
          ai ◁ (τMb.inv ▷ (pP ≫ (eL ≫ L)) ≫
            (xM ≫ p) ◁ ((α_ pP eL L).inv ≫ i₂.hom ▷ L ≫ (α_ eL PI L).hom ≫ eL ◁ lN.hom)) ⊗≫
          ai ◁ (((α_ xM p eL).hom ≫ xM ◁ τbE.hom ≫ τMbE.hom) ▷ (L ≫ P)) ⊗≫
          𝟙 ((ai ≫ (g ≫ L)) ≫ P) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-- **(HUB-U′)**: the tail conversion `u′ = sxU'` at the corner `(𝖰*, 𝖰)` is the sink pass inverted under `Y_R`, then `regU′`
before the stripped sink event, then `close`: `sx_hub_u'` at (PASS-snk) for the sink `E` and the box `P` (`sxPassSnk d.ev P`) and the
landed associativity of the tensorator of `− ⊗ U_A` at `(X_M, b, E)` (`tensorRightComp_comp_assoc`). -/
theorem sxHubU' : SXHubU' d P M :=
  sx_hub_u' (ai := assocInv A d.dual A) (sxBoxTail d.ev P) (sxSnkPass (A := A) d.ev) (syllepsis (d.dual ⊗ A) A)
    (tensorRightComp (sxK' d M) d.ev A)
    ((tensorFun B).map₂Iso (Iso.prod (α_ (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) d.ev) (Iso.refl (𝟙 A))))
    (braidNat P (𝟙 (d.dual ⊗ A))) (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) A) (blockInterchange d.ev P)
    (lunitNat P) (tensorRightComp (braid A d.dual) d.ev A) (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev) A)
    (sxPassSnk d.ev P)
    (MonoidalBicategory.tensorRightComp_comp_assoc (W := A) (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) d.ev)

end TwoDualizableData

end Cattrace
