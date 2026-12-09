import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The hub square (HUB-U) of the saddle exchange, in an arbitrary bicategory

Two theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXD, 2026-12-02); the module imports Mathlib only. They are the
abstract lemmas behind `sxHubU` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubU`), the proof of the proposition
`SXHubU` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub` (the statement module of the hub form of the corner
identity `SXCurl'`). The letters are 1-cells of an arbitrary bicategory, every hypothesis is an equation between 2-cells on these
letters which the instance supplies (from a landed lemma, or from a theorem of the saddle's own modules), and the conclusion of
`hubu_main` is the text of `SXHubU` on these letters, so that the instance is one application. The two theorems are declared in the
namespace `Cattrace.SXHubAbstract`, as are those of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubAbstract`, whose
`snk_comp` is the sink-side mirror of `src_comp`.

## The theorems

* `src_comp` — the source pass at a composite source. For squares `n_f : f_L ⊙ b_X ≅ b_I ⊙ f_R`, `n_g : g_L ⊙ b_Y ≅ b_X ⊙ g_R`,
  `n_{fg} : fg_L ⊙ b_Y ≅ b_I ⊙ fg_R`, isomorphisms `τ_R : f_L ⊙ g_L ≅ fg_L`, `τ_L : f_R ⊙ g_R ≅ fg_R` with the composition law `hN`
  (`n_{fg}` is `τ_R⁻¹`, the pasting of `n_g` and `n_f`, `τ_L`), an isomorphism `m : R• ≅ L• ⊙ b_I`, and the two source passes
  `z_{fg} : R• ⊙ fg_R ≅ L• ⊙ (fg_L ⊙ b_Y)`, `z_f : R• ⊙ f_R ≅ L• ⊙ (f_L ⊙ b_X)` (each is `m`, then its square inverted: `hzfg`, `hzf`):
  `z_{fg}⁻¹` is the composite of `L• ◁ (τ_R⁻¹ ▷ b_Y)`, `(L• ⊙ f_L) ◁ n_g`, `z_f⁻¹ ▷ g_R`, `R• ◁ τ_L`.
* `hubu_main` — (HUB-U) on abstract letters, with one letter for each of five defined cells of the instance (`bh`, `u`, `op`,
  `regU`, `srcE`) and one hypothesis `h_…` for the text of each of the last four, so that at the instance every text is supplied by
  `rfl`. The conclusion is `u⁻¹ = open ; (ev ◁ regU) ; α⁻¹ ; (srcE⁻¹ ▷ Y_L)`. The texts: `u` is the box `M` out through the head
  (`bh⁻¹`), the isomorphism `τ_{LK}`, the source pass `z_G`, the cancellation `ν_V`; `open` is `τ₄⁻¹`, `τ₅⁻¹` and the box squares
  `l_M`, `i_{M2}`; `regU` is `ν_V⁻¹`, the squares `n_{XP}`, `n_{b′}`, `n_{M′}` and `τ_{LbP}`; `srcE` is the source pass `z_S`.
  Hypotheses: `hG`, of the shape of the conclusion of `src_comp` (`z_G⁻¹` is `τ₄⁻¹`, the square `n_K`, `z_S⁻¹`, `τ_{LK}`); `hK` (the
  square `n_K` of the composite is `τ₅⁻¹`, the pasting of `n_{XP}` and `n_{b′}`, `τ_{LbP}`); `hPS`, the conclusion of `sx_pass_src`
  (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSrc`) with `bh` for the box through the head.

**The class.** Both theorems bind a bicategory, nothing else.

**Proof.** `src_comp`: `hN` is substituted; one use of the interchange law (`whisker_exchange`, Mathlib). `hubu_main`: the four
texts are substituted; `hPS` is solved for "the source pass inverted, then the box through the head"; then `hG`, `hK` and three
uses of the interchange law, with the tactic `bicategory` between the steps.

**The consumer.** `sxHubU` is one application of `hubu_main`; it uses `src_comp` once (for `hG`).

**Source.** No document states them; (HUB-U) is a proposition of the statement module of the hub form, and this is the formal layer
of its proof.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SXHubAbstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The source pass at a composite source.** Squares `n_f`, `n_g`, `n_{fg}` of the braiding at `(f, U)`, `(g, U)`, `(f ⊙ g, U)`
with the composition law `hN` (tensorators `τ_R`, `τ_L`), `m : R• ≅ L• ⊙ b_I`; `z_{fg}`, `z_f` the source passes (the texts of the
cell `zbSrcGen`): `z_{fg}⁻¹` is `τ_R⁻¹`, `n_g`, `z_f⁻¹`, `τ_L`. -/
theorem src_comp {s t p q p' q' r' : C} {Ri : s ⟶ t} {Li : s ⟶ p} {bI : p ⟶ t} {fL : p ⟶ q} {gL : q ⟶ q'}
    {fgL : p ⟶ q'} {fR : t ⟶ p'} {gR : p' ⟶ r'} {fgR : t ⟶ r'} {bX : q ⟶ p'} {bY : q' ⟶ r'}
    (nf : fL ≫ bX ≅ bI ≫ fR) (ng : gL ≫ bY ≅ bX ≫ gR) (nfg : fgL ≫ bY ≅ bI ≫ fgR)
    (τR : fL ≫ gL ≅ fgL) (τL : fR ≫ gR ≅ fgR) (m : Ri ≅ Li ≫ bI)
    (zfg : Ri ≫ fgR ≅ Li ≫ (fgL ≫ bY)) (zf : Ri ≫ fR ≅ Li ≫ (fL ≫ bX))
    (hzfg : zfg = whiskerRightIso m fgR ≪≫ α_ Li bI fgR ≪≫ whiskerLeftIso Li nfg.symm)
    (hzf : zf = whiskerRightIso m fR ≪≫ α_ Li bI fR ≪≫ whiskerLeftIso Li nf.symm)
    (hN : nfg.hom = τR.inv ▷ bY ≫ ((α_ fL gL bY).hom ≫ fL ◁ ng.hom ≫ (α_ fL bX gR).inv ≫ nf.hom ▷ gR ≫
      (α_ bI fR gR).hom) ≫ bI ◁ τL.hom) :
    zfg.inv = 𝟙 _ ⊗≫ Li ◁ (τR.inv ▷ bY) ⊗≫ (Li ≫ fL) ◁ ng.hom ⊗≫ zf.inv ▷ gR ⊗≫ Ri ◁ τL.hom ⊗≫ 𝟙 _ := by
  subst hzfg hzf
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rw [hN]
  calc _ = 𝟙 _ ⊗≫ Li ◁ (τR.inv ▷ bY) ⊗≫ (Li ≫ fL) ◁ ng.hom ⊗≫ Li ◁ (nf.hom ▷ gR) ⊗≫
          ((Li ≫ bI) ◁ τL.hom ≫ m.inv ▷ fgR) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Li ◁ (τR.inv ▷ bY) ⊗≫ (Li ≫ fL) ◁ ng.hom ⊗≫ Li ◁ (nf.hom ▷ gR) ⊗≫
          (m.inv ▷ (fR ≫ gR) ≫ Ri ◁ τL.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **(HUB-U), in any bicategory.** The conclusion is the text of `SXHubU` with one letter for every defined cell:
`u⁻¹ = open ; (ev ◁ regU) ; α⁻¹ ; (srcE⁻¹ ▷ Y_L)`. `u` (the cell `sxU`): the box `M` out through `𝖰*` (`bh⁻¹`), the tensorator
`τ_{LK}` of `U_A ⊗ −` at `(E*, K)`, the source pass `z_G` at `E* ⊙ K`, `ν`; `open`: the tensorators `τ₄`, `τ₅` backwards, `M` through
`L•` (`l_M`) and `E* ⊗ U` (`i_{M2}`); `regU`: `ν⁻¹`, the squares `n_{XP}`, `n_{b′}`, `n_{M′}` of the braiding, the tensorator
`τ_{LbP}`; `srcE`: the source pass `z_S` at `E*`. -/
theorem hubu_main {oA oI oR oV oW oX oU : C}
    {M : oA ⟶ oA} {Li : oA ⟶ oI} {Ri : oA ⟶ oR} {a : oV ⟶ oW} {gS : oI ⟶ oV} {gR : oR ⟶ oU} {sR : oR ⟶ oW}
    {sL : oI ⟶ oX} {kV p' : oX ⟶ oV} {kR w' : oW ⟶ oU} {xP : oV ⟶ oV} {xPR : oU ⟶ oU} {bV : oV ⟶ oU} {dU : oU ⟶ oV}
    {bb : oX ⟶ oW} {mA : oW ⟶ oW} {mX : oX ⟶ oX} {MI : oI ⟶ oI}
    (νV : bV ≫ dU ≅ 𝟙 oV) (zG : Ri ≫ gR ≅ Li ≫ (gS ≫ bV)) (zS : Ri ≫ sR ≅ Li ≫ (sL ≫ bb))
    (nK : kV ≫ bV ≅ bb ≫ kR) (τLK : sR ≫ kR ≅ gR) (τ4 : sL ≫ kV ≅ gS) (τ5 : p' ≫ xP ≅ kV)
    (lM : M ≫ Li ≅ Li ≫ MI) (iM2 : MI ≫ sL ≅ sL ≫ mX)
    (nXP : xP ≫ bV ≅ bV ≫ xPR) (nb' : p' ≫ bV ≅ bb ≫ w') (nM' : mX ≫ bb ≅ bb ≫ mA) (τLbP : w' ≫ xPR ≅ kR)
    (bh : M ≫ (Ri ≫ sR) ≅ (Ri ≫ sR) ≫ mA)
    (u : (Ri ≫ sR) ≫ (mA ≫ (kR ≫ (dU ≫ a))) ≅ M ≫ (Li ≫ (gS ≫ a)))
    (op : M ≫ (Li ≫ (gS ≫ a)) ≅ (Li ≫ sL) ≫ (mX ≫ (p' ≫ (xP ≫ a))))
    (regU : mX ≫ (p' ≫ (xP ≫ a)) ≅ bb ≫ (mA ≫ (kR ≫ (dU ≫ a))))
    (srcE : Ri ≫ sR ≅ (Li ≫ sL) ≫ bb)
    (h_u : u = Iso.refl ((Ri ≫ sR) ≫ (mA ≫ (kR ≫ (dU ≫ a)))) ≪⊗≫ whiskerRightIso bh.symm (kR ≫ (dU ≫ a)) ≪⊗≫
      whiskerLeftIso (M ≫ Ri) (whiskerRightIso τLK (dU ≫ a)) ≪⊗≫ whiskerLeftIso M (whiskerRightIso zG (dU ≫ a)) ≪⊗≫
      whiskerLeftIso (M ≫ Li ≫ gS) (whiskerRightIso νV a) ≪⊗≫ Iso.refl (M ≫ (Li ≫ (gS ≫ a))))
    (h_op : op = Iso.refl (M ≫ (Li ≫ (gS ≫ a))) ≪⊗≫ whiskerLeftIso (M ≫ Li) (whiskerRightIso τ4.symm a) ≪⊗≫
      whiskerLeftIso (M ≫ Li ≫ sL) (whiskerRightIso τ5.symm a) ≪⊗≫ whiskerRightIso lM (sL ≫ p' ≫ xP ≫ a) ≪⊗≫
      whiskerLeftIso Li (whiskerRightIso iM2 (p' ≫ xP ≫ a)) ≪⊗≫ Iso.refl ((Li ≫ sL) ≫ (mX ≫ (p' ≫ (xP ≫ a)))))
    (h_regU : regU = Iso.refl (mX ≫ (p' ≫ (xP ≫ a))) ≪⊗≫
      whiskerLeftIso (mX ≫ p' ≫ xP) (whiskerRightIso νV.symm a) ≪⊗≫
      whiskerLeftIso (mX ≫ p') (whiskerRightIso nXP (dU ≫ a)) ≪⊗≫
      whiskerLeftIso mX (whiskerRightIso nb' (xPR ≫ dU ≫ a)) ≪⊗≫ whiskerRightIso nM' (w' ≫ xPR ≫ dU ≫ a) ≪⊗≫
      whiskerLeftIso (bb ≫ mA) (whiskerRightIso τLbP (dU ≫ a)) ≪⊗≫ Iso.refl (bb ≫ (mA ≫ (kR ≫ (dU ≫ a)))))
    (h_srcE : srcE = zS ≪≫ (α_ Li sL bb).symm)
    (hG : zG.inv = 𝟙 _ ⊗≫ Li ◁ (τ4.inv ▷ bV) ⊗≫ (Li ≫ sL) ◁ nK.hom ⊗≫ zS.inv ▷ kR ⊗≫ Ri ◁ τLK.hom ⊗≫ 𝟙 _)
    (hK : nK.hom = τ5.inv ▷ bV ≫ ((α_ p' xP bV).hom ≫ p' ◁ nXP.hom ≫ (α_ p' bV xPR).inv ≫ nb'.hom ▷ xPR ≫
      (α_ bb w' xPR).hom) ≫ bb ◁ τLbP.hom)
    (hPS : bh ≪≫ whiskerRightIso zS mA =
      whiskerLeftIso M zS ≪⊗≫ whiskerRightIso lM (sL ≫ bb) ≪⊗≫ whiskerLeftIso Li (whiskerRightIso iM2 bb) ≪⊗≫
        whiskerLeftIso (Li ≫ sL) nM' ≪⊗≫ Iso.refl ((Li ≫ (sL ≫ bb)) ≫ mA)) :
    u.inv = op.hom ≫ (Li ≫ sL) ◁ regU.hom ≫ (α_ (Li ≫ sL) bb (mA ≫ (kR ≫ (dU ≫ a)))).inv ≫
      srcE.inv ▷ (mA ≫ (kR ≫ (dU ≫ a))) := by
  subst h_u h_op h_regU h_srcE
  obtain ⟨T45, hT45⟩ : ∃ T45 : gS ⟶ sL ≫ (p' ≫ xP), T45 = τ4.inv ≫ sL ◁ τ5.inv := ⟨_, rfl⟩
  obtain ⟨LM, hLM⟩ : ∃ LM : M ≫ (Li ≫ sL) ⟶ Li ≫ (sL ≫ mX), LM = 𝟙 _ ⊗≫ lM.hom ▷ sL ⊗≫ Li ◁ iM2.hom ⊗≫ 𝟙 _ :=
    ⟨_, rfl⟩
  obtain ⟨Γ₃, hΓ₃⟩ : ∃ Γ₃ : p' ≫ (xP ≫ a) ⟶ bb ≫ (w' ≫ (xPR ≫ (dU ≫ a))),
      Γ₃ = 𝟙 _ ⊗≫ (p' ≫ xP) ◁ (νV.inv ▷ a) ⊗≫ p' ◁ (nXP.hom ▷ (dU ≫ a)) ⊗≫ nb'.hom ▷ (xPR ≫ dU ≫ a) ⊗≫ 𝟙 _ :=
    ⟨_, rfl⟩
  obtain ⟨Γ₂, hΓ₂⟩ : ∃ Γ₂ : p' ≫ (xP ≫ a) ⟶ bb ≫ (kR ≫ (dU ≫ a)),
      Γ₂ = 𝟙 _ ⊗≫ Γ₃ ⊗≫ bb ◁ (τLbP.hom ▷ (dU ≫ a)) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  -- (PASS-src) solved for "the source pass inverted, then the box through the upper head"
  have hPS' : M ◁ zS.inv ≫ bh.hom =
      𝟙 _ ⊗≫ lM.hom ▷ (sL ≫ bb) ⊗≫ Li ◁ (iM2.hom ▷ bb) ⊗≫ (Li ≫ sL) ◁ nM'.hom ⊗≫ zS.inv ▷ mA ⊗≫
        𝟙 ((Ri ≫ sR) ≫ mA) := by
    have h := congrArg Iso.hom hPS
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
      BicategoricalCoherence.iso] at h
    have h' : M ◁ zS.inv ≫ bh.hom = M ◁ zS.inv ≫ (bh.hom ≫ zS.hom ▷ mA) ≫ zS.inv ▷ mA := by
      simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]
    rw [h', h]
    calc _ = 𝟙 _ ⊗≫ M ◁ (zS.inv ≫ zS.hom) ⊗≫ lM.hom ▷ (sL ≫ bb) ⊗≫ Li ◁ (iM2.hom ▷ bb) ⊗≫
            (Li ≫ sL) ◁ nM'.hom ⊗≫ zS.inv ▷ mA ⊗≫ 𝟙 ((Ri ≫ sR) ≫ mA) := by
          bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp, Iso.refl_hom, BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ (M ≫ Li ≫ gS) ◁ (νV.inv ▷ a) ⊗≫ M ◁ (zG.inv ▷ (dU ≫ a)) ⊗≫
          (M ≫ Ri) ◁ (τLK.inv ▷ (dU ≫ a)) ⊗≫ bh.hom ▷ (kR ≫ (dU ≫ a)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ (mA ≫ (kR ≫ (dU ≫ a)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (M ≫ Li ≫ gS) ◁ (νV.inv ▷ a) ⊗≫ (M ≫ Li) ◁ ((τ4.inv ▷ bV) ▷ (dU ≫ a)) ⊗≫
          (M ≫ Li ≫ sL) ◁ (nK.hom ▷ (dU ≫ a)) ⊗≫ M ◁ (zS.inv ▷ (kR ≫ (dU ≫ a))) ⊗≫
          (M ≫ Ri) ◁ ((τLK.hom ≫ τLK.inv) ▷ (dU ≫ a)) ⊗≫ bh.hom ▷ (kR ≫ (dU ≫ a)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ (mA ≫ (kR ≫ (dU ≫ a)))) := by
        rw [hG]
        bicategory
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (gS ◁ (νV.inv ▷ a) ≫ T45 ▷ ((bV ≫ dU) ≫ a)) ⊗≫
          (M ≫ Li ≫ sL ≫ p') ◁ (nXP.hom ▷ (dU ≫ a)) ⊗≫ (M ≫ Li ≫ sL) ◁ (nb'.hom ▷ (xPR ≫ dU ≫ a)) ⊗≫
          (M ≫ Li ≫ sL ≫ bb) ◁ (τLbP.hom ▷ (dU ≫ a)) ⊗≫ (M ◁ zS.inv ≫ bh.hom) ▷ (kR ≫ (dU ≫ a)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ (mA ≫ (kR ≫ (dU ≫ a)))) := by
        rw [Iso.hom_inv_id, hK, hT45]
        bicategory
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (T45 ▷ (𝟙 oV ≫ a) ≫ (sL ≫ (p' ≫ xP)) ◁ (νV.inv ▷ a)) ⊗≫
          (M ≫ Li ≫ sL ≫ p') ◁ (nXP.hom ▷ (dU ≫ a)) ⊗≫ (M ≫ Li ≫ sL) ◁ (nb'.hom ▷ (xPR ≫ dU ≫ a)) ⊗≫
          (M ≫ Li ≫ sL ≫ bb) ◁ (τLbP.hom ▷ (dU ≫ a)) ⊗≫ (M ◁ zS.inv ≫ bh.hom) ▷ (kR ≫ (dU ≫ a)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ (mA ≫ (kR ≫ (dU ≫ a)))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (T45 ▷ a) ⊗≫ ((M ≫ (Li ≫ sL)) ◁ Γ₂ ≫ LM ▷ (bb ≫ (kR ≫ (dU ≫ a)))) ⊗≫
          (Li ≫ sL) ◁ (nM'.hom ▷ (kR ≫ (dU ≫ a))) ⊗≫ zS.inv ▷ (mA ≫ (kR ≫ (dU ≫ a))) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ (mA ≫ (kR ≫ (dU ≫ a)))) := by
        rw [hPS', hΓ₂, hΓ₃, hLM]
        bicategory
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (T45 ▷ a) ⊗≫ (LM ▷ (p' ≫ (xP ≫ a)) ≫ (Li ≫ (sL ≫ mX)) ◁ Γ₂) ⊗≫
          (Li ≫ sL) ◁ (nM'.hom ▷ (kR ≫ (dU ≫ a))) ⊗≫ zS.inv ▷ (mA ≫ (kR ≫ (dU ≫ a))) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ (mA ≫ (kR ≫ (dU ≫ a)))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (T45 ▷ a) ⊗≫ LM ▷ (p' ≫ (xP ≫ a)) ⊗≫ (Li ≫ sL ≫ mX) ◁ Γ₃ ⊗≫
          (Li ≫ sL) ◁ ((mX ≫ bb) ◁ (τLbP.hom ▷ (dU ≫ a)) ≫ nM'.hom ▷ (kR ≫ (dU ≫ a))) ⊗≫
          zS.inv ▷ (mA ≫ (kR ≫ (dU ≫ a))) ⊗≫ 𝟙 ((Ri ≫ sR) ≫ (mA ≫ (kR ≫ (dU ≫ a)))) := by
        rw [hΓ₂]
        bicategory
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (T45 ▷ a) ⊗≫ LM ▷ (p' ≫ (xP ≫ a)) ⊗≫ (Li ≫ sL ≫ mX) ◁ Γ₃ ⊗≫
          (Li ≫ sL) ◁ (nM'.hom ▷ ((w' ≫ xPR) ≫ (dU ≫ a)) ≫ (bb ≫ mA) ◁ (τLbP.hom ▷ (dU ≫ a))) ⊗≫
          zS.inv ▷ (mA ≫ (kR ≫ (dU ≫ a))) ⊗≫ 𝟙 ((Ri ≫ sR) ≫ (mA ≫ (kR ≫ (dU ≫ a)))) := by
        rw [whisker_exchange]
    _ = _ := by
        rw [hT45, hLM, hΓ₃]
        bicategory

end Cattrace.SXHubAbstract
