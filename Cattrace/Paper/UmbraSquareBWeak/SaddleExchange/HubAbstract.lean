import Cattrace.Bicategory.StrongTransWhisker
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The hub square (HUB-L) of the saddle exchange, in an arbitrary bicategory

Six theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXD, 2026-12-02); beyond Mathlib the module imports one library
module, `Cattrace.Bicategory.StrongTransWhisker`. They are the abstract lemmas behind `sxHubL` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubL`), the proof of the proposition
`SXHubL` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub` (the statement module of the hub form of the corner identity `SXCurl'`).
The letters are 1-cells of an arbitrary bicategory, every hypothesis is an equation between 2-cells on these letters which the
instance supplies (from a landed lemma, or from a theorem of the saddle's own modules), and the conclusion of `hubl_main` is the text
of `SXHubL` on these letters, so that the instance is one application.

## The theorems

* `pseudo_snk_nu` — a pseudofunctor `F` on a pasting. For 2-cells `νi : 𝟙 ⟹ b′ ⊙ b`, `n : m ⊙ b′ ⟹ b′ ⊙ m′` and a 1-cell `e`, the 2-cell
  `m ⊙ e ⟹ b′ ⊙ (m′ ⊙ (b ⊙ e))` ("insert `b′ ⊙ b` in front of `e`, pass `m` through `b′`") is carried by `F`, between the composition
  constraints of `F`, to the same pasting of the carried cells `F_ι⁻¹ ; F νi ; F_{b′,b}` and `F_{m,b′}⁻¹ ; F n ; F_{b′,m′}`.
* `snk_comp` — the sink pass at a composite sink. For squares `n_f : f_R ⊙ b_Y ≅ b_X ⊙ f_L`, `n_g : g_R ⊙ b_I ≅ b_Y ⊙ g_L`,
  `n_{fg} : fg_R ⊙ b_I ≅ b_X ⊙ fg_L`, isomorphisms `τ_L : f_R ⊙ g_R ≅ fg_R`, `τ_R : f_L ⊙ g_L ≅ fg_L` with the composition law `hN`
  (`n_{fg}` is `τ_L⁻¹`, the pasting of `n_g` and `n_f`, `τ_R`), an isomorphism `ζ : b_I ⊙ L ≅ R`, and the two sink passes
  `z_{fg} : b_X ⊙ (fg_L ⊙ L) ≅ fg_R ⊙ R`, `z_g : b_Y ⊙ (g_L ⊙ L) ≅ g_R ⊙ R` (each is its square inverted, then `ζ`: `hzfg`, `hzg`):
  `z_{fg}⁻¹` is the composite of `τ_L⁻¹ ▷ R`, `f_R ◁ z_g⁻¹`, `n_f ▷ (g_L ⊙ L)`, `b_X ◁ (τ_R ▷ L)`.
* `hubl_head` — the source side. For isomorphisms `φ_S : g_S ≅ g_S′`, `τ₁ : c₁ ⊙ x_P ≅ g_S′`, `τ₂ : s_L ⊙ p′ ≅ c₁`, `τ₄ : s_L ⊙ k ≅ g_S`,
  `τ₅ : p′ ⊙ x_P ≅ k` with `hA`: `τ₁ ; φ_S⁻¹ = τ₂⁻¹ ▷ x_P ; α ; s_L ◁ τ₅ ; τ₄`, and squares `l_M : M ⊙ L• ≅ L• ⊙ M_I`,
  `i_{M2} : M_I ⊙ s_L ≅ s_L ⊙ m_X`: one 2-cell `H : M ⊙ (L• ⊙ g_S) ⟹ L• ⊙ (s_L ⊙ (m_X ⊙ (p′ ⊙ x_P)))` is both "`φ_S`, `τ₁⁻¹`, `l_M`,
  `τ₂⁻¹`, `i_{M2}`" and "`τ₄⁻¹`, `τ₅⁻¹`, `l_M`, `i_{M2}`", each cell whiskered into its place.
* `hubl_sink` — the sink side. One 2-cell `S : m_W ⊙ (e_R ⊙ R) ⟹ w′ ⊙ (d_U ⊙ (n_L ⊙ L))` is both "`τ_{ME}`, `σ`, `τ₃⁻¹`, then the
  sink pass `z_N` inverted" and "`ν_L⁻¹` inserted, the square `n_M`, the sink pass `z_E` inverted, the squares `n_b`, `n_{XM}`, then
  `τ_{bE}`, `τ_{M,bE}`"; the hypotheses `hZ1`, `hZ2` have the shape of the conclusion of `snk_comp`, and `hTL` is the identity that
  `pseudo_snk_nu` gives at the instance.
* `hubl_main` — (HUB-L) on abstract letters. The left side is the cell `curl′` between the half-frame forms, written out in its
  cells (re-bracketings; the box `P` out of the source through the tail; the box `M` into the sink through the head; `σ`; the
  zigzag cell inverted); the right side is `open ▷ 𝖰`, `snkE⁻¹`, `ev ◁ ψ_L ▷ tl`, `srcE⁻¹`, `𝖰* ◁ close`, each written out. Hypotheses:
  `hA`; `hI` (the composition law of the interchange square `i_{M1}` in its first argument); `hP` (the conclusion of `sx_pass_snk`,
  `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSnk`); `hZ1`, `hZ2`, `hTL`.
* `hubl_main'` — `hubl_main` with one letter for each of fifteen defined cells of the instance (`bt`, `hq`, `lms`, `plt`, `pls`,
  `plh`, `plk`, `lmk`, `zm`, `zz`, `qt`, `op`, `ψ`, `srcE`, `cl`) and one hypothesis `h_…` for the text of each, so that at the
  instance every text is supplied by `rfl` with one definition unfolded.

**The class.** `pseudo_snk_nu` binds two bicategories and a pseudofunctor between them (Mathlib's `Pseudofunctor`); the five others
bind a bicategory, nothing else.

**Proof.** `pseudo_snk_nu`: Mathlib's `Pseudofunctor.map₂_whisker_left`, `Pseudofunctor.map₂_whisker_right`,
`Pseudofunctor.map₂_associator`, the landed inverse forms `Cattrace.Pseudofunctor.map₂_associator_inv` and
`Cattrace.Pseudofunctor.map₂_left_unitor_inv` (`Cattrace.Bicategory.StrongTransWhisker`: a pseudofunctor on the inverse associator
and on the inverse left unitor), one use of the interchange law (`whisker_exchange`, Mathlib), and the cancellation of
`F_{b,e}⁻¹ ; F_{b,e}`. `snk_comp`: `hN` is substituted; one interchange. `hubl_head`: `hA` is solved for
`φ_S ; τ₁⁻¹ ; τ₂⁻¹ ▷ x_P`; one interchange. `hubl_sink`: `hZ1`, `hZ2`, then `hTL`; one interchange. `hubl_main`: `hubl_head`,
`hubl_sink`, `hP` inverted, `hI`, and six uses of the interchange law, with the tactic `bicategory` between the steps.
`hubl_main'`: the fifteen texts are substituted, then `hubl_main`.

**The consumer.** `sxHubL` is one application of `hubl_main'`; it uses `snk_comp` twice (for `hZ1`, `hZ2`) and `pseudo_snk_nu` once,
at the pseudofunctor `tensorLeft A` (for `hTL`).

**Source.** No document states them; (HUB-L) is a proposition of the statement module of the hub form, and this is the formal layer
of its proof.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory

namespace Cattrace.SXHubAbstract

/-! ### A pseudofunctor on a pasting -/

/-- **A pseudofunctor on the pasting of `ν⁻¹` and a square.** For `νi : 1 ⟹ b′ ⊙ b` and `n : m ⊙ b′ ⟹ b′ ⊙ m′`, the 2-cell
`m ⊙ e ⟹ b′ ⊙ (m′ ⊙ (b ⊙ e))` ("insert `b′ ⊙ b` in front of `e`, pass `m` through `b′`") is carried by `F`, between the composition
constraints, to the same pasting of the carried cells `F_ι⁻¹ ; F νi ; F_{b′,b}` and `F_{m,b′}⁻¹ ; F n ; F_{b′,m′}`. -/
theorem pseudo_snk_nu {C : Type u} [Bicategory.{w, v} C] {D : Type u'} [Bicategory.{w', v'} D] (F : Pseudofunctor C D)
    {x y z : C} {m : x ⟶ x} {m' : y ⟶ y} {b' : x ⟶ y} {b : y ⟶ x} {e : x ⟶ z}
    (νi : 𝟙 x ⟶ b' ≫ b) (n : m ≫ b' ⟶ b' ≫ m') :
    (F.mapComp m e).inv ≫
        F.map₂ (m ◁ ((λ_ e).inv ≫ νi ▷ e ≫ (α_ b' b e).hom) ≫ (α_ m b' (b ≫ e)).inv ≫ n ▷ (b ≫ e) ≫
          (α_ b' m' (b ≫ e)).hom) ≫
        (F.mapComp b' (m' ≫ (b ≫ e))).hom ≫ F.map b' ◁ (F.mapComp m' (b ≫ e)).hom ≫
        F.map b' ◁ (F.map m' ◁ (F.mapComp b e).hom) =
      F.map m ◁ ((λ_ (F.map e)).inv ≫ ((F.mapId x).inv ≫ F.map₂ νi ≫ (F.mapComp b' b).hom) ▷ F.map e ≫
          (α_ (F.map b') (F.map b) (F.map e)).hom) ≫
        (α_ (F.map m) (F.map b') (F.map b ≫ F.map e)).inv ≫
        ((F.mapComp m b').inv ≫ F.map₂ n ≫ (F.mapComp b' m').hom) ▷ (F.map b ≫ F.map e) ≫
        (α_ (F.map b') (F.map m') (F.map b ≫ F.map e)).hom := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Cattrace.Pseudofunctor.map₂_associator_inv, Cattrace.Pseudofunctor.map₂_left_unitor_inv,
    Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_inv_hom_assoc]
  calc _ = 𝟙 _ ⊗≫ F.map m ◁ ((F.mapId x).inv ▷ F.map e) ⊗≫ F.map m ◁ (F.map₂ νi ▷ F.map e) ⊗≫
          F.map m ◁ ((F.mapComp b' b).hom ▷ F.map e) ⊗≫
          ((F.map m ≫ F.map b') ◁ (F.mapComp b e).inv ≫
            ((F.mapComp m b').inv ≫ F.map₂ n ≫ (F.mapComp b' m').hom) ▷ F.map (b ≫ e)) ⊗≫
          (F.map b' ≫ F.map m') ◁ (F.mapComp b e).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ F.map m ◁ ((F.mapId x).inv ▷ F.map e) ⊗≫ F.map m ◁ (F.map₂ νi ▷ F.map e) ⊗≫
          F.map m ◁ ((F.mapComp b' b).hom ▷ F.map e) ⊗≫
          (((F.mapComp m b').inv ≫ F.map₂ n ≫ (F.mapComp b' m').hom) ▷ (F.map b ≫ F.map e) ≫
            (F.map b' ≫ F.map m') ◁ (F.mapComp b e).inv) ⊗≫
          (F.map b' ≫ F.map m') ◁ (F.mapComp b e).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ F.map m ◁ ((F.mapId x).inv ▷ F.map e) ⊗≫ F.map m ◁ (F.map₂ νi ▷ F.map e) ⊗≫
          F.map m ◁ ((F.mapComp b' b).hom ▷ F.map e) ⊗≫
          ((F.mapComp m b').inv ≫ F.map₂ n ≫ (F.mapComp b' m').hom) ▷ (F.map b ≫ F.map e) ⊗≫
          (F.map b' ≫ F.map m') ◁ ((F.mapComp b e).inv ≫ (F.mapComp b e).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-! ### The sink pass at a composite sink -/

/-- **The sink pass at a composite sink.** Squares `n_f`, `n_g`, `n_{fg}` of the braiding at `(U, f)`, `(U, g)`, `(U, f ⊙ g)` with
the composition law `hN` (tensorators `τ_L`, `τ_R`), `ζ : b_I ⊙ L ≅ R`; `z_{fg}`, `z_g` the sink passes (the texts of the cell
`zbSnk`): `z_{fg}⁻¹` is `τ_L⁻¹`, `z_g⁻¹`, `n_f`, `τ_R`. -/
theorem snk_comp {p q r p' q' r' t : C} {fR : p ⟶ q} {gR : q ⟶ r} {fgR : p ⟶ r} {fL : p' ⟶ q'} {gL : q' ⟶ r'}
    {fgL : p' ⟶ r'} {bX : p ⟶ p'} {bY : q ⟶ q'} {bI : r ⟶ r'} {L : r' ⟶ t} {R : r ⟶ t}
    (nf : fR ≫ bY ≅ bX ≫ fL) (ng : gR ≫ bI ≅ bY ≫ gL) (nfg : fgR ≫ bI ≅ bX ≫ fgL)
    (τL : fR ≫ gR ≅ fgR) (τR : fL ≫ gL ≅ fgL) (ζ : bI ≫ L ≅ R)
    (zfg : bX ≫ (fgL ≫ L) ≅ fgR ≫ R) (zg : bY ≫ (gL ≫ L) ≅ gR ≫ R)
    (hzfg : zfg = (α_ bX fgL L).symm ≪≫ whiskerRightIso nfg.symm L ≪≫ α_ fgR bI L ≪≫ whiskerLeftIso fgR ζ)
    (hzg : zg = (α_ bY gL L).symm ≪≫ whiskerRightIso ng.symm L ≪≫ α_ gR bI L ≪≫ whiskerLeftIso gR ζ)
    (hN : nfg.hom = τL.inv ▷ bI ≫ ((α_ fR gR bI).hom ≫ fR ◁ ng.hom ≫ (α_ fR bY gL).inv ≫ nf.hom ▷ gL ≫
      (α_ bX fL gL).hom) ≫ bX ◁ τR.hom) :
    zfg.inv = 𝟙 _ ⊗≫ τL.inv ▷ R ⊗≫ fR ◁ zg.inv ⊗≫ nf.hom ▷ (gL ≫ L) ⊗≫ bX ◁ (τR.hom ▷ L) ⊗≫ 𝟙 _ := by
  subst hzfg hzg
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  rw [hN]
  calc _ = 𝟙 _ ⊗≫ (fgR ◁ ζ.inv ≫ τL.inv ▷ (bI ≫ L)) ⊗≫ fR ◁ (ng.hom ▷ L) ⊗≫ nf.hom ▷ (gL ≫ L) ⊗≫
          bX ◁ (τR.hom ▷ L) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (τL.inv ▷ R ≫ (fR ≫ gR) ◁ ζ.inv) ⊗≫ fR ◁ (ng.hom ▷ L) ⊗≫ nf.hom ▷ (gL ≫ L) ⊗≫
          bX ◁ (τR.hom ▷ L) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-! ### (HUB-L) -/

/-- **The source side of (HUB-L).** The tensorators at `(E* b′, X_P)` and `(E*, b′)` backwards with the re-bracketing `φ_S`
(`hA`: their associativity) are the tensorators at `(E*, K)` and `(b′, X_P)` backwards; the box `M` passes `L•` (`l_M`) and
`E* ⊗ U` (`i_{M2}`). -/
theorem hubl_head {oA oI oV oX : C} {M : oA ⟶ oA} {Li : oA ⟶ oI} {MI : oI ⟶ oI} {gS gS' c1 : oI ⟶ oV}
    {xP : oV ⟶ oV} {sL : oI ⟶ oX} {p' kV : oX ⟶ oV} {mX : oX ⟶ oX}
    (φS : gS ≅ gS') (τ1 : c1 ≫ xP ≅ gS') (τ2 : sL ≫ p' ≅ c1) (τ4 : sL ≫ kV ≅ gS) (τ5 : p' ≫ xP ≅ kV)
    (lM : M ≫ Li ≅ Li ≫ MI) (iM2 : MI ≫ sL ≅ sL ≫ mX)
    (hA : τ1.hom ≫ φS.inv = τ2.inv ▷ xP ≫ (α_ sL p' xP).hom ≫ sL ◁ τ5.hom ≫ τ4.hom) :
    ∃ H : M ≫ (Li ≫ gS) ⟶ Li ≫ (sL ≫ (mX ≫ (p' ≫ xP))),
      H = 𝟙 _ ⊗≫ (M ≫ Li) ◁ φS.hom ⊗≫ (M ≫ Li) ◁ τ1.inv ⊗≫ lM.hom ▷ (c1 ≫ xP) ⊗≫
          (Li ≫ MI) ◁ (τ2.inv ▷ xP) ⊗≫ Li ◁ (iM2.hom ▷ (p' ≫ xP)) ⊗≫ 𝟙 _ ∧
      H = 𝟙 _ ⊗≫ (M ≫ Li) ◁ τ4.inv ⊗≫ (M ≫ Li ≫ sL) ◁ τ5.inv ⊗≫ lM.hom ▷ (sL ≫ p' ≫ xP) ⊗≫
          Li ◁ (iM2.hom ▷ (p' ≫ xP)) ⊗≫ 𝟙 _ := by
  have hA' : φS.hom ≫ τ1.inv ≫ τ2.inv ▷ xP = τ4.inv ≫ sL ◁ τ5.inv ≫ (α_ sL p' xP).inv := by
    have h := congrArg (fun t => φS.hom ≫ τ1.inv ≫ t ≫ τ4.inv ≫ sL ◁ τ5.inv ≫ (α_ sL p' xP).inv) hA
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
      whiskerLeft_hom_inv_assoc] at h
    exact h.symm
  refine ⟨_, rfl, ?_⟩
  calc _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ φS.hom ⊗≫ (M ≫ Li) ◁ τ1.inv ⊗≫ (lM.hom ▷ c1 ≫ (Li ≫ MI) ◁ τ2.inv) ▷ xP ⊗≫
          Li ◁ (iM2.hom ▷ (p' ≫ xP)) ⊗≫ 𝟙 (Li ≫ (sL ≫ (mX ≫ (p' ≫ xP)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ φS.hom ⊗≫ (M ≫ Li) ◁ τ1.inv ⊗≫ ((M ≫ Li) ◁ τ2.inv ≫ lM.hom ▷ (sL ≫ p')) ▷ xP ⊗≫
          Li ◁ (iM2.hom ▷ (p' ≫ xP)) ⊗≫ 𝟙 (Li ≫ (sL ≫ (mX ≫ (p' ≫ xP)))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (φS.hom ≫ τ1.inv ≫ τ2.inv ▷ xP) ⊗≫ lM.hom ▷ (sL ≫ p' ≫ xP) ⊗≫
          Li ◁ (iM2.hom ▷ (p' ≫ xP)) ⊗≫ 𝟙 (Li ≫ (sL ≫ (mX ≫ (p' ≫ xP)))) := by
        bicategory
    _ = _ := by
        rw [hA']
        bicategory

/-- **The sink side of (HUB-L).** `S`: the tensorator at `(U ⊗ M, E)`, `σ = U_A ⊗ bigSqSnkNu`, the tensorator `τ₃` at
`(b′, X_M b E)` inverted, the sink pass `z_N` at `X_M b E` inverted — equal to: `ν_L⁻¹` inserted, `M` through `U_A ⊗ b′` (`n_M`), the
sink pass `z_E` at `E` inverted, the squares `n_b`, `n_{XM}` of `b`, the tensorators `τ_{bE}`, `τ_{M,bE}`. From `hZ1`, `hZ2`
(`snk_comp` twice) and `hTL` (`pseudo_snk_nu` at `U_A ⊗ −`). -/
theorem hubl_sink {oR oW oX oU oV oI oA : C}
    {eR eME eBN : oW ⟶ oR} {R : oR ⟶ oA} {L : oI ⟶ oA} {mW : oW ⟶ oW} {w' : oW ⟶ oU} {w : oU ⟶ oW} {mU : oU ⟶ oU}
    {nR bER : oU ⟶ oR} {dd : oW ⟶ oX} {dU : oU ⟶ oV} {eL : oX ⟶ oI} {nL bEL : oV ⟶ oI} {p : oV ⟶ oX}
    {xM : oV ⟶ oV}
    (τME : mW ≫ eR ≅ eME) (σ : eME ≅ eBN) (τ3 : w' ≫ nR ≅ eBN) (τLMbE : mU ≫ bER ≅ nR) (τLbE : w ≫ eR ≅ bER)
    (zN : dU ≫ (nL ≫ L) ≅ nR ≫ R) (zB : dU ≫ (bEL ≫ L) ≅ bER ≫ R) (zE : dd ≫ (eL ≫ L) ≅ eR ≫ R)
    (νL : w' ≫ w ≅ 𝟙 oW) (nM : mW ≫ w' ≅ w' ≫ mU) (nb : w ≫ dd ≅ dU ≫ p) (nXM : mU ≫ dU ≅ dU ≫ xM)
    (τbE : p ≫ eL ≅ bEL) (τMbE : xM ≫ bEL ≅ nL)
    (hZ1 : zN.inv = 𝟙 _ ⊗≫ τLMbE.inv ▷ R ⊗≫ mU ◁ zB.inv ⊗≫ nXM.hom ▷ (bEL ≫ L) ⊗≫ dU ◁ (τMbE.hom ▷ L) ⊗≫ 𝟙 _)
    (hZ2 : zB.inv = 𝟙 _ ⊗≫ τLbE.inv ▷ R ⊗≫ w ◁ zE.inv ⊗≫ nb.hom ▷ (eL ≫ L) ⊗≫ dU ◁ (τbE.hom ▷ L) ⊗≫ 𝟙 _)
    (hTL : τME.hom ≫ σ.hom ≫ τ3.inv ≫ w' ◁ τLMbE.inv ≫ w' ◁ (mU ◁ τLbE.inv) =
      mW ◁ ((λ_ eR).inv ≫ νL.inv ▷ eR ≫ (α_ w' w eR).hom) ≫ (α_ mW w' (w ≫ eR)).inv ≫ nM.hom ▷ (w ≫ eR) ≫
        (α_ w' mU (w ≫ eR)).hom) :
    ∃ S : mW ≫ (eR ≫ R) ⟶ w' ≫ (dU ≫ (nL ≫ L)),
      S = 𝟙 _ ⊗≫ τME.hom ▷ R ⊗≫ σ.hom ▷ R ⊗≫ τ3.inv ▷ R ⊗≫ w' ◁ zN.inv ⊗≫ 𝟙 _ ∧
      S = 𝟙 _ ⊗≫ mW ◁ (νL.inv ▷ (eR ≫ R)) ⊗≫ nM.hom ▷ (w ≫ (eR ≫ R)) ⊗≫ (w' ≫ mU ≫ w) ◁ zE.inv ⊗≫
          (w' ≫ mU) ◁ (nb.hom ▷ (eL ≫ L)) ⊗≫ w' ◁ (nXM.hom ▷ (p ≫ (eL ≫ L))) ⊗≫
          (w' ≫ dU ≫ xM) ◁ (τbE.hom ▷ L) ⊗≫ (w' ≫ dU) ◁ (τMbE.hom ▷ L) ⊗≫ 𝟙 _ := by
  refine ⟨_, rfl, ?_⟩
  calc _ = 𝟙 _ ⊗≫ (τME.hom ≫ σ.hom ≫ τ3.inv ≫ w' ◁ τLMbE.inv ≫ w' ◁ (mU ◁ τLbE.inv)) ▷ R ⊗≫
          (w' ≫ mU ≫ w) ◁ zE.inv ⊗≫ (w' ≫ mU) ◁ (nb.hom ▷ (eL ≫ L)) ⊗≫
          w' ◁ ((mU ≫ dU) ◁ (τbE.hom ▷ L) ≫ nXM.hom ▷ (bEL ≫ L)) ⊗≫ (w' ≫ dU) ◁ (τMbE.hom ▷ L) ⊗≫
          𝟙 (w' ≫ (dU ≫ (nL ≫ L))) := by
        rw [hZ1, hZ2]
        bicategory
    _ = 𝟙 _ ⊗≫ (mW ◁ ((λ_ eR).inv ≫ νL.inv ▷ eR ≫ (α_ w' w eR).hom) ≫ (α_ mW w' (w ≫ eR)).inv ≫
            nM.hom ▷ (w ≫ eR) ≫ (α_ w' mU (w ≫ eR)).hom) ▷ R ⊗≫
          (w' ≫ mU ≫ w) ◁ zE.inv ⊗≫ (w' ≫ mU) ◁ (nb.hom ▷ (eL ≫ L)) ⊗≫
          w' ◁ ((mU ≫ dU) ◁ (τbE.hom ▷ L) ≫ nXM.hom ▷ (bEL ≫ L)) ⊗≫ (w' ≫ dU) ◁ (τMbE.hom ▷ L) ⊗≫
          𝟙 (w' ≫ (dU ≫ (nL ≫ L))) := by
        rw [hTL]
    _ = 𝟙 _ ⊗≫ (mW ◁ ((λ_ eR).inv ≫ νL.inv ▷ eR ≫ (α_ w' w eR).hom) ≫ (α_ mW w' (w ≫ eR)).inv ≫
            nM.hom ▷ (w ≫ eR) ≫ (α_ w' mU (w ≫ eR)).hom) ▷ R ⊗≫
          (w' ≫ mU ≫ w) ◁ zE.inv ⊗≫ (w' ≫ mU) ◁ (nb.hom ▷ (eL ≫ L)) ⊗≫
          w' ◁ (nXM.hom ▷ ((p ≫ eL) ≫ L) ≫ (dU ≫ xM) ◁ (τbE.hom ▷ L)) ⊗≫ (w' ≫ dU) ◁ (τMbE.hom ▷ L) ⊗≫
          𝟙 (w' ≫ (dU ≫ (nL ≫ L))) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **(HUB-L), in any bicategory.** The conclusion is the text of `SXHubL` on abstract letters: on the left the cell
`curl′` between the half-frame forms (`sxCurlFr'`: the re-bracketings, the box `P` out of the source through the tail — the cell
`passLoSrc` inverted —, the box `M` into the sink through the head — `passLoSnk` —, `σ = U_A ⊗ bigSqSnkNu`, the cell `ζ` inverted);
on the right `open ▷ 𝖰`, `snkE⁻¹`, `ev ◁ ψ_L ▷ tl`, `srcE⁻¹`, `𝖰* ◁ close` (the cells of the statement module). -/
theorem hubl_main {oA oI oR oV oW oX oU : C}
    {M P : oA ⟶ oA} {Li : oA ⟶ oI} {L : oI ⟶ oA} {Ri : oA ⟶ oR} {R : oR ⟶ oA}
    {a : oV ⟶ oW} {ai : oW ⟶ oV} {eR eME eBN : oW ⟶ oR} {eL : oX ⟶ oI} {sR : oR ⟶ oW} {sL : oI ⟶ oX}
    {gS gS' c1 : oI ⟶ oV} {kV p' : oX ⟶ oV} {xP xM mV : oV ⟶ oV} {pW mW : oW ⟶ oW} {PR : oR ⟶ oR}
    {pP mX : oX ⟶ oX} {PI MI : oI ⟶ oI} {mU : oU ⟶ oU} {p : oV ⟶ oX} {w' : oW ⟶ oU} {w : oU ⟶ oW}
    {dd : oW ⟶ oX} {bb : oX ⟶ oW} {dU : oU ⟶ oV} {nR bER : oU ⟶ oR} {nL bEL : oV ⟶ oI}
    (φS : gS ≅ gS') (τ1 : c1 ≫ xP ≅ gS') (τ2 : sL ≫ p' ≅ c1) (τ4 : sL ≫ kV ≅ gS) (τ5 : p' ≫ xP ≅ kV)
    (rP : PR ≫ R ≅ R ≫ P) (iP : eR ≫ PR ≅ pW ≫ eR) (zP : xP ≫ a ≅ a ≫ pW)
    (lM : M ≫ Li ≅ Li ≫ MI) (iM1 : MI ≫ c1 ≅ c1 ≫ mV) (iM2 : MI ≫ sL ≅ sL ≫ mX) (iM3 : mX ≫ p' ≅ p' ≫ mV)
    (zM : mV ≫ a ≅ a ≫ mW) (τME : mW ≫ eR ≅ eME) (σ : eME ≅ eBN) (τ3 : w' ≫ nR ≅ eBN)
    (zS : Ri ≫ sR ≅ Li ≫ (sL ≫ bb)) (Θ : bb ≫ ai ≅ p' ≫ a ≫ w' ≫ dU)
    (zN : dU ≫ (nL ≫ L) ≅ nR ≫ R) (zB : dU ≫ (bEL ≫ L) ≅ bER ≫ R) (zE : dd ≫ (eL ≫ L) ≅ eR ≫ R)
    (kP : pW ≫ dd ≅ dd ≫ pP) (νL : w' ≫ w ≅ 𝟙 oW) (nM : mW ≫ w' ≅ w' ≫ mU) (nb : w ≫ dd ≅ dU ≫ p)
    (nXM : mU ≫ dU ≅ dU ≫ xM) (i₂ : pP ≫ eL ≅ eL ≫ PI) (lN : PI ≫ L ≅ L ≫ P)
    (τbE : p ≫ eL ≅ bEL) (τMbE : xM ≫ bEL ≅ nL) (τLMbE : mU ≫ bER ≅ nR) (τLbE : w ≫ eR ≅ bER)
    (hA : τ1.hom ≫ φS.inv = τ2.inv ▷ xP ≫ (α_ sL p' xP).hom ≫ sL ◁ τ5.hom ≫ τ4.hom)
    (hI : iM1.hom = MI ◁ τ2.inv ≫ (α_ MI sL p').inv ≫ iM2.hom ▷ p' ≫ (α_ sL mX p').hom ≫ sL ◁ iM3.hom ≫
      (α_ sL p' mV).inv ≫ τ2.hom ▷ mV)
    (hP : whiskerRightIso zE P ≪≫
        (Iso.refl ((eR ≫ R) ≫ P) ≪⊗≫ whiskerLeftIso eR rP.symm ≪⊗≫ whiskerRightIso iP R ≪⊗≫
          Iso.refl (pW ≫ (eR ≫ R))) =
      Iso.refl ((dd ≫ (eL ≫ L)) ≫ P) ≪⊗≫ whiskerLeftIso (dd ≫ eL) lN.symm ≪⊗≫
        whiskerLeftIso dd (whiskerRightIso i₂.symm L) ≪⊗≫ whiskerRightIso kP.symm (eL ≫ L) ≪⊗≫
        whiskerLeftIso pW zE ≪⊗≫ Iso.refl (pW ≫ (eR ≫ R)))
    (hZ1 : zN.inv = 𝟙 _ ⊗≫ τLMbE.inv ▷ R ⊗≫ mU ◁ zB.inv ⊗≫ nXM.hom ▷ (bEL ≫ L) ⊗≫ dU ◁ (τMbE.hom ▷ L) ⊗≫ 𝟙 _)
    (hZ2 : zB.inv = 𝟙 _ ⊗≫ τLbE.inv ▷ R ⊗≫ w ◁ zE.inv ⊗≫ nb.hom ▷ (eL ≫ L) ⊗≫ dU ◁ (τbE.hom ▷ L) ⊗≫ 𝟙 _)
    (hTL : τME.hom ≫ σ.hom ≫ τ3.inv ≫ w' ◁ τLMbE.inv ≫ w' ◁ (mU ◁ τLbE.inv) =
      mW ◁ ((λ_ eR).inv ≫ νL.inv ▷ eR ≫ (α_ w' w eR).hom) ≫ (α_ mW w' (w ≫ eR)).inv ≫ nM.hom ▷ (w ≫ eR) ≫
        (α_ w' mU (w ≫ eR)).hom) :
    ((whiskerLeftIso M (α_ Li (gS ≫ a) (eR ≫ R) ≪≫ whiskerLeftIso Li (α_ gS a (eR ≫ R))).symm ≪≫
          (α_ M (Li ≫ (gS ≫ a)) (eR ≫ R)).symm).symm ≪≫
        ((whiskerLeftIso M
              (whiskerLeftIso Li (whiskerRightIso φS (a ≫ eR ≫ R)) ≪≫
                (Iso.refl ((Li ≫ c1 ≫ a ≫ eR ≫ R) ≫ P) ≪⊗≫
                  whiskerLeftIso (Li ≫ c1)
                    (Iso.refl ((a ≫ eR ≫ R) ≫ P) ≪⊗≫ whiskerLeftIso (a ≫ eR) rP.symm ≪⊗≫
                      whiskerLeftIso a (whiskerRightIso iP R) ≪⊗≫ whiskerRightIso zP.symm (eR ≫ R) ≪⊗≫
                      Iso.refl (xP ≫ (a ≫ eR ≫ R))) ≪⊗≫
                  whiskerLeftIso Li (whiskerRightIso τ1 (a ≫ eR ≫ R)) ≪⊗≫
                  Iso.refl (Li ≫ gS' ≫ a ≫ eR ≫ R)).symm) ≪≫
            (α_ M (Li ≫ c1 ≫ a ≫ eR ≫ R) P).symm ≪≫
            whiskerRightIso
              ((Iso.refl (M ≫ (Li ≫ c1 ≫ a ≫ eR ≫ R)) ≪⊗≫
                  whiskerRightIso
                    (Iso.refl (M ≫ (Li ≫ c1 ≫ a)) ≪⊗≫ whiskerRightIso lM (c1 ≫ a) ≪⊗≫
                      whiskerLeftIso Li (whiskerRightIso iM1 a) ≪⊗≫ whiskerLeftIso (Li ≫ c1) zM ≪⊗≫
                      Iso.refl ((Li ≫ c1 ≫ a) ≫ mW)) (eR ≫ R) ≪⊗≫
                  whiskerLeftIso (Li ≫ c1 ≫ a) (whiskerRightIso τME R) ≪⊗≫
                  Iso.refl (Li ≫ c1 ≫ a ≫ eME ≫ R)) ≪≫
                whiskerLeftIso Li (whiskerLeftIso c1 (whiskerLeftIso a (whiskerRightIso σ R)))) P) ≪≫
          whiskerRightIso
            (Iso.refl (Ri ≫ sR ≫ ai ≫ nL ≫ L) ≪⊗≫ whiskerRightIso zS (ai ≫ nL ≫ L) ≪⊗≫
              whiskerLeftIso (Li ≫ sL)
                (Iso.refl (bb ≫ (ai ≫ nL ≫ L)) ≪⊗≫ whiskerRightIso Θ (nL ≫ L) ≪⊗≫
                  whiskerLeftIso (p' ≫ a ≫ w') zN ≪⊗≫ whiskerLeftIso (p' ≫ a) (whiskerRightIso τ3 R) ≪⊗≫
                  Iso.refl (p' ≫ (a ≫ eBN ≫ R))) ≪⊗≫
              whiskerLeftIso Li (whiskerRightIso τ2 (a ≫ eBN ≫ R)) ≪⊗≫
              Iso.refl (Li ≫ c1 ≫ a ≫ eBN ≫ R)).symm P) ≪≫
        (whiskerRightIso (α_ Ri sR (ai ≫ (nL ≫ L))).symm P ≪≫ α_ (Ri ≫ sR) (ai ≫ (nL ≫ L)) P)).hom =
      (Iso.refl (M ≫ (Li ≫ (gS ≫ a))) ≪⊗≫ whiskerLeftIso (M ≫ Li) (whiskerRightIso τ4.symm a) ≪⊗≫
            whiskerLeftIso (M ≫ Li ≫ sL) (whiskerRightIso τ5.symm a) ≪⊗≫
            whiskerRightIso lM (sL ≫ p' ≫ xP ≫ a) ≪⊗≫
            whiskerLeftIso Li (whiskerRightIso iM2 (p' ≫ xP ≫ a)) ≪⊗≫
            Iso.refl ((Li ≫ sL) ≫ (mX ≫ (p' ≫ (xP ≫ a))))).hom ▷ (eR ≫ R) ≫
        ((Li ≫ sL) ≫ (mX ≫ (p' ≫ (xP ≫ a)))) ◁ zE.inv ≫
        (α_ (Li ≫ sL) (mX ≫ (p' ≫ (xP ≫ a))) (dd ≫ (eL ≫ L))).hom ≫
        (Li ≫ sL) ◁ (α_ (mX ≫ (p' ≫ (xP ≫ a))) dd (eL ≫ L)).inv ≫
        (Li ≫ sL) ◁
          ((Iso.refl ((mX ≫ (p' ≫ (xP ≫ a))) ≫ dd) ≪⊗≫ whiskerLeftIso (mX ≫ p') (whiskerRightIso zP dd) ≪⊗≫
              whiskerLeftIso (mX ≫ p' ≫ a) kP ≪⊗≫ whiskerRightIso iM3 (a ≫ dd ≫ pP) ≪⊗≫
              whiskerLeftIso p' (whiskerRightIso zM (dd ≫ pP)) ≪⊗≫
              whiskerLeftIso (p' ≫ a ≫ mW) (whiskerRightIso νL.symm (dd ≫ pP)) ≪⊗≫
              whiskerLeftIso (p' ≫ a) (whiskerRightIso nM (w ≫ dd ≫ pP)) ≪⊗≫
              whiskerLeftIso (p' ≫ a ≫ w' ≫ mU) (whiskerRightIso nb pP) ≪⊗≫
              whiskerLeftIso (p' ≫ a ≫ w') (whiskerRightIso nXM (p ≫ pP)) ≪⊗≫
              whiskerRightIso Θ.symm (xM ≫ p ≫ pP) ≪⊗≫
              Iso.refl (bb ≫ (ai ≫ (xM ≫ (p ≫ pP))))).hom ▷ (eL ≫ L)) ≫
        (Li ≫ sL) ◁ (α_ bb (ai ≫ (xM ≫ (p ≫ pP))) (eL ≫ L)).hom ≫
        (α_ (Li ≫ sL) bb ((ai ≫ (xM ≫ (p ≫ pP))) ≫ (eL ≫ L))).inv ≫
        (zS ≪≫ (α_ Li sL bb).symm).inv ▷ ((ai ≫ (xM ≫ (p ≫ pP))) ≫ (eL ≫ L)) ≫
        (Ri ≫ sR) ◁
          (Iso.refl ((ai ≫ (xM ≫ (p ≫ pP))) ≫ (eL ≫ L)) ≪⊗≫
            whiskerLeftIso (ai ≫ xM ≫ p) (whiskerRightIso i₂ L) ≪⊗≫
            whiskerLeftIso (ai ≫ xM ≫ p ≫ eL) lN ≪⊗≫ whiskerLeftIso (ai ≫ xM) (whiskerRightIso τbE (L ≫ P)) ≪⊗≫
            whiskerLeftIso ai (whiskerRightIso τMbE (L ≫ P)) ≪⊗≫ Iso.refl ((ai ≫ (nL ≫ L)) ≫ P)).hom := by
  obtain ⟨H, hH, hH'⟩ := hubl_head (M := M) (Li := Li) φS τ1 τ2 τ4 τ5 lM iM2 hA
  obtain ⟨S, hS, hS'⟩ := hubl_sink (R := R) (L := L) τME σ τ3 τLMbE τLbE zN zB zE νL nM nb nXM τbE τMbE hZ1 hZ2 hTL
  obtain ⟨B, hB⟩ : ∃ B : pW ≫ (eR ≫ R) ⟶ (eR ≫ R) ≫ P, B = 𝟙 _ ⊗≫ iP.inv ▷ R ⊗≫ eR ◁ rP.hom ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨TP, hTP⟩ : ∃ TP : xP ≫ (a ≫ (eR ≫ R)) ⟶ (a ≫ (eR ≫ R)) ≫ P,
      TP = 𝟙 _ ⊗≫ zP.hom ▷ (eR ≫ R) ⊗≫ a ◁ B ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : mV ≫ (a ≫ (eR ≫ R)) ⟶ a ≫ (eBN ≫ R),
      Ψ = 𝟙 _ ⊗≫ zM.hom ▷ (eR ≫ R) ⊗≫ a ◁ (τME.hom ▷ R) ⊗≫ a ◁ (σ.hom ▷ R) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : M ≫ (Li ≫ c1) ⟶ Li ≫ (sL ≫ (mX ≫ p')),
      Λ = 𝟙 _ ⊗≫ lM.hom ▷ c1 ⊗≫ (Li ≫ MI) ◁ τ2.inv ⊗≫ Li ◁ (iM2.hom ▷ p') ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : mX ≫ (p' ≫ a) ⟶ p' ≫ (a ≫ (w' ≫ (mU ≫ w))),
      N = 𝟙 _ ⊗≫ iM3.hom ▷ a ⊗≫ p' ◁ zM.hom ⊗≫ (p' ≫ a ≫ mW) ◁ νL.inv ⊗≫ (p' ≫ a) ◁ (nM.hom ▷ w) ⊗≫ 𝟙 _ :=
    ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : mX ≫ (p' ≫ (a ≫ dd)) ⟶ p' ≫ (a ≫ (w' ≫ (dU ≫ (xM ≫ p)))),
      N₂ = 𝟙 _ ⊗≫ N ▷ dd ⊗≫ (p' ≫ a ≫ w' ≫ mU) ◁ nb.hom ⊗≫ (p' ≫ a ≫ w') ◁ (nXM.hom ▷ p) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : pP ≫ (eL ≫ L) ⟶ (eL ≫ L) ≫ P, W = 𝟙 _ ⊗≫ i₂.hom ▷ L ⊗≫ eL ◁ lN.hom ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Cl, hCl⟩ : ∃ Cl : (xM ≫ (p ≫ pP)) ≫ (eL ≫ L) ⟶ (nL ≫ L) ≫ P,
      Cl = 𝟙 _ ⊗≫ (xM ≫ p) ◁ W ⊗≫ xM ◁ (τbE.hom ▷ (L ≫ P)) ⊗≫ τMbE.hom ▷ (L ≫ P) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Li ≫ (sL ≫ (p' ≫ (a ≫ (w' ≫ dU)))) ⟶ Ri ≫ (sR ≫ ai),
      Z = 𝟙 _ ⊗≫ (Li ≫ sL) ◁ Θ.inv ⊗≫ zS.inv ▷ ai ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  -- (PASS-snk) inverted, as an equation of 2-cells
  have hP' : B ≫ zE.inv ▷ P =
      𝟙 _ ⊗≫ pW ◁ zE.inv ⊗≫ kP.hom ▷ (eL ≫ L) ⊗≫ dd ◁ W ⊗≫ 𝟙 ((dd ≫ (eL ≫ L)) ≫ P) := by
    have h := congrArg Iso.inv hP
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp,
      BicategoricalCoherence.iso] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rw [hB]
      bicategory
    · rw [hW]
      bicategory
  -- the tensorator at `(E*, b′)` and its inverse around the cells behind the source
  have hconj : τ2.hom ▷ (mV ≫ (a ≫ (eR ≫ R))) ≫ c1 ◁ Ψ ≫ τ2.inv ▷ (a ≫ (eBN ≫ R)) = (sL ≫ p') ◁ Ψ := by
    rw [whisker_exchange, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp, Iso.refl_hom, BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (φS.hom ▷ (a ≫ (eR ≫ R))) ⊗≫ (M ≫ Li) ◁ (τ1.inv ▷ (a ≫ (eR ≫ R))) ⊗≫
          (M ≫ (Li ≫ c1)) ◁ TP ⊗≫ lM.hom ▷ (c1 ≫ ((a ≫ (eR ≫ R)) ≫ P)) ⊗≫
          (Li ≫ MI) ◁ (τ2.inv ▷ ((a ≫ (eR ≫ R)) ≫ P)) ⊗≫ Li ◁ (iM2.hom ▷ (p' ≫ ((a ≫ (eR ≫ R)) ≫ P))) ⊗≫
          (Li ≫ sL) ◁ (iM3.hom ▷ ((a ≫ (eR ≫ R)) ≫ P)) ⊗≫
          Li ◁ ((τ2.hom ▷ (mV ≫ (a ≫ (eR ≫ R))) ≫ c1 ◁ Ψ ≫ τ2.inv ▷ (a ≫ (eBN ≫ R))) ▷ P) ⊗≫
          (Li ≫ sL ≫ p' ≫ a) ◁ ((τ3.inv ▷ R) ▷ P) ⊗≫ (Li ≫ sL ≫ p' ≫ a ≫ w') ◁ (zN.inv ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [hI, hΨ, hTP, hB]
        bicategory
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (φS.hom ▷ (a ≫ (eR ≫ R))) ⊗≫ (M ≫ Li) ◁ (τ1.inv ▷ (a ≫ (eR ≫ R))) ⊗≫
          (M ≫ (Li ≫ c1)) ◁ TP ⊗≫ lM.hom ▷ (c1 ≫ ((a ≫ (eR ≫ R)) ≫ P)) ⊗≫
          (Li ≫ MI) ◁ (τ2.inv ▷ ((a ≫ (eR ≫ R)) ≫ P)) ⊗≫ Li ◁ (iM2.hom ▷ (p' ≫ ((a ≫ (eR ≫ R)) ≫ P))) ⊗≫
          (Li ≫ sL) ◁ (iM3.hom ▷ ((a ≫ (eR ≫ R)) ≫ P)) ⊗≫
          Li ◁ (((sL ≫ p') ◁ Ψ) ▷ P) ⊗≫
          (Li ≫ sL ≫ p' ≫ a) ◁ ((τ3.inv ▷ R) ▷ P) ⊗≫ (Li ≫ sL ≫ p' ≫ a ≫ w') ◁ (zN.inv ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [hconj]
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (φS.hom ▷ (a ≫ (eR ≫ R))) ⊗≫ (M ≫ Li) ◁ (τ1.inv ▷ (a ≫ (eR ≫ R))) ⊗≫
          ((M ≫ (Li ≫ c1)) ◁ TP ≫ Λ ▷ ((a ≫ (eR ≫ R)) ≫ P)) ⊗≫
          (Li ≫ sL) ◁ (iM3.hom ▷ ((a ≫ (eR ≫ R)) ≫ P)) ⊗≫ (Li ≫ sL ≫ p') ◁ (zM.hom ▷ ((eR ≫ R) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a) ◁ (S ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [hΨ, hΛ, hS]
        bicategory
    _ = 𝟙 _ ⊗≫ (M ≫ Li) ◁ (φS.hom ▷ (a ≫ (eR ≫ R))) ⊗≫ (M ≫ Li) ◁ (τ1.inv ▷ (a ≫ (eR ≫ R))) ⊗≫
          (Λ ▷ (xP ≫ (a ≫ (eR ≫ R))) ≫ (Li ≫ (sL ≫ (mX ≫ p'))) ◁ TP) ⊗≫
          (Li ≫ sL) ◁ (iM3.hom ▷ ((a ≫ (eR ≫ R)) ≫ P)) ⊗≫ (Li ≫ sL ≫ p') ◁ (zM.hom ▷ ((eR ≫ R) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a) ◁ (S ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ H ▷ (a ≫ (eR ≫ R)) ⊗≫ (Li ≫ sL ≫ mX ≫ p') ◁ (zP.hom ▷ (eR ≫ R)) ⊗≫
          (Li ≫ sL ≫ mX ≫ p' ≫ a) ◁ B ⊗≫
          (Li ≫ sL) ◁ (N ▷ ((eR ≫ R) ≫ P) ≫ (p' ≫ (a ≫ (w' ≫ (mU ≫ w)))) ◁ (zE.inv ▷ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ mU) ◁ (nb.hom ▷ ((eL ≫ L) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w') ◁ (nXM.hom ▷ (p ≫ ((eL ≫ L) ≫ P))) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU ≫ xM) ◁ ((τbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU) ◁ ((τMbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [hH, hΛ, hTP, hS', hN]
        bicategory
    _ = 𝟙 _ ⊗≫ H ▷ (a ≫ (eR ≫ R)) ⊗≫ (Li ≫ sL ≫ mX ≫ p') ◁ (zP.hom ▷ (eR ≫ R)) ⊗≫
          (Li ≫ sL ≫ mX ≫ p' ≫ a) ◁ B ⊗≫
          (Li ≫ sL) ◁ ((mX ≫ (p' ≫ a)) ◁ (zE.inv ▷ P) ≫ N ▷ ((dd ≫ (eL ≫ L)) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ mU) ◁ (nb.hom ▷ ((eL ≫ L) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w') ◁ (nXM.hom ▷ (p ≫ ((eL ≫ L) ≫ P))) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU ≫ xM) ◁ ((τbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU) ◁ ((τMbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ H ▷ (a ≫ (eR ≫ R)) ⊗≫ (Li ≫ sL ≫ mX ≫ p') ◁ (zP.hom ▷ (eR ≫ R)) ⊗≫
          (Li ≫ sL ≫ mX ≫ p' ≫ a) ◁ (B ≫ zE.inv ▷ P) ⊗≫
          (Li ≫ sL) ◁ (N ▷ ((dd ≫ (eL ≫ L)) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ mU) ◁ (nb.hom ▷ ((eL ≫ L) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w') ◁ (nXM.hom ▷ (p ≫ ((eL ≫ L) ≫ P))) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU ≫ xM) ◁ ((τbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU) ◁ ((τMbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ H ▷ (a ≫ (eR ≫ R)) ⊗≫
          (Li ≫ sL ≫ mX ≫ p') ◁ (zP.hom ▷ (eR ≫ R) ≫ (a ≫ pW) ◁ zE.inv) ⊗≫
          (Li ≫ sL ≫ mX ≫ p' ≫ a) ◁ (kP.hom ▷ (eL ≫ L)) ⊗≫ (Li ≫ sL ≫ mX ≫ p' ≫ a ≫ dd) ◁ W ⊗≫
          (Li ≫ sL) ◁ (N ▷ ((dd ≫ (eL ≫ L)) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ mU) ◁ (nb.hom ▷ ((eL ≫ L) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w') ◁ (nXM.hom ▷ (p ≫ ((eL ≫ L) ≫ P))) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU ≫ xM) ◁ ((τbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU) ◁ ((τMbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [hP']
        bicategory
    _ = 𝟙 _ ⊗≫ H ▷ (a ≫ (eR ≫ R)) ⊗≫
          (Li ≫ sL ≫ mX ≫ p') ◁ ((xP ≫ a) ◁ zE.inv ≫ zP.hom ▷ (dd ≫ (eL ≫ L))) ⊗≫
          (Li ≫ sL ≫ mX ≫ p' ≫ a) ◁ (kP.hom ▷ (eL ≫ L)) ⊗≫ (Li ≫ sL ≫ mX ≫ p' ≫ a ≫ dd) ◁ W ⊗≫
          (Li ≫ sL) ◁ (N ▷ ((dd ≫ (eL ≫ L)) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ mU) ◁ (nb.hom ▷ ((eL ≫ L) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w') ◁ (nXM.hom ▷ (p ≫ ((eL ≫ L) ≫ P))) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU ≫ xM) ◁ ((τbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU) ◁ ((τMbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ H ▷ (a ≫ (eR ≫ R)) ⊗≫ (Li ≫ sL ≫ mX ≫ p' ≫ xP ≫ a) ◁ zE.inv ⊗≫
          (Li ≫ sL ≫ mX ≫ p') ◁ (zP.hom ▷ (dd ≫ (eL ≫ L))) ⊗≫
          (Li ≫ sL ≫ mX ≫ p' ≫ a) ◁ (kP.hom ▷ (eL ≫ L)) ⊗≫
          (Li ≫ sL) ◁ ((mX ≫ (p' ≫ (a ≫ dd))) ◁ W ≫ N₂ ▷ ((eL ≫ L) ≫ P)) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU ≫ xM) ◁ ((τbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU) ◁ ((τMbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [hN₂]
        bicategory
    _ = 𝟙 _ ⊗≫ H ▷ (a ≫ (eR ≫ R)) ⊗≫ (Li ≫ sL ≫ mX ≫ p' ≫ xP ≫ a) ◁ zE.inv ⊗≫
          (Li ≫ sL ≫ mX ≫ p') ◁ (zP.hom ▷ (dd ≫ (eL ≫ L))) ⊗≫
          (Li ≫ sL ≫ mX ≫ p' ≫ a) ◁ (kP.hom ▷ (eL ≫ L)) ⊗≫
          (Li ≫ sL) ◁ (N₂ ▷ (pP ≫ (eL ≫ L)) ≫ (p' ≫ (a ≫ (w' ≫ (dU ≫ (xM ≫ p))))) ◁ W) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU ≫ xM) ◁ ((τbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL ≫ p' ≫ a ≫ w' ≫ dU) ◁ ((τMbE.hom ▷ L) ▷ P) ⊗≫
          (Li ≫ sL) ◁ (Θ.inv ▷ ((nL ≫ L) ≫ P)) ⊗≫ zS.inv ▷ (ai ≫ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ H ▷ (a ≫ (eR ≫ R)) ⊗≫ (Li ≫ sL ≫ mX ≫ p' ≫ xP ≫ a) ◁ zE.inv ⊗≫
          (Li ≫ sL ≫ mX ≫ p') ◁ (zP.hom ▷ (dd ≫ (eL ≫ L))) ⊗≫
          (Li ≫ sL ≫ mX ≫ p' ≫ a) ◁ (kP.hom ▷ (eL ≫ L)) ⊗≫
          (Li ≫ sL) ◁ (N₂ ▷ (pP ≫ (eL ≫ L))) ⊗≫
          ((Li ≫ (sL ≫ (p' ≫ (a ≫ (w' ≫ dU))))) ◁ Cl ≫ Z ▷ ((nL ≫ L) ≫ P)) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [hCl, hZ]
        bicategory
    _ = 𝟙 _ ⊗≫ H ▷ (a ≫ (eR ≫ R)) ⊗≫ (Li ≫ sL ≫ mX ≫ p' ≫ xP ≫ a) ◁ zE.inv ⊗≫
          (Li ≫ sL ≫ mX ≫ p') ◁ (zP.hom ▷ (dd ≫ (eL ≫ L))) ⊗≫
          (Li ≫ sL ≫ mX ≫ p' ≫ a) ◁ (kP.hom ▷ (eL ≫ L)) ⊗≫
          (Li ≫ sL) ◁ (N₂ ▷ (pP ≫ (eL ≫ L))) ⊗≫
          (Z ▷ ((xM ≫ (p ≫ pP)) ≫ (eL ≫ L)) ≫ (Ri ≫ (sR ≫ ai)) ◁ Cl) ⊗≫
          𝟙 ((Ri ≫ sR) ≫ ((ai ≫ (nL ≫ L)) ≫ P)) := by
        rw [whisker_exchange]
    _ = _ := by
        rw [hH', hN₂, hN, hZ, hCl, hW]
        bicategory

/-- **(HUB-L), in any bicategory, with every defined cell a letter.** `hubl_main` with one letter for each defined cell of the
instance (`bt` = `sxBoxTail`, `hq` = `bigSqZigHeadQ`, `lms` = `zbLoMapSrcIso`, `plt` = `passLoTail`, `pls` = `passLoSrc`, `plh` =
`passLoHead`, `plk` = `passLoSnk`, `lmk` = `zbLoMapSnkIso`, `zm` = `zbMid`, `zz` = `zigzagBraided`, `qt` = `bigSqQStarTail`, `op` =
`sxOpenSrc`, `ψ` = `sxPsiL`, `srcE` = `sxSrcE`, `cl` = `sxCloseSnk`) and one hypothesis for its text (at the instance: `rfl`, one
definition unfolded each), so that the instance is checked definition by definition. -/
theorem hubl_main' {oA oI oR oV oW oX oU : C}
    {M P : oA ⟶ oA} {Li : oA ⟶ oI} {L : oI ⟶ oA} {Ri : oA ⟶ oR} {R : oR ⟶ oA}
    {a : oV ⟶ oW} {ai : oW ⟶ oV} {eR eME eBN : oW ⟶ oR} {eL : oX ⟶ oI} {sR : oR ⟶ oW} {sL : oI ⟶ oX}
    {gS gS' c1 : oI ⟶ oV} {kV p' : oX ⟶ oV} {xP xM mV : oV ⟶ oV} {pW mW : oW ⟶ oW} {PR : oR ⟶ oR}
    {pP mX : oX ⟶ oX} {PI MI : oI ⟶ oI} {mU : oU ⟶ oU} {p : oV ⟶ oX} {w' : oW ⟶ oU} {w : oU ⟶ oW}
    {dd : oW ⟶ oX} {bb : oX ⟶ oW} {dU : oU ⟶ oV} {nR bER : oU ⟶ oR} {nL bEL : oV ⟶ oI}
    (φS : gS ≅ gS') (τ1 : c1 ≫ xP ≅ gS') (τ2 : sL ≫ p' ≅ c1) (τ4 : sL ≫ kV ≅ gS) (τ5 : p' ≫ xP ≅ kV)
    (rP : PR ≫ R ≅ R ≫ P) (iP : eR ≫ PR ≅ pW ≫ eR) (zP : xP ≫ a ≅ a ≫ pW)
    (lM : M ≫ Li ≅ Li ≫ MI) (iM1 : MI ≫ c1 ≅ c1 ≫ mV) (iM2 : MI ≫ sL ≅ sL ≫ mX) (iM3 : mX ≫ p' ≅ p' ≫ mV)
    (zM : mV ≫ a ≅ a ≫ mW) (τME : mW ≫ eR ≅ eME) (σ : eME ≅ eBN) (τ3 : w' ≫ nR ≅ eBN)
    (zS : Ri ≫ sR ≅ Li ≫ (sL ≫ bb)) (Θ : bb ≫ ai ≅ p' ≫ a ≫ w' ≫ dU)
    (zN : dU ≫ (nL ≫ L) ≅ nR ≫ R) (zB : dU ≫ (bEL ≫ L) ≅ bER ≫ R) (zE : dd ≫ (eL ≫ L) ≅ eR ≫ R)
    (kP : pW ≫ dd ≅ dd ≫ pP) (νL : w' ≫ w ≅ 𝟙 oW) (nM : mW ≫ w' ≅ w' ≫ mU) (nb : w ≫ dd ≅ dU ≫ p)
    (nXM : mU ≫ dU ≅ dU ≫ xM) (i₂ : pP ≫ eL ≅ eL ≫ PI) (lN : PI ≫ L ≅ L ≫ P)
    (τbE : p ≫ eL ≅ bEL) (τMbE : xM ≫ bEL ≅ nL) (τLMbE : mU ≫ bER ≅ nR) (τLbE : w ≫ eR ≅ bER)
    (bt : (eR ≫ R) ≫ P ≅ pW ≫ (eR ≫ R))
    (hq : (Li ≫ (gS ≫ a)) ≫ (eR ≫ R) ≅ Li ≫ gS ≫ a ≫ eR ≫ R)
    (lms : Li ≫ gS ≫ a ≫ eR ≫ R ≅ Li ≫ gS' ≫ a ≫ eR ≫ R)
    (plt : (a ≫ eR ≫ R) ≫ P ≅ xP ≫ (a ≫ eR ≫ R))
    (pls : (Li ≫ c1 ≫ a ≫ eR ≫ R) ≫ P ≅ Li ≫ gS' ≫ a ≫ eR ≫ R)
    (plh : M ≫ (Li ≫ c1 ≫ a) ≅ (Li ≫ c1 ≫ a) ≫ mW)
    (plk : M ≫ (Li ≫ c1 ≫ a ≫ eR ≫ R) ≅ Li ≫ c1 ≫ a ≫ eME ≫ R)
    (lmk : Li ≫ c1 ≫ a ≫ eME ≫ R ≅ Li ≫ c1 ≫ a ≫ eBN ≫ R)
    (zm : bb ≫ (ai ≫ nL ≫ L) ≅ p' ≫ (a ≫ eBN ≫ R))
    (zz : Ri ≫ sR ≫ ai ≫ nL ≫ L ≅ Li ≫ c1 ≫ a ≫ eBN ≫ R)
    (qt : (Ri ≫ sR) ≫ (ai ≫ (nL ≫ L)) ≅ Ri ≫ sR ≫ ai ≫ nL ≫ L)
    (op : M ≫ (Li ≫ (gS ≫ a)) ≅ (Li ≫ sL) ≫ (mX ≫ (p' ≫ (xP ≫ a))))
    (ψ : (mX ≫ (p' ≫ (xP ≫ a))) ≫ dd ≅ bb ≫ (ai ≫ (xM ≫ (p ≫ pP))))
    (srcE : Ri ≫ sR ≅ (Li ≫ sL) ≫ bb)
    (cl : (ai ≫ (xM ≫ (p ≫ pP))) ≫ (eL ≫ L) ≅ (ai ≫ (nL ≫ L)) ≫ P)
    (h_bt : bt = Iso.refl ((eR ≫ R) ≫ P) ≪⊗≫ whiskerLeftIso eR rP.symm ≪⊗≫ whiskerRightIso iP R ≪⊗≫
      Iso.refl (pW ≫ (eR ≫ R)))
    (h_hq : hq = α_ Li (gS ≫ a) (eR ≫ R) ≪≫ whiskerLeftIso Li (α_ gS a (eR ≫ R)))
    (h_lms : lms = whiskerLeftIso Li (whiskerRightIso φS (a ≫ eR ≫ R)))
    (h_plt : plt = Iso.refl ((a ≫ eR ≫ R) ≫ P) ≪⊗≫ whiskerLeftIso (a ≫ eR) rP.symm ≪⊗≫
      whiskerLeftIso a (whiskerRightIso iP R) ≪⊗≫ whiskerRightIso zP.symm (eR ≫ R) ≪⊗≫
      Iso.refl (xP ≫ (a ≫ eR ≫ R)))
    (h_pls : pls = Iso.refl ((Li ≫ c1 ≫ a ≫ eR ≫ R) ≫ P) ≪⊗≫ whiskerLeftIso (Li ≫ c1) plt ≪⊗≫
      whiskerLeftIso Li (whiskerRightIso τ1 (a ≫ eR ≫ R)) ≪⊗≫ Iso.refl (Li ≫ gS' ≫ a ≫ eR ≫ R))
    (h_plh : plh = Iso.refl (M ≫ (Li ≫ c1 ≫ a)) ≪⊗≫ whiskerRightIso lM (c1 ≫ a) ≪⊗≫
      whiskerLeftIso Li (whiskerRightIso iM1 a) ≪⊗≫ whiskerLeftIso (Li ≫ c1) zM ≪⊗≫
      Iso.refl ((Li ≫ c1 ≫ a) ≫ mW))
    (h_plk : plk = Iso.refl (M ≫ (Li ≫ c1 ≫ a ≫ eR ≫ R)) ≪⊗≫ whiskerRightIso plh (eR ≫ R) ≪⊗≫
      whiskerLeftIso (Li ≫ c1 ≫ a) (whiskerRightIso τME R) ≪⊗≫ Iso.refl (Li ≫ c1 ≫ a ≫ eME ≫ R))
    (h_lmk : lmk = whiskerLeftIso Li (whiskerLeftIso c1 (whiskerLeftIso a (whiskerRightIso σ R))))
    (h_zm : zm = Iso.refl (bb ≫ (ai ≫ nL ≫ L)) ≪⊗≫ whiskerRightIso Θ (nL ≫ L) ≪⊗≫
      whiskerLeftIso (p' ≫ a ≫ w') zN ≪⊗≫ whiskerLeftIso (p' ≫ a) (whiskerRightIso τ3 R) ≪⊗≫
      Iso.refl (p' ≫ (a ≫ eBN ≫ R)))
    (h_zz : zz = Iso.refl (Ri ≫ sR ≫ ai ≫ nL ≫ L) ≪⊗≫ whiskerRightIso zS (ai ≫ nL ≫ L) ≪⊗≫
      whiskerLeftIso (Li ≫ sL) zm ≪⊗≫ whiskerLeftIso Li (whiskerRightIso τ2 (a ≫ eBN ≫ R)) ≪⊗≫
      Iso.refl (Li ≫ c1 ≫ a ≫ eBN ≫ R))
    (h_qt : qt = α_ Ri sR (ai ≫ (nL ≫ L)))
    (h_op : op = Iso.refl (M ≫ (Li ≫ (gS ≫ a))) ≪⊗≫ whiskerLeftIso (M ≫ Li) (whiskerRightIso τ4.symm a) ≪⊗≫
      whiskerLeftIso (M ≫ Li ≫ sL) (whiskerRightIso τ5.symm a) ≪⊗≫ whiskerRightIso lM (sL ≫ p' ≫ xP ≫ a) ≪⊗≫
      whiskerLeftIso Li (whiskerRightIso iM2 (p' ≫ xP ≫ a)) ≪⊗≫ Iso.refl ((Li ≫ sL) ≫ (mX ≫ (p' ≫ (xP ≫ a)))))
    (h_ψ : ψ = Iso.refl ((mX ≫ (p' ≫ (xP ≫ a))) ≫ dd) ≪⊗≫ whiskerLeftIso (mX ≫ p') (whiskerRightIso zP dd) ≪⊗≫
      whiskerLeftIso (mX ≫ p' ≫ a) kP ≪⊗≫ whiskerRightIso iM3 (a ≫ dd ≫ pP) ≪⊗≫
      whiskerLeftIso p' (whiskerRightIso zM (dd ≫ pP)) ≪⊗≫
      whiskerLeftIso (p' ≫ a ≫ mW) (whiskerRightIso νL.symm (dd ≫ pP)) ≪⊗≫
      whiskerLeftIso (p' ≫ a) (whiskerRightIso nM (w ≫ dd ≫ pP)) ≪⊗≫
      whiskerLeftIso (p' ≫ a ≫ w' ≫ mU) (whiskerRightIso nb pP) ≪⊗≫
      whiskerLeftIso (p' ≫ a ≫ w') (whiskerRightIso nXM (p ≫ pP)) ≪⊗≫
      whiskerRightIso Θ.symm (xM ≫ p ≫ pP) ≪⊗≫ Iso.refl (bb ≫ (ai ≫ (xM ≫ (p ≫ pP)))))
    (h_srcE : srcE = zS ≪≫ (α_ Li sL bb).symm)
    (h_cl : cl = Iso.refl ((ai ≫ (xM ≫ (p ≫ pP))) ≫ (eL ≫ L)) ≪⊗≫
      whiskerLeftIso (ai ≫ xM ≫ p) (whiskerRightIso i₂ L) ≪⊗≫ whiskerLeftIso (ai ≫ xM ≫ p ≫ eL) lN ≪⊗≫
      whiskerLeftIso (ai ≫ xM) (whiskerRightIso τbE (L ≫ P)) ≪⊗≫ whiskerLeftIso ai (whiskerRightIso τMbE (L ≫ P)) ≪⊗≫
      Iso.refl ((ai ≫ (nL ≫ L)) ≫ P))
    (hA : τ1.hom ≫ φS.inv = τ2.inv ▷ xP ≫ (α_ sL p' xP).hom ≫ sL ◁ τ5.hom ≫ τ4.hom)
    (hI : iM1.hom = MI ◁ τ2.inv ≫ (α_ MI sL p').inv ≫ iM2.hom ▷ p' ≫ (α_ sL mX p').hom ≫ sL ◁ iM3.hom ≫
      (α_ sL p' mV).inv ≫ τ2.hom ▷ mV)
    (hP : whiskerRightIso zE P ≪≫ bt =
      Iso.refl ((dd ≫ (eL ≫ L)) ≫ P) ≪⊗≫ whiskerLeftIso (dd ≫ eL) lN.symm ≪⊗≫
        whiskerLeftIso dd (whiskerRightIso i₂.symm L) ≪⊗≫ whiskerRightIso kP.symm (eL ≫ L) ≪⊗≫
        whiskerLeftIso pW zE ≪⊗≫ Iso.refl (pW ≫ (eR ≫ R)))
    (hZ1 : zN.inv = 𝟙 _ ⊗≫ τLMbE.inv ▷ R ⊗≫ mU ◁ zB.inv ⊗≫ nXM.hom ▷ (bEL ≫ L) ⊗≫ dU ◁ (τMbE.hom ▷ L) ⊗≫ 𝟙 _)
    (hZ2 : zB.inv = 𝟙 _ ⊗≫ τLbE.inv ▷ R ⊗≫ w ◁ zE.inv ⊗≫ nb.hom ▷ (eL ≫ L) ⊗≫ dU ◁ (τbE.hom ▷ L) ⊗≫ 𝟙 _)
    (hTL : τME.hom ≫ σ.hom ≫ τ3.inv ≫ w' ◁ τLMbE.inv ≫ w' ◁ (mU ◁ τLbE.inv) =
      mW ◁ ((λ_ eR).inv ≫ νL.inv ▷ eR ≫ (α_ w' w eR).hom) ≫ (α_ mW w' (w ≫ eR)).inv ≫ nM.hom ▷ (w ≫ eR) ≫
        (α_ w' mU (w ≫ eR)).hom) :
    ((whiskerLeftIso M hq.symm ≪≫ (α_ M (Li ≫ (gS ≫ a)) (eR ≫ R)).symm).symm ≪≫
        ((whiskerLeftIso M (lms ≪≫ pls.symm) ≪≫ (α_ M (Li ≫ c1 ≫ a ≫ eR ≫ R) P).symm ≪≫
            whiskerRightIso (plk ≪≫ lmk) P) ≪≫
          whiskerRightIso zz.symm P) ≪≫
        (whiskerRightIso qt.symm P ≪≫ α_ (Ri ≫ sR) (ai ≫ (nL ≫ L)) P)).hom =
      op.hom ▷ (eR ≫ R) ≫ ((Li ≫ sL) ≫ (mX ≫ (p' ≫ (xP ≫ a)))) ◁ zE.inv ≫
        (α_ (Li ≫ sL) (mX ≫ (p' ≫ (xP ≫ a))) (dd ≫ (eL ≫ L))).hom ≫
        (Li ≫ sL) ◁ (α_ (mX ≫ (p' ≫ (xP ≫ a))) dd (eL ≫ L)).inv ≫
        (Li ≫ sL) ◁ (ψ.hom ▷ (eL ≫ L)) ≫
        (Li ≫ sL) ◁ (α_ bb (ai ≫ (xM ≫ (p ≫ pP))) (eL ≫ L)).hom ≫
        (α_ (Li ≫ sL) bb ((ai ≫ (xM ≫ (p ≫ pP))) ≫ (eL ≫ L))).inv ≫
        srcE.inv ▷ ((ai ≫ (xM ≫ (p ≫ pP))) ≫ (eL ≫ L)) ≫
        (Ri ≫ sR) ◁ cl.hom := by
  subst h_bt h_hq h_lms h_pls h_plt h_plk h_plh h_lmk h_zz h_zm h_qt h_op h_ψ h_srcE h_cl
  exact hubl_main φS τ1 τ2 τ4 τ5 rP iP zP lM iM1 iM2 iM3 zM τME σ τ3 zS Θ zN zB zE kP νL nM nb nXM i₂ lN τbE τMbE
    τLMbE τLbE hA hI hP hZ1 hZ2 hTL

end Cattrace.SXHubAbstract
