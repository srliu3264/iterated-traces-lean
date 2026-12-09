import Cattrace.Bicategory.StrongTransWhisker
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The hub form (CURL-HUB) of the corner (CURL) of the saddle exchange, abstractly

Five theorems, proved, no `sorry` (proved by SHEAF G4 hand SXD, successor of hand SXB, 2026-12-02): two about a pseudofunctor between
ARBITRARY bicategories and three over an arbitrary bicategory; Mathlib and the landed `Cattrace.Bicategory.StrongTransWhisker` only, no
monoidal structure. (CURL-HUB) is the proposition `SXCurlHub d P M` of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub`: the cell `sxCurlFr d P M` (the corner cell `curl` between the
half-frame forms) is `t` behind `𝖯`, then `Ω` between `ev₂` and `tl₂`, then `t′⁻¹` before `𝖯*`, with the associators written out. Its
proof is cut here into lemmas on letters; the application is `sxCurlHub`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHubProof`), which passes the cells and discharges the hypotheses.
The declarations stand in the namespace `Cattrace.SXHubAbstract`.

## The two lemmas on a pseudofunctor `F`

* `pseudo_src_nu`: for 1-cells `c`, `x_m`, `b`, `b′` and a 2-cell `νi : 𝟙 ⟹ b ⊙ b′`, the pasting "insert `b ⊙ b′` behind `x_m` by `νi`,
  re-bracket" — a 2-cell `c ⊙ x_m ⟹ (c ⊙ (x_m ⊙ b)) ⊙ b′` — is carried by `F`, between its composition constraints, to the same pasting
  of the carried cell (the unit constraint of `F` inverted, `F νi`, the composition constraint at `(b, b′)`), followed by two
  composition constraints inverted. By the functoriality of `F` on 2-cells, `F` on a left whiskering (Mathlib) and the landed
  `Cattrace.Pseudofunctor.map₂_associator_inv`, `Cattrace.Pseudofunctor.map₂_right_unitor_inv`
  (`Cattrace.Bicategory.StrongTransWhisker`: a pseudofunctor on the inverse associator and on the inverse right unitor).
* `pseudo_snk_pass`: for a square `n : p₀ ⊙ b′ ≅ b′ ⊙ x_p` and a 1-cell `c`, the pasting "re-bracket, `n⁻¹` before `c`, re-bracket" — a
  2-cell `b′ ⊙ (x_p ⊙ c) ⟹ p₀ ⊙ (b′ ⊙ c)` — carried by `F` and followed by composition constraints and the carried square before `F c`,
  is `F` of the first re-bracketing and composition constraints alone. By the functoriality of `F`, `F` on a right whiskering and on
  the associator (Mathlib), `Cattrace.Pseudofunctor.map₂_associator_inv`, and the cancellation of `F n⁻¹` against `F n`.

In the application `F` is `− ⊗ U_A` for the first and `U_A ⊗ −` for the second (`sxSrcNu_tensorRight`, `sxSinkPass_tensorLeft` of the
proof module).

## The three lemmas on letters

One letter for every 1-cell and for every defined cell of the two sides of (CURL-HUB).

* `curlhub_sink` — the sink side: one 2-cell with two readings, as the cells of the left side (the box `M` through the lower tail
  at the composite sink, between tensorators) and as the cells of the right side (`M` through the tail at the sink `F_P`, the sink
  split, a tensorator inverted, `P` back through `U_A ⊗ b′` and across `M ⊗ U_X`). Hypotheses: the interchange cell is natural in the
  sink (`hNat`), its composition law in the second argument (`hComp`), and `hS1` (the conclusion of `pseudo_snk_pass` at the
  letters). Two interchanges.
* `curlhub_src` — the source side: one 2-cell with two readings, as the cells of the right side (`P` across `K′ ⊗ U_A` and `b_{X,A}`,
  the tensorator at `(C, K′)`, the source pass at `G_M` inverted, `P` out through the upper head) and as the cells of the left side
  (`P` across `C ⊗ U_A` and `L•` first, then that tensorator and the source pass inverted). Hypotheses: (PASS-src) at the box `P` and
  the source `G_M` (`hPS`), and the composition law of the interchange cell in its first argument at `C ⊙ K′` (`hIc`). Two
  interchanges.
* `curlhub_main` — (CURL-HUB) in letters: the conclusion is the text of `SXCurlHub`. The text of each defined cell is a hypothesis
  (fourteen: `h_zs`, `h_lmk`, `h_plh`, `h_plk`, `h_plt`, `h_pls`, `h_lms`, `h_zm`, `h_zz`, `h_zu`, `h_btM`, `h_t`, `h_Om`, `h_t'`; in the
  application each holds by `rfl`), beside the six facts `hNat`, `hComp`, `hS1`, `hS2a` (the conclusion of `pseudo_src_nu` at the
  letters), `hPS`, `hIc`. From `curlhub_sink`, `curlhub_src` and `hS2a`; five interchanges, and cancellations of a cell against its
  inverse.

**The class.** `pseudo_src_nu`, `pseudo_snk_pass` bind two bicategories and a pseudofunctor between them; the other three bind a
bicategory, nothing else.

**Source.** No document states them; they are the bookkeeping of the proof of (CURL-HUB), a proposition of the proof of the saddle
exchange (SX) — the proposition `SaddleExchange d M P` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`) —, separated from the monoidal bicategory so that each step elaborates on
letters.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory

namespace Cattrace.SXHubAbstract

/-! ### A pseudofunctor on two pastings -/

/-- **A pseudofunctor on the pasting "`ν⁻¹` behind `x_m`".** For `νi : 1 ⟹ b ⊙ b′`, the 2-cell `c ⊙ x_m ⟹ (c ⊙ (x_m ⊙ b)) ⊙ b′` is
carried by `F`, between the composition constraints, to the same pasting of the carried cell `F_ι⁻¹ ; F νi ; F_{b,b′}`. -/
theorem pseudo_src_nu {C : Type u} [Bicategory.{w, v} C] {D : Type u'} [Bicategory.{w', v'} D] (F : Pseudofunctor C D)
    {x y z : C} {c : z ⟶ x} {xm : x ⟶ x} {b : x ⟶ y} {b' : y ⟶ x} (νi : 𝟙 x ⟶ b ≫ b') :
    (F.mapComp c xm).inv ≫
        F.map₂ (c ◁ ((ρ_ xm).inv ≫ xm ◁ νi ≫ (α_ xm b b').inv) ≫ (α_ c (xm ≫ b) b').inv) ≫
        (F.mapComp (c ≫ (xm ≫ b)) b').hom =
      F.map c ◁ ((ρ_ (F.map xm)).inv ≫ F.map xm ◁ ((F.mapId x).inv ≫ F.map₂ νi ≫ (F.mapComp b b').hom) ≫
          (α_ (F.map xm) (F.map b) (F.map b')).inv ≫ (F.mapComp xm b).inv ▷ F.map b') ≫
        (α_ (F.map c) (F.map (xm ≫ b)) (F.map b')).inv ≫ (F.mapComp c (xm ≫ b)).inv ▷ F.map b' := by
  simp only [PrelaxFunctor.map₂_comp, CategoryTheory.Pseudofunctor.map₂_whisker_left,
    Cattrace.Pseudofunctor.map₂_associator_inv, Cattrace.Pseudofunctor.map₂_right_unitor_inv, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_comp, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **A pseudofunctor on the pasting "`x_p` back through `b′`".** For a square `n : p₀ ⊙ b′ ≅ b′ ⊙ x_p`, the 2-cell
`b′ ⊙ (x_p ⊙ c) ⟹ p₀ ⊙ (b′ ⊙ c)` (re-bracket, `n⁻¹`, re-bracket) carried by `F` and followed by the carried square is the
re-bracketing and the composition constraint alone. -/
theorem pseudo_snk_pass {C : Type u} [Bicategory.{w, v} C] {D : Type u'} [Bicategory.{w', v'} D] (F : Pseudofunctor C D)
    {x y z : C} {b' : x ⟶ y} {xp : y ⟶ y} {c : y ⟶ z} {pI₀ : x ⟶ x} (n : pI₀ ≫ b' ≅ b' ≫ xp) :
    F.map₂ ((α_ b' xp c).inv ≫ n.inv ▷ c ≫ (α_ pI₀ b' c).hom) ≫ (F.mapComp pI₀ (b' ≫ c)).hom ≫
        F.map pI₀ ◁ (F.mapComp b' c).hom ≫ (α_ (F.map pI₀) (F.map b') (F.map c)).inv ≫
        ((F.mapComp pI₀ b').inv ≫ F.map₂ n.hom ≫ (F.mapComp b' xp).hom) ▷ F.map c =
      (F.map₂ (α_ b' xp c).inv ≫ (F.mapComp (b' ≫ xp) c).hom) ≫ (F.mapComp b' xp).hom ▷ F.map c := by
  have key : ∀ {Z : F.obj x ⟶ F.obj z} (h : F.map (b' ≫ xp) ≫ F.map c ⟶ Z),
      F.map₂ n.inv ▷ F.map c ≫ F.map₂ n.hom ▷ F.map c ≫ h = h := by
    intro Z h
    rw [← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id,
      id_whiskerRight, Category.id_comp]
  simp only [PrelaxFunctor.map₂_comp, CategoryTheory.Pseudofunctor.map₂_whisker_right,
    CategoryTheory.Pseudofunctor.map₂_associator, Cattrace.Pseudofunctor.map₂_associator_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, comp_whiskerRight,
    whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id, Category.comp_id, key]

variable {C : Type u} [Bicategory.{w, v} C]

/-! ### The sink side and the source side of (CURL-HUB) -/

/-- **The sink side of (CURL-HUB).** `Σ : (U ⊗ F_P) ⊙ (R ⊙ M) ⟹ (U ⊗ (U ⊗ P)) ⊙ (M ⊗ U_X) ⊙ (U ⊗ b′) ⊙ (U ⊗ C*) ⊙ R`, read as in the
cell `curl` (`σ_P`, `τ_{LPe}⁻¹`, `R` at `M`, `M` past `U ⊗ (b′ C*)`, `τ_{LbC}⁻¹`) and as in the cells `t`, `Ω` (`R` at `M`, `M` past
`U ⊗ F_P`, the sink split, `τ_{LbP}⁻¹`, `n_P⁻¹`, `i_{MP}⁻¹`). -/
theorem curlhub_sink {oA oR oW oU : C} {M : oA ⟶ oA} {R : oR ⟶ oA} {MR : oR ⟶ oR} {fR fR2 bcR : oW ⟶ oR}
    {pI mA : oW ⟶ oW} {kR w' : oW ⟶ oU} {cR : oU ⟶ oR} {xPR : oU ⟶ oU}
    (σP : fR ≅ fR2) (τLPe : pI ≫ bcR ≅ fR2) (τLbC : w' ≫ cR ≅ bcR) (rM : MR ≫ R ≅ R ≫ M)
    (iMF : fR ≫ MR ≅ mA ≫ fR) (iMg : fR2 ≫ MR ≅ mA ≫ fR2) (iMe : bcR ≫ MR ≅ mA ≫ bcR) (iMP : pI ≫ mA ≅ mA ≫ pI)
    (sS : fR ≅ kR ≫ cR) (τLbP : w' ≫ xPR ≅ kR) (nP : pI ≫ w' ≅ w' ≫ xPR)
    (hNat : σP.hom ▷ MR ≫ iMg.hom = iMF.hom ≫ mA ◁ σP.hom)
    (hComp : iMg.hom = τLPe.inv ▷ MR ≫ (α_ pI bcR MR).hom ≫ pI ◁ iMe.hom ≫ (α_ pI mA bcR).inv ≫ iMP.hom ▷ bcR ≫
      (α_ mA pI bcR).hom ≫ mA ◁ τLPe.hom)
    (hS1 : σP.hom ≫ τLPe.inv ≫ pI ◁ τLbC.inv ≫ (α_ pI w' cR).inv ≫ nP.hom ▷ cR = sS.hom ≫ τLbP.inv ▷ cR) :
    ∃ Sg : fR ≫ (R ≫ M) ⟶ pI ≫ (mA ≫ (w' ≫ (cR ≫ R))),
      Sg = 𝟙 _ ⊗≫ σP.hom ▷ (R ≫ M) ⊗≫ τLPe.inv ▷ (R ≫ M) ⊗≫ (pI ≫ bcR) ◁ rM.inv ⊗≫ pI ◁ (iMe.hom ▷ R) ⊗≫
          (pI ≫ mA) ◁ (τLbC.inv ▷ R) ⊗≫ 𝟙 _ ∧
      Sg = 𝟙 _ ⊗≫ fR ◁ rM.inv ⊗≫ iMF.hom ▷ R ⊗≫ mA ◁ (sS.hom ▷ R) ⊗≫ mA ◁ ((τLbP.inv ▷ cR) ▷ R) ⊗≫
          mA ◁ ((nP.inv ▷ cR) ▷ R) ⊗≫ iMP.inv ▷ (w' ≫ (cR ≫ R)) ⊗≫ 𝟙 _ := by
  have hS1a : σP.hom ≫ τLPe.inv ≫ pI ◁ τLbC.inv = sS.hom ≫ τLbP.inv ▷ cR ≫ nP.inv ▷ cR ≫ (α_ pI w' cR).hom := by
    calc σP.hom ≫ τLPe.inv ≫ pI ◁ τLbC.inv
        = (σP.hom ≫ τLPe.inv ≫ pI ◁ τLbC.inv ≫ (α_ pI w' cR).inv ≫ nP.hom ▷ cR) ≫ nP.inv ▷ cR ≫
            (α_ pI w' cR).hom := by
          simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by
          rw [hS1, Category.assoc]
  have hComp' : τLPe.inv ▷ MR ≫ (α_ pI bcR MR).hom ≫ pI ◁ iMe.hom =
      iMg.hom ≫ mA ◁ τLPe.inv ≫ (α_ mA pI bcR).inv ≫ iMP.inv ▷ bcR ≫ (α_ pI mA bcR).hom := by
    rw [hComp]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hK1 : σP.hom ▷ MR ≫ τLPe.inv ▷ MR ≫ (α_ pI bcR MR).hom ≫ pI ◁ iMe.hom =
      iMF.hom ≫ mA ◁ σP.hom ≫ mA ◁ τLPe.inv ≫ (α_ mA pI bcR).inv ≫ iMP.inv ▷ bcR ≫ (α_ pI mA bcR).hom := by
    calc σP.hom ▷ MR ≫ τLPe.inv ▷ MR ≫ (α_ pI bcR MR).hom ≫ pI ◁ iMe.hom
        = (σP.hom ▷ MR ≫ iMg.hom) ≫ mA ◁ τLPe.inv ≫ (α_ mA pI bcR).inv ≫ iMP.inv ▷ bcR ≫ (α_ pI mA bcR).hom := by
          rw [hComp', Category.assoc]
      _ = _ := by
          rw [hNat, Category.assoc]
  refine ⟨_, rfl, ?_⟩
  calc _ = 𝟙 _ ⊗≫ ((σP.hom ≫ τLPe.inv) ▷ (R ≫ M) ≫ (pI ≫ bcR) ◁ rM.inv) ⊗≫ pI ◁ (iMe.hom ▷ R) ⊗≫
          (pI ≫ mA) ◁ (τLbC.inv ▷ R) ⊗≫ 𝟙 (pI ≫ (mA ≫ (w' ≫ (cR ≫ R)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (fR ◁ rM.inv ≫ (σP.hom ≫ τLPe.inv) ▷ (MR ≫ R)) ⊗≫ pI ◁ (iMe.hom ▷ R) ⊗≫
          (pI ≫ mA) ◁ (τLbC.inv ▷ R) ⊗≫ 𝟙 (pI ≫ (mA ≫ (w' ≫ (cR ≫ R)))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ fR ◁ rM.inv ⊗≫ (σP.hom ▷ MR ≫ τLPe.inv ▷ MR ≫ (α_ pI bcR MR).hom ≫ pI ◁ iMe.hom) ▷ R ⊗≫
          (pI ≫ mA) ◁ (τLbC.inv ▷ R) ⊗≫ 𝟙 (pI ≫ (mA ≫ (w' ≫ (cR ≫ R)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ fR ◁ rM.inv ⊗≫
          (iMF.hom ≫ mA ◁ σP.hom ≫ mA ◁ τLPe.inv ≫ (α_ mA pI bcR).inv ≫ iMP.inv ▷ bcR ≫ (α_ pI mA bcR).hom) ▷ R ⊗≫
          (pI ≫ mA) ◁ (τLbC.inv ▷ R) ⊗≫ 𝟙 (pI ≫ (mA ≫ (w' ≫ (cR ≫ R)))) := by
        rw [hK1]
    _ = 𝟙 _ ⊗≫ fR ◁ rM.inv ⊗≫ iMF.hom ▷ R ⊗≫ mA ◁ ((σP.hom ≫ τLPe.inv) ▷ R) ⊗≫
          (iMP.inv ▷ (bcR ≫ R) ≫ (pI ≫ mA) ◁ (τLbC.inv ▷ R)) ⊗≫ 𝟙 (pI ≫ (mA ≫ (w' ≫ (cR ≫ R)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ fR ◁ rM.inv ⊗≫ iMF.hom ▷ R ⊗≫ mA ◁ ((σP.hom ≫ τLPe.inv) ▷ R) ⊗≫
          ((mA ≫ pI) ◁ (τLbC.inv ▷ R) ≫ iMP.inv ▷ ((w' ≫ cR) ≫ R)) ⊗≫ 𝟙 (pI ≫ (mA ≫ (w' ≫ (cR ≫ R)))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ fR ◁ rM.inv ⊗≫ iMF.hom ▷ R ⊗≫ mA ◁ ((σP.hom ≫ τLPe.inv ≫ pI ◁ τLbC.inv) ▷ R) ⊗≫
          iMP.inv ▷ (w' ≫ (cR ≫ R)) ⊗≫ 𝟙 (pI ≫ (mA ≫ (w' ≫ (cR ≫ R)))) := by
        bicategory
    _ = _ := by
        rw [hS1a]
        bicategory

/-- **The source side of (CURL-HUB).** `Π : L• ⊙ (C ⊗ U) ⊙ (U_{X′} ⊗ P) ⊙ (K′ ⊗ U) ⊙ b_{X,A} ⟹ P ⊙ (R• ⊙ (U ⊗ G_M))`, read as in the
cells `Ω`, `t′` (`P` past `K′ ⊗ U` and `b_{X,A}`, `τ_{RCK}`, the source pass at `G_M` inverted, `P` out through the upper head) and
as in the cell `curl` (`P` past `C ⊗ U` backwards and `L•`, `τ_{RCK}`, the source pass inverted). -/
theorem curlhub_src {oA oI oR oV oW oX : C} {P : oA ⟶ oA} {Li : oA ⟶ oI} {Ri : oA ⟶ oR} {PI : oI ⟶ oI}
    {cL : oI ⟶ oV} {gL : oI ⟶ oX} {gR : oR ⟶ oW} {pV : oV ⟶ oV} {kL' : oV ⟶ oX} {pP : oX ⟶ oX} {bb : oX ⟶ oW}
    {pX : oW ⟶ oW}
    (iKP : pV ≫ kL' ≅ kL' ≫ pP) (nPb : pP ≫ bb ≅ bb ≫ pX) (τRCK : cL ≫ kL' ≅ gL)
    (zGM : Ri ≫ gR ≅ Li ≫ (gL ≫ bb)) (bhP : P ≫ (Ri ≫ gR) ≅ (Ri ≫ gR) ≫ pX)
    (iCP : PI ≫ cL ≅ cL ≫ pV) (lP : P ≫ Li ≅ Li ≫ PI) (iGP : PI ≫ gL ≅ gL ≫ pP)
    (hPS : bhP ≪≫ whiskerRightIso zGM pX =
      whiskerLeftIso P zGM ≪⊗≫ whiskerRightIso lP (gL ≫ bb) ≪⊗≫ whiskerLeftIso Li (whiskerRightIso iGP bb) ≪⊗≫
        whiskerLeftIso (Li ≫ gL) nPb ≪⊗≫ Iso.refl ((Li ≫ (gL ≫ bb)) ≫ pX))
    (hIc : iGP.hom = PI ◁ τRCK.inv ≫ (α_ PI cL kL').inv ≫ iCP.hom ▷ kL' ≫ (α_ cL pV kL').hom ≫ cL ◁ iKP.hom ≫
      (α_ cL kL' pP).inv ≫ τRCK.hom ▷ pP) :
    ∃ Pi : Li ≫ (cL ≫ (pV ≫ (kL' ≫ bb))) ⟶ P ≫ (Ri ≫ gR),
      Pi = 𝟙 _ ⊗≫ (Li ≫ cL) ◁ (iKP.hom ▷ bb) ⊗≫ (Li ≫ cL ≫ kL') ◁ nPb.hom ⊗≫ Li ◁ (τRCK.hom ▷ (bb ≫ pX)) ⊗≫
          zGM.inv ▷ pX ⊗≫ bhP.inv ⊗≫ 𝟙 _ ∧
      Pi = 𝟙 _ ⊗≫ Li ◁ (iCP.inv ▷ (kL' ≫ bb)) ⊗≫ lP.inv ▷ (cL ≫ kL' ≫ bb) ⊗≫ (P ≫ Li) ◁ (τRCK.hom ▷ bb) ⊗≫
          P ◁ zGM.inv ⊗≫ 𝟙 _ := by
  have hPS'' : zGM.inv ▷ pX ≫ bhP.inv =
      𝟙 _ ⊗≫ (Li ≫ gL) ◁ nPb.inv ⊗≫ Li ◁ (iGP.inv ▷ bb) ⊗≫ lP.inv ▷ (gL ≫ bb) ⊗≫ P ◁ zGM.inv ⊗≫
        𝟙 (P ≫ (Ri ≫ gR)) := by
    have h := congrArg Iso.inv hPS
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      bicategoricalIsoComp, BicategoricalCoherence.iso] at h
    exact h.trans (by bicategory)
  have hIc' : (cL ◁ iKP.hom ≫ (α_ cL kL' pP).inv ≫ τRCK.hom ▷ pP) ≫ iGP.inv =
      (α_ cL pV kL').inv ≫ iCP.inv ▷ kL' ≫ (α_ PI cL kL').hom ≫ PI ◁ τRCK.hom := by
    rw [Iso.comp_inv_eq, hIc]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc]
  refine ⟨_, rfl, ?_⟩
  calc _ = 𝟙 _ ⊗≫ (Li ≫ cL) ◁ (iKP.hom ▷ bb) ⊗≫ Li ◁ ((cL ≫ kL') ◁ nPb.hom ≫ τRCK.hom ▷ (bb ≫ pX)) ⊗≫
          (zGM.inv ▷ pX ≫ bhP.inv) ⊗≫ 𝟙 (P ≫ (Ri ≫ gR)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ cL) ◁ (iKP.hom ▷ bb) ⊗≫ Li ◁ (τRCK.hom ▷ (pP ≫ bb) ≫ gL ◁ nPb.hom) ⊗≫
          (zGM.inv ▷ pX ≫ bhP.inv) ⊗≫ 𝟙 (P ≫ (Ri ≫ gR)) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Li ≫ cL) ◁ (iKP.hom ▷ bb) ⊗≫ Li ◁ (τRCK.hom ▷ (pP ≫ bb)) ⊗≫
          (Li ≫ gL) ◁ (nPb.hom ≫ nPb.inv) ⊗≫ Li ◁ (iGP.inv ▷ bb) ⊗≫ lP.inv ▷ (gL ≫ bb) ⊗≫ P ◁ zGM.inv ⊗≫
          𝟙 (P ≫ (Ri ≫ gR)) := by
        rw [hPS'']
        bicategory
    _ = 𝟙 _ ⊗≫ Li ◁ (((cL ◁ iKP.hom ≫ (α_ cL kL' pP).inv ≫ τRCK.hom ▷ pP) ≫ iGP.inv) ▷ bb) ⊗≫
          lP.inv ▷ (gL ≫ bb) ⊗≫ P ◁ zGM.inv ⊗≫ 𝟙 (P ≫ (Ri ≫ gR)) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ Li ◁ (((α_ cL pV kL').inv ≫ iCP.inv ▷ kL' ≫ (α_ PI cL kL').hom ≫ PI ◁ τRCK.hom) ▷ bb) ⊗≫
          lP.inv ▷ (gL ≫ bb) ⊗≫ P ◁ zGM.inv ⊗≫ 𝟙 (P ≫ (Ri ≫ gR)) := by
        rw [hIc']
    _ = 𝟙 _ ⊗≫ Li ◁ (iCP.inv ▷ (kL' ≫ bb)) ⊗≫ ((Li ≫ PI) ◁ (τRCK.hom ▷ bb) ≫ lP.inv ▷ (gL ≫ bb)) ⊗≫
          P ◁ zGM.inv ⊗≫ 𝟙 (P ≫ (Ri ≫ gR)) := by
        bicategory
    _ = 𝟙 _ ⊗≫ Li ◁ (iCP.inv ▷ (kL' ≫ bb)) ⊗≫ (lP.inv ▷ ((cL ≫ kL') ≫ bb) ≫ (P ≫ Li) ◁ (τRCK.hom ▷ bb)) ⊗≫
          P ◁ zGM.inv ⊗≫ 𝟙 (P ≫ (Ri ≫ gR)) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-! ### (CURL-HUB) -/

/-- **(CURL-HUB), in any bicategory.** The conclusion is the text of the proposition `SXCurlHub` with one letter for every defined cell:
on the left the cell `curl` between the half-frame forms (`sxCurlFr`: `zs` = `bigSqZigSplit`, `lmk` = `zbLoMapSnkIso`, `plk` =
`passLoSnk`, `plh` = `passLoHead`, `pls` = `passLoSrc`, `plt` = `passLoTail`, `lms` = `zbLoMapSrcIso`, `zz` = `zigzagBraided`, `zm` =
`zbMid`, `zu` = `bigSqZigUpSplit`), on the right `(𝖯 ◁ t) ; (ev₂ ◁ Ω ▷ tl₂) ; (t′⁻¹ ▷ 𝖯*)` with the associators written out (`t` =
`sxT`, `btM` = `sxBoxTail F_P M`, `Om` = `sxOmega`, `t'` = `sxT'`; `sS` = `sxSinkSplit` and `bhP` = `sxBoxHeadUp P G_M` enter only
through `hS1` and `hPS`). -/
theorem curlhub_main {oA oI oR oV oW oX oU : C}
    {M P : oA ⟶ oA} {Li : oA ⟶ oI} {L : oI ⟶ oA} {Ri : oA ⟶ oR} {R : oR ⟶ oA}
    {a : oV ⟶ oW} {ai : oW ⟶ oV} {cL cM cG : oI ⟶ oV} {tL : oV ⟶ oI} {fR fR2 bcR : oW ⟶ oR}
    {pI mA pX : oW ⟶ oW} {xM pV : oV ⟶ oV} {MR : oR ⟶ oR} {PI : oI ⟶ oI}
    {gR : oR ⟶ oW} {gL : oI ⟶ oX} {kR w' : oW ⟶ oU} {cR : oU ⟶ oR} {dU : oU ⟶ oV} {bb : oX ⟶ oW}
    {p' : oX ⟶ oV} {p kL' : oV ⟶ oX} {pP : oX ⟶ oX} {xPR : oU ⟶ oU}
    (σP : fR ≅ fR2) (τLPe : pI ≫ bcR ≅ fR2) (zPl : pV ≫ a ≅ a ≫ pI) (iCP : PI ≫ cL ≅ cL ≫ pV)
    (lP : P ≫ Li ≅ Li ≫ PI) (rM : MR ≫ R ≅ R ≫ M) (iMe : bcR ≫ MR ≅ mA ≫ bcR) (zMr : xM ≫ a ≅ a ≫ mA)
    (τRCM : cL ≫ xM ≅ cM) (σM : cM ≅ cG) (τRGb : gL ≫ p' ≅ cG) (τLbC : w' ≫ cR ≅ bcR)
    (zC : dU ≫ (tL ≫ L) ≅ cR ≫ R) (Θ : bb ≫ ai ≅ p' ≫ a ≫ w' ≫ dU) (zGM : Ri ≫ gR ≅ Li ≫ (gL ≫ bb))
    (iMF : fR ≫ MR ≅ mA ≫ fR) (iMg : fR2 ≫ MR ≅ mA ≫ fR2) (iMP : pI ≫ mA ≅ mA ≫ pI)
    (sS : fR ≅ kR ≫ cR) (τLbP : w' ≫ xPR ≅ kR) (nP : pI ≫ w' ≅ w' ≫ xPR)
    (ηa : 𝟙 oV ≅ a ≫ ai) (νR : p ≫ p' ≅ 𝟙 oV) (τRMb : xM ≫ p ≅ kL') (iKP : pV ≫ kL' ≅ kL' ≫ pP)
    (nPb : pP ≫ bb ≅ bb ≫ pX) (τRCK : cL ≫ kL' ≅ gL) (iGP : PI ≫ gL ≅ gL ≫ pP)
    (bhP : P ≫ (Ri ≫ gR) ≅ (Ri ≫ gR) ≫ pX)
    (zs : Li ≫ cL ≫ a ≫ fR ≫ R ≅ ((Li ≫ cL) ≫ a) ≫ (fR ≫ R))
    (lmk : Li ≫ cL ≫ a ≫ fR ≫ R ≅ Li ≫ cL ≫ a ≫ fR2 ≫ R)
    (plh : P ≫ (Li ≫ cL ≫ a) ≅ (Li ≫ cL ≫ a) ≫ pI)
    (plk : P ≫ (Li ≫ cL ≫ a ≫ bcR ≫ R) ≅ Li ≫ cL ≫ a ≫ fR2 ≫ R)
    (plt : (a ≫ bcR ≫ R) ≫ M ≅ xM ≫ (a ≫ bcR ≫ R))
    (pls : (Li ≫ cL ≫ a ≫ bcR ≫ R) ≫ M ≅ Li ≫ cM ≫ a ≫ bcR ≫ R)
    (lms : Li ≫ cM ≫ a ≫ bcR ≫ R ≅ Li ≫ cG ≫ a ≫ bcR ≫ R)
    (zm : bb ≫ (ai ≫ tL ≫ L) ≅ p' ≫ (a ≫ bcR ≫ R))
    (zz : Ri ≫ gR ≫ ai ≫ tL ≫ L ≅ Li ≫ cG ≫ a ≫ bcR ≫ R)
    (zu : Ri ≫ gR ≫ ai ≫ tL ≫ L ≅ (Ri ≫ gR) ≫ (ai ≫ (tL ≫ L)))
    (btM : (fR ≫ R) ≫ M ≅ mA ≫ (fR ≫ R))
    (t : (fR ≫ R) ≫ M ≅ (mA ≫ (kR ≫ (dU ≫ a))) ≫ (ai ≫ (tL ≫ L)))
    (Om : a ≫ ((mA ≫ (kR ≫ (dU ≫ a))) ≫ ai) ≅ a ≫ ((ai ≫ (kL' ≫ (bb ≫ pX))) ≫ ai))
    (t' : P ≫ (Ri ≫ gR) ≅ ((Li ≫ cL) ≫ a) ≫ (ai ≫ (kL' ≫ (bb ≫ pX))))
    (h_zs : zs = (α_ Li cL (a ≫ (fR ≫ R))).symm ≪≫ (α_ (Li ≫ cL) a (fR ≫ R)).symm)
    (h_lmk : lmk = whiskerLeftIso Li (whiskerLeftIso cL (whiskerLeftIso a (whiskerRightIso σP R))))
    (h_plh : plh = Iso.refl (P ≫ (Li ≫ cL ≫ a)) ≪⊗≫ whiskerRightIso lP (cL ≫ a) ≪⊗≫
      whiskerLeftIso Li (whiskerRightIso iCP a) ≪⊗≫ whiskerLeftIso (Li ≫ cL) zPl ≪⊗≫
      Iso.refl ((Li ≫ cL ≫ a) ≫ pI))
    (h_plk : plk = Iso.refl (P ≫ (Li ≫ cL ≫ a ≫ bcR ≫ R)) ≪⊗≫ whiskerRightIso plh (bcR ≫ R) ≪⊗≫
      whiskerLeftIso (Li ≫ cL ≫ a) (whiskerRightIso τLPe R) ≪⊗≫ Iso.refl (Li ≫ cL ≫ a ≫ fR2 ≫ R))
    (h_plt : plt = Iso.refl ((a ≫ bcR ≫ R) ≫ M) ≪⊗≫ whiskerLeftIso (a ≫ bcR) rM.symm ≪⊗≫
      whiskerLeftIso a (whiskerRightIso iMe R) ≪⊗≫ whiskerRightIso zMr.symm (bcR ≫ R) ≪⊗≫
      Iso.refl (xM ≫ (a ≫ bcR ≫ R)))
    (h_pls : pls = Iso.refl ((Li ≫ cL ≫ a ≫ bcR ≫ R) ≫ M) ≪⊗≫ whiskerLeftIso (Li ≫ cL) plt ≪⊗≫
      whiskerLeftIso Li (whiskerRightIso τRCM (a ≫ bcR ≫ R)) ≪⊗≫ Iso.refl (Li ≫ cM ≫ a ≫ bcR ≫ R))
    (h_lms : lms = whiskerLeftIso Li (whiskerRightIso σM (a ≫ bcR ≫ R)))
    (h_zm : zm = Iso.refl (bb ≫ (ai ≫ tL ≫ L)) ≪⊗≫ whiskerRightIso Θ (tL ≫ L) ≪⊗≫
      whiskerLeftIso (p' ≫ a ≫ w') zC ≪⊗≫ whiskerLeftIso (p' ≫ a) (whiskerRightIso τLbC R) ≪⊗≫
      Iso.refl (p' ≫ (a ≫ bcR ≫ R)))
    (h_zz : zz = Iso.refl (Ri ≫ gR ≫ ai ≫ tL ≫ L) ≪⊗≫ whiskerRightIso zGM (ai ≫ tL ≫ L) ≪⊗≫
      whiskerLeftIso (Li ≫ gL) zm ≪⊗≫ whiskerLeftIso Li (whiskerRightIso τRGb (a ≫ bcR ≫ R)) ≪⊗≫
      Iso.refl (Li ≫ cG ≫ a ≫ bcR ≫ R))
    (h_zu : zu = (α_ Ri gR (ai ≫ (tL ≫ L))).symm)
    (h_btM : btM = Iso.refl ((fR ≫ R) ≫ M) ≪⊗≫ whiskerLeftIso fR rM.symm ≪⊗≫ whiskerRightIso iMF R ≪⊗≫
      Iso.refl (mA ≫ (fR ≫ R)))
    (h_t : t = btM ≪⊗≫ whiskerLeftIso mA (whiskerRightIso sS R) ≪⊗≫ whiskerLeftIso (mA ≫ kR) zC.symm ≪⊗≫
      whiskerLeftIso (mA ≫ kR ≫ dU) (whiskerRightIso ηa (tL ≫ L)) ≪⊗≫
      Iso.refl ((mA ≫ (kR ≫ (dU ≫ a))) ≫ (ai ≫ (tL ≫ L))))
    (h_Om : Om = Iso.refl (a ≫ ((mA ≫ (kR ≫ (dU ≫ a))) ≫ ai)) ≪⊗≫
      whiskerLeftIso (a ≫ mA ≫ kR ≫ dU) ηa.symm ≪⊗≫
      whiskerLeftIso (a ≫ mA) (whiskerRightIso τLbP.symm dU) ≪⊗≫
      whiskerLeftIso (a ≫ mA) (whiskerRightIso nP.symm dU) ≪⊗≫
      whiskerLeftIso a (whiskerRightIso iMP.symm (w' ≫ dU)) ≪⊗≫
      whiskerRightIso zPl.symm (mA ≫ w' ≫ dU) ≪⊗≫
      whiskerLeftIso pV (whiskerRightIso zMr.symm (w' ≫ dU)) ≪⊗≫
      whiskerLeftIso (pV ≫ xM) (whiskerRightIso νR.symm (a ≫ w' ≫ dU)) ≪⊗≫
      whiskerLeftIso (pV ≫ xM ≫ p) Θ.symm ≪⊗≫
      whiskerLeftIso pV (whiskerRightIso τRMb (bb ≫ ai)) ≪⊗≫
      whiskerRightIso iKP (bb ≫ ai) ≪⊗≫
      whiskerLeftIso kL' (whiskerRightIso nPb ai) ≪⊗≫
      whiskerRightIso ηa (kL' ≫ bb ≫ pX ≫ ai) ≪⊗≫
      Iso.refl (a ≫ ((ai ≫ (kL' ≫ (bb ≫ pX))) ≫ ai)))
    (h_t' : t' = bhP ≪⊗≫ whiskerRightIso zGM pX ≪⊗≫ whiskerLeftIso Li (whiskerRightIso τRCK.symm (bb ≫ pX)) ≪⊗≫
      whiskerLeftIso (Li ≫ cL) (whiskerRightIso ηa (kL' ≫ (bb ≫ pX))) ≪⊗≫
      Iso.refl (((Li ≫ cL) ≫ a) ≫ (ai ≫ (kL' ≫ (bb ≫ pX)))))
    (hNat : σP.hom ▷ MR ≫ iMg.hom = iMF.hom ≫ mA ◁ σP.hom)
    (hComp : iMg.hom = τLPe.inv ▷ MR ≫ (α_ pI bcR MR).hom ≫ pI ◁ iMe.hom ≫ (α_ pI mA bcR).inv ≫ iMP.hom ▷ bcR ≫
      (α_ mA pI bcR).hom ≫ mA ◁ τLPe.hom)
    (hS1 : σP.hom ≫ τLPe.inv ≫ pI ◁ τLbC.inv ≫ (α_ pI w' cR).inv ≫ nP.hom ▷ cR = sS.hom ≫ τLbP.inv ▷ cR)
    (hS2a : τRCM.hom ≫ σM.hom ≫ τRGb.inv =
      cL ◁ ((ρ_ xM).inv ≫ xM ◁ νR.inv ≫ (α_ xM p p').inv ≫ τRMb.hom ▷ p') ≫ (α_ cL kL' p').inv ≫ τRCK.hom ▷ p')
    (hPS : bhP ≪≫ whiskerRightIso zGM pX =
      whiskerLeftIso P zGM ≪⊗≫ whiskerRightIso lP (gL ≫ bb) ≪⊗≫ whiskerLeftIso Li (whiskerRightIso iGP bb) ≪⊗≫
        whiskerLeftIso (Li ≫ gL) nPb ≪⊗≫ Iso.refl ((Li ≫ (gL ≫ bb)) ≫ pX))
    (hIc : iGP.hom = PI ◁ τRCK.inv ≫ (α_ PI cL kL').inv ≫ iCP.hom ▷ kL' ≫ (α_ cL pV kL').hom ≫ cL ◁ iKP.hom ≫
      (α_ cL kL' pP).inv ≫ τRCK.hom ▷ pP) :
    ((whiskerRightIso zs M ≪≫ α_ ((Li ≫ cL) ≫ a) (fR ≫ R) M).symm ≪≫
        (whiskerRightIso (lmk ≪≫ plk.symm) M ≪≫ α_ P (Li ≫ cL ≫ a ≫ bcR ≫ R) M ≪≫
          whiskerLeftIso P (pls ≪≫ lms ≪≫ zz.symm)) ≪≫
        (whiskerLeftIso P zu ≪≫ (α_ P (Ri ≫ gR) (ai ≫ (tL ≫ L))).symm)).hom =
      ((Li ≫ cL) ≫ a) ◁ t.hom ≫
        ((α_ (Li ≫ cL) a ((mA ≫ (kR ≫ (dU ≫ a))) ≫ (ai ≫ (tL ≫ L)))).hom ≫
          (Li ≫ cL) ◁ (a ◁ (α_ (mA ≫ (kR ≫ (dU ≫ a))) ai (tL ≫ L)).inv ≫
            (α_ a ((mA ≫ (kR ≫ (dU ≫ a))) ≫ ai) (tL ≫ L)).inv)) ≫
        (Li ≫ cL) ◁ (Om.hom ▷ (tL ≫ L)) ≫
        ((Li ≫ cL) ◁ ((α_ a ((ai ≫ (kL' ≫ (bb ≫ pX))) ≫ ai) (tL ≫ L)).hom ≫
            a ◁ (α_ (ai ≫ (kL' ≫ (bb ≫ pX))) ai (tL ≫ L)).hom) ≫
          (α_ (Li ≫ cL) a ((ai ≫ (kL' ≫ (bb ≫ pX))) ≫ (ai ≫ (tL ≫ L)))).inv ≫
          (α_ ((Li ≫ cL) ≫ a) (ai ≫ (kL' ≫ (bb ≫ pX))) (ai ≫ (tL ≫ L))).inv) ≫
        t'.inv ▷ (ai ≫ (tL ≫ L)) := by
  subst h_zs h_lmk h_plk h_plh h_pls h_plt h_lms h_zz h_zm h_zu h_t h_btM h_Om h_t'
  obtain ⟨Sg, hSg, hSg'⟩ := curlhub_sink (R := R) σP τLPe τLbC rM iMF iMg iMe iMP sS τLbP nP hNat hComp hS1
  obtain ⟨Pi, hPi, hPi'⟩ := curlhub_src iKP nPb τRCK zGM bhP iCP lP iGP hPS hIc
  obtain ⟨Xh', hXh'⟩ : ∃ Xh' : Li ≫ (cL ≫ pV) ⟶ P ≫ (Li ≫ cL), Xh' = 𝟙 _ ⊗≫ Li ◁ iCP.inv ⊗≫ lP.inv ▷ cL ⊗≫ 𝟙 _ :=
    ⟨_, rfl⟩
  obtain ⟨Xh, hXh⟩ : ∃ Xh : Li ≫ (cL ≫ (a ≫ pI)) ⟶ P ≫ (Li ≫ (cL ≫ a)),
      Xh = 𝟙 _ ⊗≫ (Li ≫ cL) ◁ zPl.inv ⊗≫ Xh' ▷ a ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Y2, hY2⟩ : ∃ Y2 : bcR ≫ (R ≫ M) ⟶ mA ≫ (bcR ≫ R), Y2 = 𝟙 _ ⊗≫ bcR ◁ rM.inv ⊗≫ iMe.hom ▷ R ⊗≫ 𝟙 _ :=
    ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2 : a ≫ mA ⟶ xM ≫ (p ≫ (p' ≫ a)), X2 = 𝟙 _ ⊗≫ zMr.inv ⊗≫ xM ◁ (νR.inv ▷ a) ⊗≫ 𝟙 _ :=
    ⟨_, rfl⟩
  obtain ⟨K6, hK6⟩ : ∃ K6 : cL ≫ (xM ≫ p) ⟶ gL, K6 = 𝟙 _ ⊗≫ cL ◁ τRMb.hom ⊗≫ τRCK.hom ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Li ≫ (cL ≫ (a ≫ (pI ≫ mA))) ⟶ P ≫ (Li ≫ (gL ≫ (p' ≫ a))),
      Q = 𝟙 _ ⊗≫ Xh ▷ mA ⊗≫ (P ≫ Li ≫ cL) ◁ X2 ⊗≫ (P ≫ Li) ◁ (K6 ▷ (p' ≫ a)) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨K5, hK5⟩ : ∃ K5 : p' ≫ (a ≫ (w' ≫ (cR ≫ R))) ⟶ bb ≫ (ai ≫ (tL ≫ L)),
      K5 = 𝟙 _ ⊗≫ (p' ≫ a ≫ w') ◁ zC.inv ⊗≫ Θ.inv ▷ (tL ≫ L) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : a ≫ (mA ≫ (w' ≫ (cR ≫ R))) ⟶ kL' ≫ (bb ≫ (ai ≫ (tL ≫ L))),
      J = 𝟙 _ ⊗≫ X2 ▷ (w' ≫ (cR ≫ R)) ⊗≫ (xM ≫ p) ◁ K5 ⊗≫ τRMb.hom ▷ (bb ≫ (ai ≫ (tL ≫ L))) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : fR ≫ (R ≫ M) ⟶ mA ≫ (kR ≫ (cR ≫ R)),
      T1 = 𝟙 _ ⊗≫ fR ◁ rM.inv ⊗≫ iMF.hom ▷ R ⊗≫ mA ◁ (sS.hom ▷ R) ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2 : mA ≫ kR ⟶ pI ≫ (mA ≫ w'),
      T2 = 𝟙 _ ⊗≫ mA ◁ τLbP.inv ⊗≫ mA ◁ nP.inv ⊗≫ iMP.inv ▷ w' ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : a ≫ (mA ≫ kR) ⟶ pV ≫ (xM ≫ (p ≫ (p' ≫ (a ≫ w')))),
      G = 𝟙 _ ⊗≫ a ◁ T2 ⊗≫ zPl.inv ▷ (mA ≫ w') ⊗≫ pV ◁ (X2 ▷ w') ⊗≫ 𝟙 _ := ⟨_, rfl⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp, Iso.refl_hom, BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ ((σP.hom ≫ τLPe.inv) ▷ (R ≫ M)) ⊗≫
          (Xh ▷ (bcR ≫ (R ≫ M)) ≫ (P ≫ (Li ≫ (cL ≫ a))) ◁ Y2) ⊗≫
          (P ≫ Li ≫ cL) ◁ (zMr.inv ▷ (bcR ≫ R)) ⊗≫
          (P ≫ Li) ◁ ((τRCM.hom ≫ σM.hom ≫ τRGb.inv) ▷ (a ≫ (bcR ≫ R))) ⊗≫
          (P ≫ Li ≫ gL ≫ p' ≫ a) ◁ (τLbC.inv ▷ R) ⊗≫ (P ≫ Li ≫ gL ≫ p' ≫ a ≫ w') ◁ zC.inv ⊗≫
          (P ≫ Li ≫ gL) ◁ (Θ.inv ▷ (tL ≫ L)) ⊗≫ P ◁ (zGM.inv ▷ (ai ≫ (tL ≫ L))) ⊗≫
          𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [hXh, hXh', hY2]
        bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ ((σP.hom ≫ τLPe.inv) ▷ (R ≫ M)) ⊗≫
          ((Li ≫ (cL ≫ (a ≫ pI))) ◁ Y2 ≫ Xh ▷ (mA ≫ (bcR ≫ R))) ⊗≫
          (P ≫ Li ≫ cL) ◁ (zMr.inv ▷ (bcR ≫ R)) ⊗≫
          (P ≫ Li) ◁ ((τRCM.hom ≫ σM.hom ≫ τRGb.inv) ▷ (a ≫ (bcR ≫ R))) ⊗≫
          (P ≫ Li ≫ gL ≫ p' ≫ a) ◁ (τLbC.inv ▷ R) ⊗≫ (P ≫ Li ≫ gL ≫ p' ≫ a ≫ w') ◁ zC.inv ⊗≫
          (P ≫ Li ≫ gL) ◁ (Θ.inv ▷ (tL ≫ L)) ⊗≫ P ◁ (zGM.inv ▷ (ai ≫ (tL ≫ L))) ⊗≫
          𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ ((σP.hom ≫ τLPe.inv) ▷ (R ≫ M)) ⊗≫ (Li ≫ cL ≫ a ≫ pI) ◁ Y2 ⊗≫
          (Q ▷ (bcR ≫ R) ≫ (P ≫ (Li ≫ (gL ≫ (p' ≫ a)))) ◁ (τLbC.inv ▷ R)) ⊗≫
          (P ≫ Li ≫ gL ≫ p' ≫ a ≫ w') ◁ zC.inv ⊗≫
          (P ≫ Li ≫ gL) ◁ (Θ.inv ▷ (tL ≫ L)) ⊗≫ P ◁ (zGM.inv ▷ (ai ≫ (tL ≫ L))) ⊗≫
          𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [hS2a, hQ, hK6, hX2]
        bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ ((σP.hom ≫ τLPe.inv) ▷ (R ≫ M)) ⊗≫ (Li ≫ cL ≫ a ≫ pI) ◁ Y2 ⊗≫
          ((Li ≫ (cL ≫ (a ≫ (pI ≫ mA)))) ◁ (τLbC.inv ▷ R) ≫ Q ▷ ((w' ≫ cR) ≫ R)) ⊗≫
          (P ≫ Li ≫ gL ≫ p' ≫ a ≫ w') ◁ zC.inv ⊗≫
          (P ≫ Li ≫ gL) ◁ (Θ.inv ▷ (tL ≫ L)) ⊗≫ P ◁ (zGM.inv ▷ (ai ≫ (tL ≫ L))) ⊗≫
          𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ Sg ⊗≫ Q ▷ (w' ≫ (cR ≫ R)) ⊗≫ (P ≫ Li ≫ gL ≫ p' ≫ a ≫ w') ◁ zC.inv ⊗≫
          (P ≫ Li ≫ gL) ◁ (Θ.inv ▷ (tL ≫ L)) ⊗≫ P ◁ (zGM.inv ▷ (ai ≫ (tL ≫ L))) ⊗≫
          𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [hSg, hY2]
        bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ Sg ⊗≫ (Li ≫ cL) ◁ (zPl.inv ▷ (mA ≫ (w' ≫ (cR ≫ R)))) ⊗≫
          Xh' ▷ (a ≫ (mA ≫ (w' ≫ (cR ≫ R)))) ⊗≫ (P ≫ Li ≫ cL) ◁ (X2 ▷ (w' ≫ (cR ≫ R))) ⊗≫
          (P ≫ Li) ◁ (K6 ▷ (p' ≫ (a ≫ (w' ≫ (cR ≫ R)))) ≫ gL ◁ K5) ⊗≫ P ◁ (zGM.inv ▷ (ai ≫ (tL ≫ L))) ⊗≫
          𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [hQ, hXh, hK5]
        bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ Sg ⊗≫ (Li ≫ cL) ◁ (zPl.inv ▷ (mA ≫ (w' ≫ (cR ≫ R)))) ⊗≫
          Xh' ▷ (a ≫ (mA ≫ (w' ≫ (cR ≫ R)))) ⊗≫ (P ≫ Li ≫ cL) ◁ (X2 ▷ (w' ≫ (cR ≫ R))) ⊗≫
          (P ≫ Li) ◁ ((cL ≫ (xM ≫ p)) ◁ K5 ≫ K6 ▷ (bb ≫ (ai ≫ (tL ≫ L)))) ⊗≫
          P ◁ (zGM.inv ▷ (ai ≫ (tL ≫ L))) ⊗≫ 𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ Sg ⊗≫ (Li ≫ cL) ◁ (zPl.inv ▷ (mA ≫ (w' ≫ (cR ≫ R)))) ⊗≫
          (Xh' ▷ (a ≫ (mA ≫ (w' ≫ (cR ≫ R)))) ≫ (P ≫ (Li ≫ cL)) ◁ J) ⊗≫
          (P ≫ Li) ◁ (τRCK.hom ▷ (bb ≫ (ai ≫ (tL ≫ L)))) ⊗≫ P ◁ (zGM.inv ▷ (ai ≫ (tL ≫ L))) ⊗≫
          𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [hJ, hK6]
        bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ Sg ⊗≫ (Li ≫ cL) ◁ (zPl.inv ▷ (mA ≫ (w' ≫ (cR ≫ R)))) ⊗≫
          ((Li ≫ (cL ≫ pV)) ◁ J ≫ Xh' ▷ (kL' ≫ (bb ≫ (ai ≫ (tL ≫ L))))) ⊗≫
          (P ≫ Li) ◁ (τRCK.hom ▷ (bb ≫ (ai ≫ (tL ≫ L)))) ⊗≫ P ◁ (zGM.inv ▷ (ai ≫ (tL ≫ L))) ⊗≫
          𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ T1 ⊗≫
          (Li ≫ cL) ◁ (G ▷ (cR ≫ R) ≫ (pV ≫ (xM ≫ (p ≫ (p' ≫ (a ≫ w'))))) ◁ zC.inv) ⊗≫
          (Li ≫ cL ≫ pV ≫ xM ≫ p) ◁ (Θ.inv ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL ≫ pV) ◁ (τRMb.hom ▷ (bb ≫ (ai ≫ (tL ≫ L)))) ⊗≫ Pi ▷ (ai ≫ (tL ≫ L)) ⊗≫
          𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [hSg', hPi', hJ, hK5, hG, hT1, hT2, hXh']
        bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ T1 ⊗≫
          (Li ≫ cL) ◁ ((a ≫ (mA ≫ kR)) ◁ zC.inv ≫ G ▷ (dU ≫ (tL ≫ L))) ⊗≫
          (Li ≫ cL ≫ pV ≫ xM ≫ p) ◁ (Θ.inv ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL ≫ pV) ◁ (τRMb.hom ▷ (bb ≫ (ai ≫ (tL ≫ L)))) ⊗≫ Pi ▷ (ai ≫ (tL ≫ L)) ⊗≫
          𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Li ≫ cL ≫ a) ◁ (fR ◁ rM.inv) ⊗≫ (Li ≫ cL ≫ a) ◁ (iMF.hom ▷ R) ⊗≫
          (Li ≫ cL ≫ a ≫ mA) ◁ (sS.hom ▷ R) ⊗≫ (Li ≫ cL ≫ a ≫ mA ≫ kR) ◁ zC.inv ⊗≫
          (Li ≫ cL ≫ a ≫ mA ≫ kR ≫ dU) ◁ ((ηa.hom ≫ ηa.inv) ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL ≫ a ≫ mA) ◁ ((τLbP.inv ▷ dU) ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL ≫ a ≫ mA) ◁ ((nP.inv ▷ dU) ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL ≫ a) ◁ ((iMP.inv ▷ (w' ≫ dU)) ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL) ◁ ((zPl.inv ▷ (mA ≫ w' ≫ dU)) ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL ≫ pV) ◁ ((zMr.inv ▷ (w' ≫ dU)) ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL ≫ pV ≫ xM) ◁ ((νR.inv ▷ (a ≫ w' ≫ dU)) ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL ≫ pV ≫ xM ≫ p) ◁ (Θ.inv ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL ≫ pV) ◁ ((τRMb.hom ▷ (bb ≫ ai)) ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL) ◁ ((iKP.hom ▷ (bb ≫ ai)) ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL ≫ kL') ◁ ((nPb.hom ▷ ai) ▷ (tL ≫ L)) ⊗≫
          (Li ≫ cL) ◁ ((ηa.hom ≫ ηa.inv) ▷ (kL' ≫ bb ≫ pX ≫ ai ≫ tL ≫ L)) ⊗≫
          Li ◁ (τRCK.hom ▷ (bb ≫ pX ≫ ai ≫ tL ≫ L)) ⊗≫ (zGM.inv ▷ pX) ▷ (ai ≫ (tL ≫ L)) ⊗≫
          bhP.inv ▷ (ai ≫ (tL ≫ L)) ⊗≫ 𝟙 ((P ≫ (Ri ≫ gR)) ≫ (ai ≫ (tL ≫ L))) := by
        rw [Iso.hom_inv_id, hPi, hG, hT1, hT2, hX2]
        bicategory
    _ = _ := by
        bicategory

end Cattrace.SXHubAbstract
