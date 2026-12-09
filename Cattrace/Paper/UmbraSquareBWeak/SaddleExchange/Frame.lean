import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.FrameDerivation

/-!
# The saddle exchange (SX) from ANY frame with four corner identities

Seven theorems, proved, no `sorry`, and twelve cells (typed and proved by SHEAF G4 hand SX, 2026-12-02). (SX) is the saddle exchange,
the proposition `Cattrace.TwoDualizableData.SaddleExchange d M P` of the statement module
(`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`): `xiAB ; curl′ = curl ; xiBA`, an identity of 2-cells between the cells
`bigSqXiAB`, `bigSqXiBA`, `bigSqCurl`, `bigSqCurl'` of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`. This module is the PARAMETRIC
layer of its proof: `saddleExchange_of_frame` derives (SX) from four identities between isomorphisms, for every pair of 1-cells
`Y_L, Y_R : W ⟶ W`, every isomorphism `θ : Y_R ≅ Y_L` and every four isomorphisms `t`, `t′`, `u`, `u′`; nothing else is assumed about them.

## The cells

`A` is a 0-cell with 2-dualizable data `d`, `A* = d.dual`, `W = A ⊗ (A* ⊗ A)`, and `P`, `M : A ⟶ A` are two 1-cells.

* The half-frames are `𝖯 = d.splitP`, `𝖰* = d.splitQStar : A ⟶ W` (heads) and `𝖯* = d.splitPStar`, `𝖰 = d.splitQ : W ⟶ A` (tails), of
  `Cattrace.Bicategory.Monoidal.DualTriangleCompare`. The two mergers `δ = SaddleFrame.delta d : 𝖯 ⟹ 𝖰*` and `δ° = SaddleFrame.deltaO d : 𝖯* ⟹ 𝖰`
  (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.FrameDerivation`) are 2-cells, not isomorphisms.
* The four 1-cells of (SX), each read as a half-frame and a rest:
  the source of `xiAB` is `𝖯 ⊙ tl`, `tl = sxTailLo d P M` (`sxSrcLoIso`: `bigSqZigSplit` and one associator);
  its target is `hd ⊙ 𝖰`, `hd = sxHeadLo d P M` (`sxMidLoIso`: `bigSqZigHeadQ` inverted and one associator);
  the source of `xiBA` is `hd′ ⊙ 𝖯*`, `hd′ = sxHeadUp d P M` (`sxSrcUpIso`: `bigSqZigUpSplit` and one associator);
  its target is `𝖰* ⊙ tl′`, `tl′ = sxTailUp d P M` (`sxTgtUpIso`: `bigSqQStarTail` inverted and one associator).
* `λ₁ = sxLam1 d P M : 𝖰* ⊙ tl ≅ hd ⊙ 𝖯*` — `bigSqFrameScalar` whiskered by `M`, `Cattrace.ScalarBox.scalarBoxNat M` (the scalar box carried past `M`),
  then behind `M`: `bigSqBoxMapIso (bigSqScalarLoIso d P)`, `bigSqBoxSwap`, `bigSqBoxLeftSplit`; associators at both ends.
* `λ₂ = sxLam2 d P M : hd′ ⊙ 𝖰 ≅ 𝖯 ⊙ tl′` — `bigSqFrameScalarUp` behind `P`, `Cattrace.ScalarBox.scalarBoxNat P` inverted, then in front of `P`:
  `bigSqBoxSwapZeta`, `bigSqBoxLeftSplit`, `bigSqZigHeadP` whiskered by the tail; associators at both ends.
* `sxCurlFr d P M : 𝖯 ⊙ tl ≅ hd′ ⊙ 𝖯*` and `sxCurlFr' d P M : hd ⊙ 𝖰 ≅ 𝖰* ⊙ tl′` — `bigSqCurl` and `bigSqCurl'` between the four readings.

The cells named here are those of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells` (`bigSqZigHeadQ`, `bigSqQStarTail`,
`bigSqBoxMapIso`, `bigSqScalarLoIso`, `bigSqBoxSwap`, `bigSqBoxSwapZeta`, `bigSqBoxLeftSplit`, `bigSqZigHeadP`),
`Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm` (`bigSqZigSplit`, `bigSqFrameScalar`),
`Cattrace.Paper.UmbraSquareBWeak.RightNormalForm` (`bigSqZigUpSplit`, `bigSqFrameScalarUp`) and
`Cattrace.Bicategory.Monoidal.ScalarBox` (`Cattrace.ScalarBox.scalarBoxNat`).

## The theorems

* `sx_frame_chase` (any bicategory): for 2-cells `δ : p ⟹ q*`, `δ° : p* ⟹ q`, isomorphisms `t : tl ≅ Y_L ⊙ p*`, `t′ : hd′ ≅ p ⊙ Y_R`,
  `u : q* ⊙ Y_L ≅ hd`, `u′ : Y_R ⊙ q ≅ tl′`, `θ : Y_R ≅ Y_L` and 2-cells `λ₁`, `λ₂`, `c`, `c′` that factor through them — the four corner
  identities `λ₁ = q* ◁ t ; u ▷ p*`, `λ₂ = t′ ▷ q ; p ◁ u′`, `c = p ◁ t ; p ◁ (θ⁻¹ ▷ p*) ; t′⁻¹ ▷ p*`,
  `c′ = u⁻¹ ▷ q ; q* ◁ (θ⁻¹ ▷ q) ; q* ◁ u′`, each with its associator — `(δ ▷ tl ; λ₁ ; hd ◁ δ°) ; c′ = c ; (hd′ ◁ δ° ; λ₂ ; δ ▷ tl′)`.
* `sx_unfold_left`, `sx_unfold_right` (any bicategory): a composite of the shape of `bigSqXiAB`, of `bigSqXiBA`, re-bracketed as a
  re-bracketing, one merger whiskered, an isomorphism, the other merger whiskered, a re-bracketing.
* `sx_conj` (any category): an exchange square between four isomorphic readings of its corners gives the square of the corners.
* `bigSqXiAB_eq_frame`: `bigSqXiAB d P M = sxSrcLoIso ; (δ ▷ tl ; λ₁ ; hd ◁ δ°) ; sxMidLoIso⁻¹`.
* `bigSqXiBA_eq_frame`: `bigSqXiBA d P M = sxSrcUpIso ; (hd′ ◁ δ° ; λ₂ ; δ ▷ tl′) ; sxTgtUpIso⁻¹`.
* `saddleExchange_of_frame`: for `t : tl ≅ Y_L ⊙ 𝖯*`, `t′ : hd′ ≅ 𝖯 ⊙ Y_R`, `u : 𝖰* ⊙ Y_L ≅ hd`, `u′ : Y_R ⊙ 𝖰 ≅ tl′`, `θ : Y_R ≅ Y_L`,
  the four corner identities — named (SX-L) for `λ₁` (hypothesis `hL`), (SX-R) for `λ₂` (`hR`), (CURL) for `sxCurlFr` (`hc`), (CURL′) for
  `sxCurlFr'` (`hc'`) — imply `SaddleExchange d M P`.

**The class.** `sx_frame_chase`, `sx_unfold_left`, `sx_unfold_right` bind a bicategory and `sx_conj` a category, nothing else. The cells
and the three other theorems are typed over and bind `SymmetricMonoidalBicategoryWeak`, with `d : TwoDualizableData A`.

**Proof.** `sx_frame_chase`: four uses of the interchange law (`whisker_exchange`, Mathlib) — `δ°` past `u`, past `t′` and past `θ⁻¹`,
and `δ` past the tail. `sx_unfold_left`, `sx_unfold_right`: the functoriality of the whiskerings and the tactic `bicategory`.
`bigSqXiAB_eq_frame`, `bigSqXiBA_eq_frame`: `sx_unfold_left`, `sx_unfold_right` at the cells of the definitions of `bigSqXiAB`, `bigSqXiBA`.
`saddleExchange_of_frame`: `sx_conj` at these two forms and `sx_frame_chase` at `δ`, `δ°`. No landed fact beyond the definitions is used.

**Source.** No document states it; (SX) is a proposition of the statement module, and this is the formal layer of its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal steps (any bicategory, any category) -/

/-- **The frame chase**, in any bicategory: two 2-cells `δ : p ⟹ q*`, `δ° : p* ⟹ q`, two frames `Y_L`, `Y_R` with `θ : Y_R ≅ Y_L`,
and four conversions; if the four isomorphisms `λ₁`, `λ₂`, `c`, `c′` factor through the frames (the four corner identities), then
"`δ`, `λ₁`, `δ°`, `c′`" equals "`c`, `δ°`, `λ₂`, `δ`". Four uses of the interchange law. -/
theorem sx_frame_chase {B : Type u} [Bicategory.{w, v} B] {a W : B}
    {p qs : a ⟶ W} {ps q : W ⟶ a} (δ : p ⟶ qs) (δo : ps ⟶ q)
    {tl tl' : W ⟶ a} {hd hd' : a ⟶ W} {YL YR : W ⟶ W}
    (t : tl ≅ YL ≫ ps) (t' : hd' ≅ p ≫ YR) (u : qs ≫ YL ≅ hd) (u' : YR ≫ q ≅ tl') (θ : YR ≅ YL)
    {lam1 : qs ≫ tl ⟶ hd ≫ ps} {lam2 : hd' ≫ q ⟶ p ≫ tl'}
    {c : p ≫ tl ⟶ hd' ≫ ps} {c' : hd ≫ q ⟶ qs ≫ tl'}
    (hL : lam1 = qs ◁ t.hom ≫ (α_ qs YL ps).inv ≫ u.hom ▷ ps)
    (hR : lam2 = t'.hom ▷ q ≫ (α_ p YR q).hom ≫ p ◁ u'.hom)
    (hc : c = p ◁ t.hom ≫ p ◁ (θ.inv ▷ ps) ≫ (α_ p YR ps).inv ≫ t'.inv ▷ ps)
    (hc' : c' = u.inv ▷ q ≫ (α_ qs YL q).hom ≫ qs ◁ (θ.inv ▷ q) ≫ qs ◁ u'.hom) :
    (δ ▷ tl ≫ lam1 ≫ hd ◁ δo) ≫ c' = c ≫ (hd' ◁ δo ≫ lam2 ≫ δ ▷ tl') := by
  subst hL hR hc hc'
  have h1 : u.hom ▷ ps ≫ hd ◁ δo ≫ u.inv ▷ q = (qs ≫ YL) ◁ δo := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  have h2 : t'.inv ▷ ps ≫ hd' ◁ δo ≫ t'.hom ▷ q = (p ≫ YR) ◁ δo := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.comp_id]
  have h3 : YL ◁ δo ≫ θ.inv ▷ q = θ.inv ▷ ps ≫ YR ◁ δo := whisker_exchange θ.inv δo
  calc (δ ▷ tl ≫ (qs ◁ t.hom ≫ (α_ qs YL ps).inv ≫ u.hom ▷ ps) ≫ hd ◁ δo) ≫
        u.inv ▷ q ≫ (α_ qs YL q).hom ≫ qs ◁ (θ.inv ▷ q) ≫ qs ◁ u'.hom
      = δ ▷ tl ≫ qs ◁ t.hom ≫ (α_ qs YL ps).inv ≫ (u.hom ▷ ps ≫ hd ◁ δo ≫ u.inv ▷ q) ≫
          (α_ qs YL q).hom ≫ qs ◁ (θ.inv ▷ q) ≫ qs ◁ u'.hom := by
        simp only [Category.assoc]
    _ = δ ▷ tl ≫ qs ◁ (t.hom ≫ (YL ◁ δo ≫ θ.inv ▷ q) ≫ u'.hom) := by
        rw [h1]
        simp only [whiskerLeft_comp, Category.assoc]
        bicategory
    _ = δ ▷ tl ≫ qs ◁ (t.hom ≫ (θ.inv ▷ ps ≫ YR ◁ δo) ≫ u'.hom) := by rw [h3]
    _ = p ◁ (t.hom ≫ (θ.inv ▷ ps ≫ YR ◁ δo) ≫ u'.hom) ≫ δ ▷ tl' := (whisker_exchange δ _).symm
    _ = (p ◁ t.hom ≫ p ◁ (θ.inv ▷ ps) ≫ (α_ p YR ps).inv) ≫ (p ≫ YR) ◁ δo ≫
          (α_ p YR q).hom ≫ p ◁ u'.hom ≫ δ ▷ tl' := by
        simp only [whiskerLeft_comp, Category.assoc]
        bicategory
    _ = (p ◁ t.hom ≫ p ◁ (θ.inv ▷ ps) ≫ (α_ p YR ps).inv ≫ t'.inv ▷ ps) ≫
          hd' ◁ δo ≫ (t'.hom ▷ q ≫ (α_ p YR q).hom ≫ p ◁ u'.hom) ≫ δ ▷ tl' := by
        rw [← h2]
        simp only [Category.assoc]

/-- `xiAB` read in the frame, in any bicategory: "`(zs ; δ ▷ SF ; fs) ▷ M ; cr ; M ◁ (bm ; sw ; sp ; ZH ◁ δ° ; zq)`" re-bracketed as
"(re-bracketing) ; `δ ▷ (SF ⊙ M)` ; (an isomorphism) ; `(M ⊙ ZH) ◁ δ°` ; (re-bracketing)". Associators and the functoriality of the
whiskerings only. -/
theorem sx_unfold_left {B : Type u} [Bicategory.{w, v} B] {a W : B}
    {Z S S' SL J M : a ⟶ a} {p qs ZH : a ⟶ W} {SF ps q : W ⟶ a}
    (zs : Z ≅ p ≫ SF) (δ : p ⟶ qs) (fs : qs ≫ SF ≅ S) (cr : S ≫ M ≅ M ≫ S) (bm : S ≅ S') (sw : S' ≅ SL)
    (sp : SL ≅ ZH ≫ ps) (δo : ps ⟶ q) (zq : ZH ≫ q ≅ J) :
    (zs.hom ≫ δ ▷ SF ≫ fs.hom) ▷ M ≫ cr.hom ≫ M ◁ (bm.hom ≫ sw.hom ≫ sp.hom ≫ ZH ◁ δo ≫ zq.hom) =
      (zs.hom ▷ M ≫ (α_ p SF M).hom) ≫
        (δ ▷ (SF ≫ M) ≫
          ((α_ qs SF M).inv ≫ fs.hom ▷ M ≫ cr.hom ≫ M ◁ (bm.hom ≫ sw.hom ≫ sp.hom) ≫ (α_ M ZH ps).inv) ≫
          (M ≫ ZH) ◁ δo) ≫
        ((α_ M ZH q).hom ≫ M ◁ zq.hom) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  bicategory

/-- `xiBA` read in the frame, in any bicategory (the mirror of `sx_unfold_left`). -/
theorem sx_unfold_right {B : Type u} [Bicategory.{w, v} B] {a W : B}
    {Z S SL J P : a ⟶ a} {p qs HU ZH : a ⟶ W} {ps q TU : W ⟶ a}
    (zs : Z ≅ HU ≫ ps) (δo : ps ⟶ q) (fs : HU ≫ q ≅ S) (cr : S ≫ P ≅ P ≫ S) (sw : S ≅ SL)
    (sp : SL ≅ ZH ≫ TU) (hp : ZH ≅ p) (δ : p ⟶ qs) (zq : qs ≫ TU ≅ J) :
    P ◁ (zs.hom ≫ HU ◁ δo ≫ fs.hom) ≫ cr.inv ≫ (sw.hom ≫ sp.hom ≫ hp.hom ▷ TU ≫ δ ▷ TU ≫ zq.hom) ▷ P =
      (P ◁ zs.hom ≫ (α_ P HU ps).inv) ≫
        ((P ≫ HU) ◁ δo ≫
          ((α_ P HU q).hom ≫ P ◁ fs.hom ≫ cr.inv ≫ (sw.hom ≫ sp.hom ≫ hp.hom ▷ TU) ▷ P ≫ (α_ p TU P).hom) ≫
          δ ▷ (TU ≫ P)) ≫
        ((α_ qs TU P).inv ≫ zq.hom ▷ P) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  bicategory

/-- The conjugation step, in any category: an exchange square read between four re-bracketings. -/
theorem sx_conj {C : Type*} [Category C] {y y' j j' fy fy' fj fj' : C}
    {ey : y ≅ fy} {ey' : y' ≅ fy'} {ej : j ≅ fj} {ej' : j' ≅ fj'}
    {xiAB : y ⟶ j} {xiBA : y' ⟶ j'} {curl : y ≅ y'} {curl' : j ≅ j'}
    {F : fy ⟶ fj} {G : fy' ⟶ fj'}
    (hA : xiAB = ey.hom ≫ F ≫ ej.inv) (hB : xiBA = ey'.hom ≫ G ≫ ej'.inv)
    (h : F ≫ (ej.symm ≪≫ curl' ≪≫ ej').hom = (ey.symm ≪≫ curl ≪≫ ey').hom ≫ G) :
    xiAB ≫ curl'.hom = curl.hom ≫ xiBA := by
  subst hA hB
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at h
  have h' := congrArg (fun x => ey.hom ≫ x ≫ ej'.inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at h'
  simpa only [Category.assoc] using h'

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

noncomputable section

/-! ### The four 1-cells of (SX) in half-frames -/

/-- The tail of `𝕪 = Z(C, F_P) ⊙ M` behind `𝖯`: `((U_A ⊗ F_P) ⊙ R_A) ⊙ M`, `F_P = b′ ⊙ X_P ⊙ C*`. -/
abbrev sxTailLo : A ⊗ (d.dual ⊗ A) ⟶ A := sinkFrame d (genSink d P) ≫ M

/-- The head of `𝕛 = M ⊙ Z(E* b′ X_P, E)` in front of `𝖰`: `M ⊙ (L•_A ⊙ ((E* ⊙ b′ ⊙ X_P) ⊗ U_A) ⊙ a)`. -/
abbrev sxHeadLo : A ⟶ A ⊗ (d.dual ⊗ A) := M ≫ bigSqZigHead (bigSqSrcLo d P)

/-- The head of `𝕪° = P ⊙ Z°(G_M, C*)` in front of `𝖯*`: `P ⊙ (R•_A ⊙ (U_A ⊗ G_M))`, `G_M = C ⊙ X_M ⊙ b`. -/
abbrev sxHeadUp : A ⟶ A ⊗ (d.dual ⊗ A) := P ≫ sourceFrame d (genSource d M)

/-- The tail of `𝕛° = Z°(E*, X_M b E) ⊙ P` behind `𝖰*`: `(a• ⊙ ((X_M ⊙ b ⊙ E) ⊗ U_A) ⊙ L_A) ⊙ P`. -/
abbrev sxTailUp : A ⊗ (d.dual ⊗ A) ⟶ A := bigSqZigTailUp (lambdaEshRest d M) ≫ P

/-- `𝕪 = Z(C, F_P) ⊙ M ≅ 𝖯 ⊙ tl` (`bigSqZigSplit`, one associator). -/
def sxSrcLoIso : (genSinkEvents d P).T ≫ M ≅ d.splitP ≫ sxTailLo d P M :=
  whiskerRightIso (bigSqZigSplit d (genSink d P)) M ≪≫ α_ d.splitP (sinkFrame d (genSink d P)) M

/-- `𝕛 = M ⊙ Z(E* b′ X_P, E) ≅ hd ⊙ 𝖰` (`bigSqZigHeadQ` inverted, one associator). -/
def sxMidLoIso : M ≫ MonoidalBicategory.triangleOneCell (bigSqSrcLo d P) d.ev ≅ sxHeadLo d P M ≫ d.splitQ :=
  whiskerLeftIso M (bigSqZigHeadQ d (bigSqSrcLo d P)).symm ≪≫ (α_ M (bigSqZigHead (bigSqSrcLo d P)) d.splitQ).symm

/-- `𝕪° = P ⊙ Z°(G_M, C*) ≅ hd′ ⊙ 𝖯*` (`bigSqZigUpSplit`, one associator). -/
def sxSrcUpIso : P ≫ (genSourceEvents d M).T ≅ sxHeadUp d P M ≫ d.splitPStar :=
  whiskerLeftIso P (bigSqZigUpSplit d (genSource d M)) ≪≫ (α_ P (sourceFrame d (genSource d M)) d.splitPStar).symm

/-- `𝕛° = Z°(E*, X_M b E) ⊙ P ≅ 𝖰* ⊙ tl′` (`bigSqQStarTail` inverted, one associator). -/
def sxTgtUpIso : (upperEventsSnk d (lambdaEshRest d M)).T ≫ P ≅ d.splitQStar ≫ sxTailUp d P M :=
  whiskerRightIso (bigSqQStarTail d (lambdaEshRest d M)).symm P ≪≫ α_ d.splitQStar (bigSqZigTailUp (lambdaEshRest d M)) P

/-! ### The isomorphisms between the two mergers -/

/-- **`λ₁`**, the isomorphism of `xiAB` between `δ` and `δ°`: `𝖰* ⊙ tl ≅ hd ⊙ 𝖯*` — the frame read as the scalar box of
`⟨⟨P⟩⟩ = E* ⊙ F_P` (`bigSqFrameScalar`), the box carried past `M` (`scalarBoxNat`), the scalar re-bracketed as
`(E* b′ X_P) ⊙ C*` (`bigSqScalarLoIso`), the swap THROUGH `u_A` (`bigSqBoxSwap`), the split (`bigSqBoxLeftSplit`). Triangle-free. -/
def sxLam1 : d.splitQStar ≫ sxTailLo d P M ≅ sxHeadLo d P M ≫ d.splitPStar :=
  (α_ d.splitQStar (sinkFrame d (genSink d P)) M).symm ≪≫
    whiskerRightIso (bigSqFrameScalar d (genSink d P)) M ≪≫
    Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P) ≪≫
    whiskerLeftIso M (bigSqBoxMapIso (bigSqScalarLoIso d P) ≪≫ bigSqBoxSwap A (bigSqSrcLo d P ≫ d.coevDual) ≪≫
      bigSqBoxLeftSplit (bigSqSrcLo d P) d.coevDual) ≪≫
    (α_ M (bigSqZigHead (bigSqSrcLo d P)) d.splitPStar).symm

/-- **`λ₂`**, the isomorphism of `xiBA` between `δ°` and `δ`: `hd′ ⊙ 𝖰 ≅ 𝖯 ⊙ tl′` — the frame read as the scalar box of
`⟨M⟩ = C ⊙ X_M ⊙ b ⊙ E` (`bigSqFrameScalarUp`), the box carried back past `P` (`scalarBoxNat` inverted), the swap THROUGH
`ζ_A` (`bigSqBoxSwapZeta`), the split (`bigSqBoxLeftSplit`), the head read as `𝖯` (`bigSqZigHeadP`). Triangle-free. -/
def sxLam2 : sxHeadUp d P M ≫ d.splitQ ≅ d.splitP ≫ sxTailUp d P M :=
  α_ P (sourceFrame d (genSource d M)) d.splitQ ≪≫
    whiskerLeftIso P (bigSqFrameScalarUp d M) ≪≫
    (Cattrace.ScalarBox.scalarBoxNat P (shWord d M)).symm ≪≫
    whiskerRightIso (bigSqBoxSwapZeta A (d.coev ≫ lambdaEshRest d M) ≪≫ bigSqBoxLeftSplit d.coev (lambdaEshRest d M) ≪≫
      whiskerRightIso (bigSqZigHeadP d) (bigSqZigTailUp (lambdaEshRest d M))) P ≪≫
    α_ d.splitP (bigSqZigTailUp (lambdaEshRest d M)) P

/-- `curl` between the half-frame forms of `𝕪` and `𝕪°`: `𝖯 ⊙ tl ≅ hd′ ⊙ 𝖯*`. -/
def sxCurlFr : d.splitP ≫ sxTailLo d P M ≅ sxHeadUp d P M ≫ d.splitPStar :=
  (sxSrcLoIso d P M).symm ≪≫ bigSqCurl d P M ≪≫ sxSrcUpIso d P M

/-- `curl′` between the half-frame forms of `𝕛` and `𝕛°`: `hd ⊙ 𝖰 ≅ 𝖰* ⊙ tl′`. -/
def sxCurlFr' : sxHeadLo d P M ≫ d.splitQ ≅ d.splitQStar ≫ sxTailUp d P M :=
  (sxMidLoIso d P M).symm ≪≫ bigSqCurl' d P M ≪≫ sxTgtUpIso d P M

/-! ### `xiAB`, `xiBA` in the frame -/

/-- **`xiAB` in the frame**: `xiAB = (δ ▷ tl) ; λ₁ ; (hd ◁ δ°)` between the re-bracketings `sxSrcLoIso`, `sxMidLoIso`. The cell
`bigSqMerge` is `δ` whiskered by the sink frame (`sinkFrameSquarePC d F` is the text of `SaddleFrame.delta d ▷ sinkFrame d F`), and
`bigSqOpenLo` ends with `δ°` whiskered by the head. -/
theorem bigSqXiAB_eq_frame :
    bigSqXiAB d P M =
      (sxSrcLoIso d P M).hom ≫
        (SaddleFrame.delta d ▷ sxTailLo d P M ≫ (sxLam1 d P M).hom ≫ sxHeadLo d P M ◁ SaddleFrame.deltaO d) ≫
        (sxMidLoIso d P M).inv :=
  sx_unfold_left (bigSqZigSplit d (genSink d P)) (SaddleFrame.delta d) (bigSqFrameScalar d (genSink d P))
    (Cattrace.ScalarBox.scalarBoxNat M (d.evDual ≫ genSink d P)) (bigSqBoxMapIso (bigSqScalarLoIso d P))
    (bigSqBoxSwap A (bigSqSrcLo d P ≫ d.coevDual)) (bigSqBoxLeftSplit (bigSqSrcLo d P) d.coevDual) (SaddleFrame.deltaO d)
    (bigSqZigHeadQ d (bigSqSrcLo d P))

/-- **`xiBA` in the frame**: `xiBA = (hd′ ◁ δ°) ; λ₂ ; (δ ▷ tl′)` between the re-bracketings `sxSrcUpIso`, `sxTgtUpIso`. The cell
`bigSqMergeUp` is `δ°` whiskered by the source frame (`sourceFrameSquarePC d G` is the text of `sourceFrame d G ◁ SaddleFrame.deltaO d`), and
`bigSqOpenUp` ends with `δ` whiskered by the tail. -/
theorem bigSqXiBA_eq_frame :
    bigSqXiBA d P M =
      (sxSrcUpIso d P M).hom ≫
        (sxHeadUp d P M ◁ SaddleFrame.deltaO d ≫ (sxLam2 d P M).hom ≫ SaddleFrame.delta d ▷ sxTailUp d P M) ≫
        (sxTgtUpIso d P M).inv :=
  sx_unfold_right (bigSqZigUpSplit d (genSource d M)) (SaddleFrame.deltaO d) (bigSqFrameScalarUp d M)
    (Cattrace.ScalarBox.scalarBoxNat P (shWord d M)) (bigSqBoxSwapZeta A (d.coev ≫ lambdaEshRest d M)) (bigSqBoxLeftSplit d.coev (lambdaEshRest d M))
    (bigSqZigHeadP d) (SaddleFrame.delta d) (bigSqQStarTail d (lambdaEshRest d M))

/-! ### (SX) from a frame -/

/-- **(SX) from ANY frame with the four corner identities** (the parametric reduction).
For every pair of 1-cells `Y_L, Y_R : W ⟶ W`, every isomorphism `θ : Y_R ≅ Y_L` and every four conversions
`t : tl ≅ Y_L ⊙ 𝖯*`, `t′ : hd′ ≅ 𝖯 ⊙ Y_R`, `u : 𝖰* ⊙ Y_L ≅ hd`, `u′ : Y_R ⊙ 𝖰 ≅ tl′`: if
(SX-L) `λ₁ = 𝖰* ◁ t ; u ▷ 𝖯*`, (SX-R) `λ₂ = t′ ▷ 𝖰 ; 𝖯 ◁ u′`, (CURL) `curl = 𝖯 ◁ t ; 𝖯 ◁ θ⁻¹ ▷ 𝖯* ; t′⁻¹ ▷ 𝖯*`,
(CURL′) `curl′ = u⁻¹ ▷ 𝖰 ; 𝖰* ◁ θ⁻¹ ▷ 𝖰 ; 𝖰* ◁ u′`, then `SaddleExchange d M P`. In the frame `𝖯 ⊙ Y ⊙ 𝖯*` the mergers `δ` (at the head)
and `δ°` (at the tail) commute by the interchange law. All four hypotheses are identities of ISOMORPHISMS.
-/
theorem saddleExchange_of_frame {YL YR : A ⊗ (d.dual ⊗ A) ⟶ A ⊗ (d.dual ⊗ A)}
    (t : sxTailLo d P M ≅ YL ≫ d.splitPStar) (t' : sxHeadUp d P M ≅ d.splitP ≫ YR)
    (u : d.splitQStar ≫ YL ≅ sxHeadLo d P M) (u' : YR ≫ d.splitQ ≅ sxTailUp d P M) (θ : YR ≅ YL)
    (hL : (sxLam1 d P M).hom =
      d.splitQStar ◁ t.hom ≫ (α_ d.splitQStar YL d.splitPStar).inv ≫ u.hom ▷ d.splitPStar)
    (hR : (sxLam2 d P M).hom = t'.hom ▷ d.splitQ ≫ (α_ d.splitP YR d.splitQ).hom ≫ d.splitP ◁ u'.hom)
    (hc : (sxCurlFr d P M).hom =
      d.splitP ◁ t.hom ≫ d.splitP ◁ (θ.inv ▷ d.splitPStar) ≫ (α_ d.splitP YR d.splitPStar).inv ≫ t'.inv ▷ d.splitPStar)
    (hc' : (sxCurlFr' d P M).hom =
      u.inv ▷ d.splitQ ≫ (α_ d.splitQStar YL d.splitQ).hom ≫ d.splitQStar ◁ (θ.inv ▷ d.splitQ) ≫ d.splitQStar ◁ u'.hom) :
    SaddleExchange d M P :=
  sx_conj (bigSqXiAB_eq_frame d P M) (bigSqXiBA_eq_frame d P M)
    (sx_frame_chase (SaddleFrame.delta d) (SaddleFrame.deltaO d) t t' u u' θ hL hR hc hc')

end

end TwoDualizableData

end Cattrace
