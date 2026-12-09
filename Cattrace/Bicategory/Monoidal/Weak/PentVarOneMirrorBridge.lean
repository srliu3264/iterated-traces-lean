import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockRebracketUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesInv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentVarCloseRebracketSwap

/-!
# The bridge between Stay's `pentVar₁` and the mirrored `pentVar₁Mirror` (weak)

G3 hand PX, 2026-12-02, for G1's brick BRK-Dᵐ (`blockBraidDressing_symm_eq_mirror`, node `lem_cyclic_shift_braiding_syllepsis_compat_mirror`; its LEFT
window, hand GR). The twin, for the first pentagon variation, of `Cattrace.Bicategory.Monoidal.Weak.PentVarMirrorBridge` (the bridges (B), (A) for
`pentVar₂`). Stay's `pentVar₁ X Y Z W : (a•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W} ≅ a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W}` is built from `π = pentagonator`,
the mirrored `pentVar₁Mirror X Y Z W : (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ≅ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W}` (ShadowThreeBlockRebracketUpper) from
`π• = pentRev`; they differ exactly by the (V1) variation along the letter `a_{X,Y⊗Z,W}` (and by `π• = π^•`).

* `pentVar₁Mirror_eq_varSrcFirst_pentVar₁_symm` (B₁): `pentVar₁Mirror X Y Z W = varSrcFirst (assocCounit X (Y ⊗ Z) W) (pentVar₁ X Y Z W).symm`.
  Unfold `pentVar₁Mirror` (`varSrcLast`, `varTgtFirst`) and `pentRev` (`fullMate` of `π` along `compCounit₂`, `compUnit₂`): on `(X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W}`
  the chain is `ε⁻¹_{X⊗Y,Z,W}` at the end, then under `(X ⊗ a) ◁ − ▷ a_{X⊗Y,Z,W}` the cells of `pentRev⁻¹` — the inverse counits of `X ⊗ a_{Y,Z,W}`,
  `a_{X,Y⊗Z,W}`, `a_{X,Y,Z} ⊗ W`, then `π`, then the inverse units of `a_{X,Y,Z⊗W}`, `a_{X⊗Y,Z,W}` — and last the inverse unit of `X ⊗ a_{Y,Z,W}` in front.
  Two zigzags cancel, each after one exchange: of `X ⊗ a_{Y,Z,W}` (`whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_right X Y Z W`) and of `a_{X⊗Y,Z,W}`
  (`assocCounit_inv_assocUnit_inv_right (X ⊗ Y) Z W`). What remains — `ε⁻¹_{X,Y⊗Z,W}` in front, the inverse counit of `a_{X,Y,Z} ⊗ W`, `π`, the inverse
  unit of `a_{X,Y,Z⊗W}` — is the chain of `varSrcFirst ε_{X,Y⊗Z,W} (pentVar₁)⁻¹`. The computation is done once for variable 1-cells
  (`varSrcLast_varTgtFirst_fullMate_symm`, private; a plain bicategory, five adjoint equivalences `p, q, r, s, t` and `π : p ≫ q ≫ r ≅ s ≫ t`), so
  each coherence call is small; the monoidal statement is its instance.
* `pentVar₁_eq_pentVar₁Mirror_bridge` (A₁): `pentVar₁ X Y Z W = varSrcFirst (assocUnit X (Y ⊗ Z) W).symm (pentVar₁Mirror X Y Z W).symm` — the twin of
  `pentVar₂_eq_pentVar₂Mirror_bridge`, the form BRK-Dᵐ's LEFT window cites. From (B₁) by the (V2)/(V1) round trip `varTgtFirst_varSrcFirst_cancel`
  (PentVarCloseRebracketSwap) with the zigzag `assocCounit_inv_assocUnit_inv_right X (Y ⊗ Z) W`.

No `α` is needed on either side: the types match literally. Binder `[MonoidalBicategoryWeak B]`, namespace `Cattrace.MonoidalBicategory`; no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C] {x₀ x₁ x₂ x₃ y : C}
  {p : x₀ ⟶ x₁} {p' : x₁ ⟶ x₀} {q : x₁ ⟶ x₂} {q' : x₂ ⟶ x₁} {r : x₂ ⟶ x₃} {r' : x₃ ⟶ x₂}
  {s : x₀ ⟶ y} {s' : y ⟶ x₀} {t : y ⟶ x₃} {t' : x₃ ⟶ y}

/-- The chain of `varSrcFirst εq (varSrcLast ηt (α ≪≫ varTgtFirst εp π⁻¹) ≪≫ α)⁻¹` on `r ≫ t'`: the inverse counit of `q` in front, the inverse counit
of `p` behind `q'`, then `π` and the inverse unit of `t`. -/
private def bridgeChain (εp : p' ≫ p ≅ 𝟙 x₁) (εq : q' ≫ q ≅ 𝟙 x₂) (ηt : 𝟙 y ≅ t ≫ t') (π : p ≫ q ≫ r ≅ s ≫ t) :
    r ≫ t' ⟶ q' ≫ p' ≫ s :=
  𝟙 _ ⊗≫ εq.inv ▷ (r ≫ t') ⊗≫ q' ◁ (εp.inv ▷ (q ≫ r ≫ t')) ⊗≫ (q' ≫ p') ◁ (π.hom ▷ t') ⊗≫ (q' ≫ p' ≫ s) ◁ ηt.inv ⊗≫ 𝟙 _

/-- **The (V3)(V2) variation of the inverse full mate is the (V1) variation of the inverse (V3)(V2) variation** (variable 1-cells). For adjoint
equivalences `p, q, r, s, t` and `π : p ≫ q ≫ r ≅ s ≫ t`, let `π• = fullMate εF ηG π : (r' ≫ q') ≫ p' ≅ t' ≫ s'` (the counit of `p ≫ q ≫ r` and the
unit of `s ≫ t` the nested `compCounit₂`, `compUnit₂`). Reversing in `π•⁻¹` the first target letter `r'` (counit `ηr⁻¹`) and the last source letter `s'`
(unit `εs⁻¹`) gives `r ≫ t' ≅ q' ≫ p' ≫ s`; it is the cell `p' ≫ s ≅ q ≫ r ≫ t'` obtained from `π⁻¹` by reversing `p` and `t`, inverted, with its
first source letter `q` reversed (counit `εq`). Hypotheses: the inverted right zigzags of `r` and of `s`. Proof: unfold; the zigzag of `r` after one
exchange (`ηr⁻¹` with the cells behind it), the zigzag of `s` after one exchange (`εs⁻¹` with the cells in front of it). -/
private theorem varSrcLast_varTgtFirst_fullMate_symm
    (εp : p' ≫ p ≅ 𝟙 x₁) (εq : q' ≫ q ≅ 𝟙 x₂) (ηr : 𝟙 x₂ ≅ r ≫ r') (εr : r' ≫ r ≅ 𝟙 x₃)
    (ηs : 𝟙 x₀ ≅ s ≫ s') (εs : s' ≫ s ≅ 𝟙 y) (ηt : 𝟙 y ≅ t ≫ t')
    (hr : r ◁ εr.inv ≫ (α_ r r' r).inv ≫ ηr.inv ▷ r = (ρ_ r).hom ≫ (λ_ r).inv)
    (hs : s ◁ εs.inv ≫ (α_ s s' s).inv ≫ ηs.inv ▷ s = (ρ_ s).hom ≫ (λ_ s).inv)
    (π : p ≫ q ≫ r ≅ s ≫ t) :
    varSrcLast εs.symm
        (α_ r t' s' ≪≫
          varTgtFirst ηr.symm
            ((α_ r' q' p').symm ≪≫ fullMate (compCounit₂ εp (compCounit₂ εq εr)) (compUnit₂ ηs ηt) π).symm) ≪≫
        α_ q' p' s =
      varSrcFirst εq (varSrcLast ηt (α_ p' s t ≪≫ varTgtFirst εp π.symm) ≪≫ α_ q r t').symm := by
  have hR : (varSrcFirst εq (varSrcLast ηt (α_ p' s t ≪≫ varTgtFirst εp π.symm) ≪≫ α_ q r t').symm).hom =
      bridgeChain εp εq ηt π := by
    simp only [bridgeChain, varSrcFirst, varSrcLast, varTgtFirst, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
    bicategory
  ext
  rw [hR]
  simp only [varSrcLast, varTgtFirst, fullMate, compCounit₂, compUnit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ (r ≫ t') ◁ εs.inv ⊗≫ r ◁ (εr.inv ▷ (t' ≫ s' ≫ s)) ⊗≫
          ((r ≫ r') ◁ (𝟙 _ ⊗≫ bridgeChain εp εq ηt π ▷ (s' ≫ s) ⊗≫ (q' ≫ p') ◁ (ηs.inv ▷ s) ⊗≫ 𝟙 _ :
              r ≫ t' ≫ s' ≫ s ⟶ q' ≫ p' ≫ s) ≫
            ηr.inv ▷ (q' ≫ p' ≫ s)) ⊗≫ 𝟙 _ := by
        simp only [bridgeChain]
        bicategory
    _ = 𝟙 _ ⊗≫ (r ≫ t') ◁ εs.inv ⊗≫ r ◁ (εr.inv ▷ (t' ≫ s' ≫ s)) ⊗≫
          (ηr.inv ▷ (r ≫ t' ≫ s' ≫ s) ≫
            𝟙 x₂ ◁ (𝟙 _ ⊗≫ bridgeChain εp εq ηt π ▷ (s' ≫ s) ⊗≫ (q' ≫ p') ◁ (ηs.inv ▷ s) ⊗≫ 𝟙 _ :
              r ≫ t' ≫ s' ≫ s ⟶ q' ≫ p' ≫ s)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (r ≫ t') ◁ εs.inv ⊗≫ (r ◁ εr.inv ≫ (α_ r r' r).inv ≫ ηr.inv ▷ r) ▷ (t' ≫ s' ≫ s) ⊗≫
          bridgeChain εp εq ηt π ▷ (s' ≫ s) ⊗≫ (q' ≫ p') ◁ (ηs.inv ▷ s) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (r ≫ t') ◁ εs.inv ⊗≫ ((ρ_ r).hom ≫ (λ_ r).inv) ▷ (t' ≫ s' ≫ s) ⊗≫
          bridgeChain εp εq ηt π ▷ (s' ≫ s) ⊗≫ (q' ≫ p') ◁ (ηs.inv ▷ s) ⊗≫ 𝟙 _ := by
        rw [hr]
    _ = 𝟙 _ ⊗≫ ((r ≫ t') ◁ εs.inv ≫ bridgeChain εp εq ηt π ▷ (s' ≫ s)) ⊗≫ (q' ≫ p') ◁ (ηs.inv ▷ s) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (bridgeChain εp εq ηt π ▷ 𝟙 y ≫ (q' ≫ p' ≫ s) ◁ εs.inv) ⊗≫ (q' ≫ p') ◁ (ηs.inv ▷ s) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ bridgeChain εp εq ηt π ⊗≫ (q' ≫ p') ◁ (s ◁ εs.inv ≫ (α_ s s' s).inv ≫ ηs.inv ▷ s) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ bridgeChain εp εq ηt π ⊗≫ (q' ≫ p') ◁ ((ρ_ s).hom ≫ (λ_ s).inv) ⊗≫ 𝟙 _ := by
        rw [hs]
    _ = _ := by
        bicategory

end Generic

section Bridge

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (B₁) `pentVar₁Mirror` is Stay's `pentVar₁` inverted and varied by (V1) along `a_{X,Y⊗Z,W} ⊣ a•_{X,Y⊗Z,W}` (counit `assocCounit X (Y ⊗ Z) W`): the
instance of `varSrcLast_varTgtFirst_fullMate_symm` at `p = a_{X,Y,Z} ⊗ W`, `q = a_{X,Y⊗Z,W}`, `r = X ⊗ a_{Y,Z,W}`, `s = a_{X⊗Y,Z,W}`, `t = a_{X,Y,Z⊗W}`,
`π = pentagonator X Y Z W`, with the zigzags `whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_right X Y Z W` (AssocEquivTrianglesInv) and
`assocCounit_inv_assocUnit_inv_right (X ⊗ Y) Z W` (AssocEquivTriangles). The twin of `pentVar₂Mirror_eq_varSrcLast_pentVar₂_symm`. -/
theorem pentVar₁Mirror_eq_varSrcFirst_pentVar₁_symm (X Y Z W : B) :
    pentVar₁Mirror X Y Z W = varSrcFirst (assocCounit X (Y ⊗ Z) W) (pentVar₁ X Y Z W).symm :=
  varSrcLast_varTgtFirst_fullMate_symm (whiskerRightEquivCounit (assocCounit X Y Z) W) (assocCounit X (Y ⊗ Z) W)
    (whiskerLeftEquivUnit X (assocUnit Y Z W)) (whiskerLeftEquivCounit X (assocCounit Y Z W))
    (assocUnit (X ⊗ Y) Z W) (assocCounit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))
    (whiskerLeftEquiv_assocCounit_inv_assocUnit_inv_right X Y Z W) (assocCounit_inv_assocUnit_inv_right (X ⊗ Y) Z W)
    (pentagonator X Y Z W)

/-- (A₁) Stay's `pentVar₁` is the mirrored `pentVar₁Mirror` inverted and varied by (V1) along `a•_{X,Y⊗Z,W} ⊣ a_{X,Y⊗Z,W}` (counit
`(assocUnit X (Y ⊗ Z) W).symm`) — the bridge BRK-Dᵐ's LEFT window needs where the mirror dressing's `pentVar₁Mirror` meets the inverse dressing's
`(pentVar₁)⁻¹`: at the level of inverses, `(pentVar₁ X Y Z W)⁻¹` is `a_{X,Y⊗Z,W} ◁ pentVar₁Mirror X Y Z W` followed by `(assocUnit X (Y ⊗ Z) W)⁻¹` on the
pair `a a•` in front. From (B₁) by the (V2)/(V1) round trip `varTgtFirst_varSrcFirst_cancel` with the inverted right zigzag of `a` at `(X, Y⊗Z, W)`.
The twin of `pentVar₂_eq_pentVar₂Mirror_bridge`. -/
theorem pentVar₁_eq_pentVar₁Mirror_bridge (X Y Z W : B) :
    pentVar₁ X Y Z W = varSrcFirst (assocUnit X (Y ⊗ Z) W).symm (pentVar₁Mirror X Y Z W).symm := by
  rw [pentVar₁Mirror_eq_varSrcFirst_pentVar₁_symm]
  apply Iso.ext_inv
  simpa only [varSrcFirst, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc] using
    (varTgtFirst_varSrcFirst_cancel (assocUnit X (Y ⊗ Z) W) (assocCounit X (Y ⊗ Z) W)
      (assocCounit_inv_assocUnit_inv_right X (Y ⊗ Z) W) (pentVar₁ X Y Z W).inv).symm

end Bridge

end MonoidalBicategory

end Cattrace
