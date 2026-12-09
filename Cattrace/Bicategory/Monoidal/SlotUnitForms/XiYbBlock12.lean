import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxter

/-!
# The block Yang–Baxter `YB'(X, Y₁⊗Y₂, W)` as letters (frozen statement, G3 → G1's zam worker; piece 4 of `nb_beta_eq`)

`ybBlock21_rebrConj` (XiYangBaxter, by G1 for zam) writes `braidNat (b_{X⊗Y,Z}) (𝟙 W)` — the bundle `X⊗Y` in the FIRST argument of
the crossing that passes `W` — as its ten letters. This module states the twin with the bundle in the SECOND argument:
`braidNatW' (Word.braid X (Y₁ ⊗ Y₂)) W = braidNat (b_{X,Y₁⊗Y₂}) (𝟙 W)` is `R₁(X,Y₁,Y₂) ▷ W` (the crossing split into
`a• ⊙ (b_{X,Y₁} ▷ Y₂) ⊙ a ⊙ (Y₁ ◁ b_{X,Y₂}) ⊙ a•`); then the five factors cross `W` in turn, the LAST first
(`braidNatW'_natural_rebrConj'`, then `braidNatW'_comp_rebrConj'` four times): `a•_{Y₁,Y₂,X}` is bookkeeping
(`rebrConj_braidNatW'_rebr`), `Y₁ ◁ b_{X,Y₂}` gives `S₁(Y₁,Y₂⊗X,W)`, `Y₁ ◁ YB'(X,Y₂,W)`, the interchange `icW' b_{Y₁,W} b_{X,Y₂}`,
`S₁(Y₁,X⊗Y₂,W)⁻¹` (`ybLm_rebrConj'` at `(Z,X,Y) := (Y₁,X,Y₂)`), `a_{Y₁,X,Y₂}` is bookkeeping, `b_{X,Y₁} ▷ Y₂` gives `S₁(Y₁⊗X,Y₂,W)`,
the interchange `icW b_{X,Y₁} b_{Y₂,W}`, `YB'(X,Y₁,W) ▷ Y₂`, `S₁(X⊗Y₁,Y₂,W)⁻¹` (`ybRm_rebrConj'` at `(X,Y,Z) := (X,Y₁,Y₂)`),
`a•_{X,Y₁,Y₂}` is bookkeeping; finally `W ◁ R₁(X,Y₁,Y₂)⁻¹`. Stations `M₁ … M₉` free, as in `ybBlock21_rebrConj`.

Why: the brick `lcp22NB1` (M22_N1) has the bundle Yang–Baxter move `y₂` passes the crossing `(Z, y₁)` with `Z = (z₁ z₂)`, in the
Breen form `S₁(y₂,Z,y₁)⁻¹ ; YB'(y₂,Z,y₁)⁻¹ ; S₁(Z,y₂,y₁)`; its middle letter is `braidNatW' (Word.braid y₂ Z) y₁` with the bundle in
the second argument of the crossing, and G4's cell carries its refinement (two elementary `YB'` and one interchange).

PROOF (route): exactly `ybBlock21_rebrConj`'s proof (XiYangBaxter l.1527) with the `R₁` split in place of the `S₁` split:
`rw [braidNatW'_natural_rebrConj' (hexRVar₁W X Y₁ Y₂) W pre post]`, then `braidNatW'_comp_rebrConj'` on `wR₁Tgt X Y₁ Y₂ =
f₁ ⊙ (f₂ ⊙ (f₃ ⊙ (f₄ ⊙ f₅)))` four times (contexts `pre`, `pre ⊙ (f₁ ▷ W)`, `… ⊙ (f₂ ▷ W)`, `… ⊙ (f₃ ▷ W)`), `ybLm_rebrConj' Y₁ X Y₂ W
PRE' POST'`, `ybRm_rebrConj' X Y₁ Y₂ W PRE'' POST''`, `rebrConj_braidNatW'_rebr` for `f₅`, `f₃`, `f₁` (braid-free, `rfl`), then
`ext; simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]`. A hom-level companion
`ybBlock12_hom` (the twin of `ybBlock_hom`/`ybBlock21_hom`, stations merged) is welcome but not required.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open BraidedMonoidalBicategory MonoidalBicategory SyllepticMonoidalBicategory

section YbBlock12

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B] (X Y₁ Y₂ W : Obj B)
variable {a b : Obj B} (pre : Word a ((X.tensor (Y₁.tensor Y₂)).tensor W)) (post : Word (W.tensor ((Y₁.tensor Y₂).tensor X)) b)

/-- **The block Yang–Baxter `YB'(X, Y₁⊗Y₂, W)` as letters** (the twin of `ybBlock21_rebrConj`; statement frozen by the G3 worker on
`nb_beta_eq`, the route in the module docstring). -/
theorem ybBlock12_rebrConj {A M₁ M₂ M₃ M₄ M₅ M₆ M₇ M₈ M₉ C : Word a b}
    (l₁ : A.braids = (pre.comp (((Word.whiskerR (Word.braid X (Y₁.tensor Y₂)) W).comp (Word.braid ((Y₁.tensor Y₂).tensor X) W)).comp post)).braids)
    (l₂ : (pre.comp (((Word.braid (X.tensor (Y₁.tensor Y₂)) W).comp (Word.whiskerL W (Word.braid X (Y₁.tensor Y₂)))).comp post)).braids = C.braids)
    (k₁ : A.braids = (bmnF1s (Word.braid X (Y₁.tensor Y₂)) W pre post).braids) (k₁' : (bmnF1t (wR₁Tgt X Y₁ Y₂) W pre post).braids = M₁.braids)
    (k₂ : M₁.braids = (ybLmF1s Y₁ X Y₂ W (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post)).braids) (k₂' : (ybLmF1t Y₁ X Y₂ W (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post)).braids = M₂.braids)
    (k₃ : M₂.braids = (ybLmF3s Y₁ X Y₂ W (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post)).braids) (k₃' : (ybLmF3t Y₁ X Y₂ W (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post)).braids = M₃.braids)
    (k₄ : M₃.braids = (ybLmF5s Y₁ X Y₂ W (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post)).braids) (k₄' : (ybLmF5t Y₁ X Y₂ W (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post)).braids = M₄.braids)
    (k₅ : M₄.braids = (ybLmF7s Y₁ X Y₂ W (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post)).braids) (k₅' : (ybLmF7t Y₁ X Y₂ W (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post)).braids = M₅.braids)
    (k₆ : M₅.braids = (ybRmF1s X Y₁ Y₂ W (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post)).braids) (k₆' : (ybRmF1t X Y₁ Y₂ W (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post)).braids = M₆.braids)
    (k₇ : M₆.braids = (ybRmF3s X Y₁ Y₂ W (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post)).braids) (k₇' : (ybRmF3t X Y₁ Y₂ W (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post)).braids = M₇.braids)
    (k₈ : M₇.braids = (ybRmF5s X Y₁ Y₂ W (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post)).braids) (k₈' : (ybRmF5t X Y₁ Y₂ W (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post)).braids = M₈.braids)
    (k₉ : M₈.braids = (ybRmF7s X Y₁ Y₂ W (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post)).braids) (k₉' : (ybRmF7t X Y₁ Y₂ W (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post)).braids = M₉.braids)
    (k₁₀ : M₉.braids = (bmnF3s (wR₁Tgt X Y₁ Y₂) W pre post).braids) (k₁₀' : (bmnF3t (Word.braid X (Y₁.tensor Y₂)) W pre post).braids = C.braids) :
    rebrConj A C (ctxIso pre (braidNatW' (Word.braid X (Y₁.tensor Y₂)) W) post) l₁ l₂ =
      rebrConj A M₁ (ctxIso pre (trW (hexRVar₁W X Y₁ Y₂) W) ((Word.braid ((Y₁.tensor Y₂).tensor X) W).comp post)) k₁ k₁' ≪≫
      rebrConj M₁ M₂ (ctxIso ((((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)).comp (Word.whiskerR (Word.whiskerL Y₁ (Word.braid X Y₂)) W)) (hexSVar₁W Y₁ (Y₂.tensor X) W) ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post)) k₂ k₂' ≪≫
      rebrConj M₂ M₃ (ctxIso ((((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)).comp (Word.assoc Y₁ (X.tensor Y₂) W)) (tlW Y₁ (ybW' X Y₂ W)) ((ybLmPost₃ Y₁ X Y₂ W).comp ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post))) k₃ k₃' ≪≫
      rebrConj M₃ M₄ (ctxIso ((((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)).comp (ybLmPre₅ Y₁ X Y₂ W)) (icW' (Word.braid Y₁ W) (Word.braid X Y₂)) ((Word.assoc W Y₁ (Y₂.tensor X)).comp ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post))) k₄ k₄' ≪≫
      rebrConj M₄ M₅ (ctxIso (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) (hexSVar₁W Y₁ (X.tensor Y₂) W).symm ((Word.whiskerL W (Word.whiskerL Y₁ (Word.braid X Y₂))).comp ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post))) k₅ k₅' ≪≫
      rebrConj M₅ M₆ (ctxIso ((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)) (hexSVar₁W (Y₁.tensor X) Y₂ W) ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post)) k₆ k₆' ≪≫
      rebrConj M₆ M₇ (ctxIso ((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.assoc (X.tensor Y₁) Y₂ W)) (icW (Word.braid X Y₁) (Word.braid Y₂ W)) ((ybRmPost₃ X Y₁ Y₂ W).comp ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post))) k₇ k₇' ≪≫
      rebrConj M₇ M₈ (ctxIso ((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (ybRmPre₅ X Y₁ Y₂ W)) (trW (ybW' X Y₁ W) Y₂) ((Word.assoc W (Y₁.tensor X) Y₂).comp ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post))) k₈ k₈' ≪≫
      rebrConj M₈ M₉ (ctxIso (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) (hexSVar₁W (X.tensor Y₁) Y₂ W).symm ((Word.whiskerL W (Word.whiskerR (Word.braid X Y₁) Y₂)).comp ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post))) k₉ k₉' ≪≫
      rebrConj M₉ C (ctxIso (pre.comp (Word.braid (X.tensor (Y₁.tensor Y₂)) W)) (tlW W (hexRVar₁W X Y₁ Y₂).symm) post) k₁₀ k₁₀' := by
  rw [braidNatW'_natural_rebrConj' (hexRVar₁W X Y₁ Y₂) W pre post]
  rw [braidNatW'_comp_rebrConj' (Word.assocInv X Y₁ Y₂) ((Word.whiskerR (Word.braid X Y₁) Y₂).comp ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))) W pre post]
  rw [braidNatW'_comp_rebrConj' (Word.whiskerR (Word.braid X Y₁) Y₂) ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X))) W (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) post]
  rw [braidNatW'_comp_rebrConj' (Word.assoc Y₁ X Y₂) ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)) W ((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)) post]
  rw [braidNatW'_comp_rebrConj' (Word.whiskerL Y₁ (Word.braid X Y₂)) (Word.assocInv Y₁ Y₂ X) W (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) post]
  rw [ybLm_rebrConj' Y₁ X Y₂ W (((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)) ((Word.whiskerL W (Word.assocInv Y₁ Y₂ X)).comp post)]
  rw [ybRm_rebrConj' X Y₁ Y₂ W (pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)) ((Word.whiskerL W ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X)))).comp post)]
  rw [rebrConj_braidNatW'_rebr (Word.assocInv X Y₁ Y₂) rfl W (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) pre ((Word.whiskerL W ((Word.whiskerR (Word.braid X Y₁) Y₂).comp ((Word.assoc Y₁ X Y₂).comp ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X))))).comp post)]
  rw [rebrConj_braidNatW'_rebr (Word.assoc Y₁ X Y₂) rfl W (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)) ((Word.whiskerL W ((Word.whiskerL Y₁ (Word.braid X Y₂)).comp (Word.assocInv Y₁ Y₂ X))).comp post)]
  rw [rebrConj_braidNatW'_rebr (Word.assocInv Y₁ Y₂ X) rfl W (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) ((((pre.comp (Word.whiskerR (Word.assocInv X Y₁ Y₂) W)).comp (Word.whiskerR (Word.whiskerR (Word.braid X Y₁) Y₂) W)).comp (Word.whiskerR (Word.assoc Y₁ X Y₂) W)).comp (Word.whiskerR (Word.whiskerL Y₁ (Word.braid X Y₂)) W)) post]
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc, rebr_hom_trans]

end YbBlock12

end Cattrace
