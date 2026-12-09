import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidueMirror.PentagonNormalFormsRows2Mirror

/-!
# Residue (O°), region R3°, part 2B: `chiSimpMirror` under `U_s ⊗ (−)` and `rebracketPostAMirror` with the slot opened

Node `lem_three_block_openings_residue_mirror_transcription` (G2 hand lv, 2026-11-17). The mirrors of lv's `PentagonNormalFormsRows2B`
(17cbbd9f) under su's dictionary (see PentagonNormalFormsRows2Mirror): `chiSimpMirror_tensorLeft_hom` (mirror of `chiSimp_tensorRight_hom`) pushes
`chiSimpMirror v r q p t` through `tensorLeft s` with its two pentagon cells as the pushed defs `pentShiftLeftTensorLeft (r ⊗ v) q p t s` and
`pentVar₁MirrorTensorLeft v (q ⊗ r) p t s` (the reversed pentagonators as `tensorLeftIso₃₂`); `rebracketPostAMirror_hom_normal_outer` (mirror of
`rebracketPostA_hom_normal_outer`) is su's landed `rebracketPostAMirror_hom_normal` with its `U_s ⊗ (−)` slot opened by that row. Statements = the
Lean-printed normal forms (the token mirrors of the lower ones); proofs = the compositional pipeline of Rows2B. Source: Campbell–Ponto, Figure 6.14,
line 1111, read for the upper side.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section OuterRows

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **`chiSimpMirror v r q p t` under `U_s ⊗ (−)`**, normal form (mirror of `chiSimp_tensorRight_hom`; the cell of `rebracketPostAMirror` whose
reversed pentagonators R4° needs outside the slot): the definition of `chiSimpMirror` (ShadowThreeBlockRebracketUpper) pushed through `tensorLeft s`
factor by factor — the tensorator `tensorLeftComp₃`, the naturality `assocInvNat U U (a_{q,r,v})` with `tensorIdLeft` and the unit
`η^a_{t,p⊗(q⊗r),v}` inverted as `(tensorFun B).map₂ (𝟙 (𝟙 s) ×ₘ c)` atoms, and its two pentagon cells as the pushed 2-cells
`pentShiftLeftTensorLeft (r ⊗ v) q p t s` (`pentShiftLeft t p q (r ⊗ v)`, `π•` as `tensorLeftIso₃₂ … .hom`) and `pentVar₁MirrorTensorLeft v (q ⊗ r) p t s`
(`pentVar₁Mirror t p (q ⊗ r) v`, `π•⁻¹` as `tensorLeftIso₃₂ … .inv`) under their whiskerings; every tensorator pair that meets its inverse
cancelled. Proof: the pipeline of `pentVar₁Mirror_tensorLeft_hom` with `pentShiftLeft_tensorLeft_hom` / `pentVar₁Mirror_tensorLeft_hom` for the
two sub-cells. -/
theorem chiSimpMirror_tensorLeft_hom (v r q p t s : B) :
    (tensorFun B).map₂ (𝟙 (𝟙 s) ×ₘ (chiSimpMirror v r q p t).hom :
      𝟙 s ×ₘ (assoc t (p ⊗ (q ⊗ r)) v ≫ (𝟙 t ⊗ₘ (assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))) ≫ assocInv t (p ⊗ q) (r ⊗ v)) ⟶
      𝟙 s ×ₘ ((assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫ assoc (t ⊗ p) (q ⊗ r) v ≫ (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫ assocInv (t ⊗ p) q (r ⊗ v) ≫
        (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))) =
      (tensorLeftComp s (assoc t (p ⊗ q ⊗ r) v)
              ((𝟙 t ⊗ₘ assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v)) ≫ assocInv t (p ⊗ q) (r ⊗ v))).inv ≫
          (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
              (tensorLeftComp s (𝟙 t ⊗ₘ assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))
                  (assocInv t (p ⊗ q) (r ⊗ v))).inv ≫
            (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                (tensorFun B).map₂
                    (𝟙 (𝟙 s) ×ₘ (tensorLeftComp₃ t (assoc p (q ⊗ r) v) (𝟙 p ⊗ₘ assoc q r v) (assocInv p q (r ⊗ v))).inv) ▷
                  (𝟙 s ⊗ₘ assocInv t (p ⊗ q) (r ⊗ v)) ≫
              (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                  (tensorLeftComp s (𝟙 t ⊗ₘ assoc p (q ⊗ r) v)
                        ((𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) ≫ (𝟙 t ⊗ₘ assocInv p q (r ⊗ v)))).inv ▷
                    (𝟙 s ⊗ₘ assocInv t (p ⊗ q) (r ⊗ v)) ≫
                (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                    (α_ (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v)
                        (𝟙 s ⊗ₘ (𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) ≫ (𝟙 t ⊗ₘ assocInv p q (r ⊗ v)))
                        (𝟙 s ⊗ₘ assocInv t (p ⊗ q) (r ⊗ v))).hom ≫
                  (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                      (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                        (tensorLeftComp s (𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) (𝟙 t ⊗ₘ assocInv p q (r ⊗ v))).inv ▷
                          (𝟙 s ⊗ₘ assocInv t (p ⊗ q) (r ⊗ v)) ≫
                    (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                        (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                          (α_ (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assocInv p q (r ⊗ v))
                              (𝟙 s ⊗ₘ assocInv t (p ⊗ q) (r ⊗ v))).hom ≫
                      (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                          (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                            (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) ◁
                              (tensorLeftComp s (𝟙 t ⊗ₘ assocInv p q (r ⊗ v)) (assocInv t (p ⊗ q) (r ⊗ v))).hom ≫
                        (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                            (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                              (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) ◁ pentShiftLeftTensorLeft (r ⊗ v) q p t s ≫
                          (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                              (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) ◁
                                  (tensorLeftComp s (assocInv t p (q ⊗ r ⊗ v))
                                      (assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).inv ≫
                            (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                  (α_ (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) (𝟙 s ⊗ₘ assocInv t p (q ⊗ r ⊗ v))
                                      (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).inv ≫
                              (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                  (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                    (tensorLeftComp s (𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) (assocInv t p (q ⊗ r ⊗ v))).hom ▷
                                      (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                    (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                      (tensorFun B).map₂ (𝟙 (𝟙 s) ×ₘ (assocInvNat (𝟙 t) (𝟙 p) (assoc q r v)).hom) ▷
                                        (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                  (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                      (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                        (tensorLeftComp s (assocInv t p ((q ⊗ r) ⊗ v)) ((𝟙 t ⊗ₘ 𝟙 p) ⊗ₘ assoc q r v)).inv ▷
                                          (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                    (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                        (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                          (α_ (𝟙 s ⊗ₘ assocInv t p ((q ⊗ r) ⊗ v)) (𝟙 s ⊗ₘ (𝟙 t ⊗ₘ 𝟙 p) ⊗ₘ assoc q r v)
                                              (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom ≫
                                      (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                          (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                            (𝟙 s ⊗ₘ assocInv t p ((q ⊗ r) ⊗ v)) ◁
                                              (tensorFun B).map₂ (𝟙 (𝟙 s) ×ₘ (tensorIdLeft t p (assoc q r v)).hom) ▷
                                                (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                        (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                            (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                              (𝟙 s ⊗ₘ assocInv t p ((q ⊗ r) ⊗ v)) ◁
                                                (tensorLeftComp s (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)
                                                    (assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom ≫
                                          (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                              (α_ (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) (𝟙 s ⊗ₘ assocInv t p ((q ⊗ r) ⊗ v))
                                                  (𝟙 s ⊗ₘ
                                                    (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                      assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).inv ≫
                                            (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                (tensorLeftComp s (𝟙 t ⊗ₘ assoc p (q ⊗ r) v)
                                                      (assocInv t p ((q ⊗ r) ⊗ v))).hom ▷
                                                  (𝟙 s ⊗ₘ
                                                    (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                      assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                              (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                  pentVar₁MirrorTensorLeft v (q ⊗ r) p t s ▷
                                                    (𝟙 s ⊗ₘ
                                                      (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                        assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                    (tensorLeftComp s (assocInv t (p ⊗ q ⊗ r) v)
                                                          ((assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫ assoc (t ⊗ p) (q ⊗ r) v)).inv ▷
                                                      (𝟙 s ⊗ₘ
                                                        (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                          assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                  (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                      (α_ (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v)
                                                          (𝟙 s ⊗ₘ (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫ assoc (t ⊗ p) (q ⊗ r) v)
                                                          (𝟙 s ⊗ₘ
                                                            (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                              assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom ≫
                                                    (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                        (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v) ◁
                                                          (tensorLeftComp s (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)
                                                                (assoc (t ⊗ p) (q ⊗ r) v)).inv ▷
                                                            (𝟙 s ⊗ₘ
                                                              (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                      (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                          (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v) ◁
                                                            (α_ (𝟙 s ⊗ₘ assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)
                                                                (𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v)
                                                                (𝟙 s ⊗ₘ
                                                                  (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                    assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                      (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom ≫
                                                        (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                            (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v) ◁
                                                              (𝟙 s ⊗ₘ assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ◁
                                                                (tensorLeftComp s (assoc (t ⊗ p) (q ⊗ r) v)
                                                                    ((𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                      assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                        (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom ≫
                                                          (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                              (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v) ◁
                                                                (tensorLeftComp s (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)
                                                                    (assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                      (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                        assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                          (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom ≫
                                                            (α_ (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v)
                                                                  (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v)
                                                                  (𝟙 s ⊗ₘ
                                                                    (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                      assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                        (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                          assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                            (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).inv ≫
                                                              (tensorLeftComp s (assoc t (p ⊗ q ⊗ r) v)
                                                                      (assocInv t (p ⊗ q ⊗ r) v)).hom ▷
                                                                  (𝟙 s ⊗ₘ
                                                                    (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                      assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                        (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                          assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                            (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                                (tensorFun B).map₂
                                                                      (𝟙 (𝟙 s) ×ₘ (assocUnit t (p ⊗ q ⊗ r) v).inv) ▷
                                                                    (𝟙 s ⊗ₘ
                                                                      (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                        assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                          (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                            assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                              (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                                  ((tensorFun B).mapId (s, (t ⊗ p ⊗ q ⊗ r) ⊗ v)).hom ▷
                                                                      (𝟙 s ⊗ₘ
                                                                        (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                          assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                            (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                              assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                                    (λ_
                                                                        (𝟙 s ⊗ₘ
                                                                          (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                            assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                              (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                                assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                  (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom := by
  simp only [chiSimpMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  conv_lhs => simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  repeat rw [tensorLeft_map₂_id_comp]
  repeat (first
    | rw [tensorLeft_map₂_whiskerLeft_weak] | rw [tensorLeft_map₂_whiskerRight_weak]
    | rw [tensorLeft_map₂_associator] | rw [tensorLeft_map₂_associator_inv]
    | rw [tensorLeft_map₂_leftUnitor])
  rw [pentShiftLeft_tensorLeft_hom, pentVar₁Mirror_tensorLeft_hom]
  simp only [whisker_assoc, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc]
  conv_lhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  conv_lhs => simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- **`rebracketPostAMirror` in normal form, outer** (mirror of `rebracketPostA_hom_normal_outer`: su's `rebracketPostAMirror_hom_normal` with its
`U_s ⊗ (−)` slot opened by `chiSimpMirror_tensorLeft_hom`): the tensorator `tensorRightComp` inverted, the naturality `assocInvNat U U φ°` with
`tensorIdLeft`, `π•⁻¹` at `(s, t, p⊗q, r⊗v)`, and in place of `(tensorFun B).map₂ (𝟙 (𝟙 s) ×ₘ (chiSimpMirror …).hom)` the pushed cell: `tensorLeftComp₃`,
then `U_s ⊗ chiSimpMirror` in normal form with its two pentagon cells `pentShiftLeftTensorLeft (r ⊗ v) q p t s`, `pentVar₁MirrorTensorLeft v (q ⊗ r) p t s`
(reversed pentagonators as `tensorLeftIso₃₂`), then the tensorators `tensorLeftComp` / `tensorLeftComp₃` of the definition. -/
theorem rebracketPostAMirror_hom_normal_outer (v r q p t s : B) :
    (rebracketPostAMirror v r q p t s).hom =
      (tensorRightComp (assoc s (t ⊗ p) (q ⊗ r)) (𝟙 s ⊗ₘ assoc t p (q ⊗ r)) v).inv ▷
            (assoc s (t ⊗ p ⊗ q ⊗ r) v ≫
              (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ≫
                assocInv s t ((p ⊗ q ⊗ r) ⊗ v) ≫
                  (𝟙 (s ⊗ t) ⊗ₘ assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v)) ≫
                    assocInv (s ⊗ t) (p ⊗ q) (r ⊗ v)) ⊗≫
          (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v) ◁
              ((𝟙 s ⊗ₘ assoc t p (q ⊗ r)) ⊗ₘ 𝟙 v) ◁
                assoc s (t ⊗ p ⊗ q ⊗ r) v ◁
                  (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                    (assocInv s t ((p ⊗ q ⊗ r) ⊗ v) ◁
                          (tensorIdLeft s t (assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))).inv ≫
                        (assocInvNat (𝟙 s) (𝟙 t) (assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))).inv) ▷
                      assocInv (s ⊗ t) (p ⊗ q) (r ⊗ v) ⊗≫
            (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v) ◁
                ((𝟙 s ⊗ₘ assoc t p (q ⊗ r)) ⊗ₘ 𝟙 v) ◁
                  assoc s (t ⊗ p ⊗ q ⊗ r) v ◁
                    (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                      (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v)) ◁
                        (pentRev s t (p ⊗ q) (r ⊗ v)).inv ⊗≫
              (assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v) ◁
                  ((𝟙 s ⊗ₘ assoc t p (q ⊗ r)) ⊗ₘ 𝟙 v) ◁
                    assoc s (t ⊗ p ⊗ q ⊗ r) v ◁
                      ((tensorLeftComp₃ s (assoc t (p ⊗ q ⊗ r) v)
                              (𝟙 t ⊗ₘ assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))
                              (assocInv t (p ⊗ q) (r ⊗ v))).hom ≫
                          ((tensorLeftComp s (assoc t (p ⊗ q ⊗ r) v)
                                  ((𝟙 t ⊗ₘ assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v)) ≫
                                    assocInv t (p ⊗ q) (r ⊗ v))).inv ≫
                              (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                  (tensorLeftComp s (𝟙 t ⊗ₘ assoc p (q ⊗ r) v ≫ (𝟙 p ⊗ₘ assoc q r v) ≫ assocInv p q (r ⊗ v))
                                      (assocInv t (p ⊗ q) (r ⊗ v))).inv ≫
                                (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                    (tensorFun B).map₂
                                        (𝟙 (𝟙 s) ×ₘ
                                          (tensorLeftComp₃ t (assoc p (q ⊗ r) v) (𝟙 p ⊗ₘ assoc q r v)
                                              (assocInv p q (r ⊗ v))).inv) ▷
                                      (𝟙 s ⊗ₘ assocInv t (p ⊗ q) (r ⊗ v)) ≫
                                  (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                      (tensorLeftComp s (𝟙 t ⊗ₘ assoc p (q ⊗ r) v)
                                            ((𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) ≫ (𝟙 t ⊗ₘ assocInv p q (r ⊗ v)))).inv ▷
                                        (𝟙 s ⊗ₘ assocInv t (p ⊗ q) (r ⊗ v)) ≫
                                    (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                        (α_ (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v)
                                            (𝟙 s ⊗ₘ (𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) ≫ (𝟙 t ⊗ₘ assocInv p q (r ⊗ v)))
                                            (𝟙 s ⊗ₘ assocInv t (p ⊗ q) (r ⊗ v))).hom ≫
                                      (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                          (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                            (tensorLeftComp s (𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v)
                                                  (𝟙 t ⊗ₘ assocInv p q (r ⊗ v))).inv ▷
                                              (𝟙 s ⊗ₘ assocInv t (p ⊗ q) (r ⊗ v)) ≫
                                        (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                            (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                              (α_ (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assocInv p q (r ⊗ v))
                                                  (𝟙 s ⊗ₘ assocInv t (p ⊗ q) (r ⊗ v))).hom ≫
                                          (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                              (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                                (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) ◁
                                                  (tensorLeftComp s (𝟙 t ⊗ₘ assocInv p q (r ⊗ v))
                                                      (assocInv t (p ⊗ q) (r ⊗ v))).hom ≫
                                            (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                                  (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) ◁
                                                    pentShiftLeftTensorLeft (r ⊗ v) q p t s ≫
                                              (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                  (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                                    (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v) ◁
                                                      (tensorLeftComp s (assocInv t p (q ⊗ r ⊗ v))
                                                          (assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).inv ≫
                                                (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                    (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                                      (α_ (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v)
                                                          (𝟙 s ⊗ₘ assocInv t p (q ⊗ r ⊗ v))
                                                          (𝟙 s ⊗ₘ
                                                            assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).inv ≫
                                                  (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                      (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                                        (tensorLeftComp s (𝟙 t ⊗ₘ 𝟙 p ⊗ₘ assoc q r v)
                                                              (assocInv t p (q ⊗ r ⊗ v))).hom ▷
                                                          (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                    (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                        (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                                          (tensorFun B).map₂
                                                              (𝟙 (𝟙 s) ×ₘ (assocInvNat (𝟙 t) (𝟙 p) (assoc q r v)).hom) ▷
                                                            (𝟙 s ⊗ₘ
                                                              assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                      (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                          (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                                            (tensorLeftComp s (assocInv t p ((q ⊗ r) ⊗ v))
                                                                  ((𝟙 t ⊗ₘ 𝟙 p) ⊗ₘ assoc q r v)).inv ▷
                                                              (𝟙 s ⊗ₘ
                                                                assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                        (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                            (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                                              (α_ (𝟙 s ⊗ₘ assocInv t p ((q ⊗ r) ⊗ v))
                                                                  (𝟙 s ⊗ₘ (𝟙 t ⊗ₘ 𝟙 p) ⊗ₘ assoc q r v)
                                                                  (𝟙 s ⊗ₘ
                                                                    assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                      (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom ≫
                                                          (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                              (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                                                (𝟙 s ⊗ₘ assocInv t p ((q ⊗ r) ⊗ v)) ◁
                                                                  (tensorFun B).map₂
                                                                      (𝟙 (𝟙 s) ×ₘ (tensorIdLeft t p (assoc q r v)).hom) ▷
                                                                    (𝟙 s ⊗ₘ
                                                                      assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                        (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                            (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                                (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v) ◁
                                                                  (𝟙 s ⊗ₘ assocInv t p ((q ⊗ r) ⊗ v)) ◁
                                                                    (tensorLeftComp s (𝟙 (t ⊗ p) ⊗ₘ assoc q r v)
                                                                        (assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                          (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom ≫
                                                              (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                                  (α_ (𝟙 s ⊗ₘ 𝟙 t ⊗ₘ assoc p (q ⊗ r) v)
                                                                      (𝟙 s ⊗ₘ assocInv t p ((q ⊗ r) ⊗ v))
                                                                      (𝟙 s ⊗ₘ
                                                                        (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                          assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                            (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).inv ≫
                                                                (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                                    (tensorLeftComp s (𝟙 t ⊗ₘ assoc p (q ⊗ r) v)
                                                                          (assocInv t p ((q ⊗ r) ⊗ v))).hom ▷
                                                                      (𝟙 s ⊗ₘ
                                                                        (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                          assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                            (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                                  (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                                      pentVar₁MirrorTensorLeft v (q ⊗ r) p t s ▷
                                                                        (𝟙 s ⊗ₘ
                                                                          (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                            assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                              (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                                    (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                                        (tensorLeftComp s (assocInv t (p ⊗ q ⊗ r) v)
                                                                              ((assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                                assoc (t ⊗ p) (q ⊗ r) v)).inv ▷
                                                                          (𝟙 s ⊗ₘ
                                                                            (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                              assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                                      (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                                          (α_ (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v)
                                                                              (𝟙 s ⊗ₘ
                                                                                (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                                  assoc (t ⊗ p) (q ⊗ r) v)
                                                                              (𝟙 s ⊗ₘ
                                                                                (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                                  assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                    (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom ≫
                                                                        (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                                            (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v) ◁
                                                                              (tensorLeftComp s
                                                                                    (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)
                                                                                    (assoc (t ⊗ p) (q ⊗ r) v)).inv ▷
                                                                                (𝟙 s ⊗ₘ
                                                                                  (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                                    assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                      (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))) ≫
                                                                          (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                                              (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v) ◁
                                                                                (α_ (𝟙 s ⊗ₘ assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)
                                                                                    (𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v)
                                                                                    (𝟙 s ⊗ₘ
                                                                                      (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                                        assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                          (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).hom ≫
                                                                            (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                                                (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v) ◁
                                                                                  (𝟙 s ⊗ₘ assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ◁
                                                                                    (tensorLeftComp s
                                                                                        (assoc (t ⊗ p) (q ⊗ r) v)
                                                                                        ((𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                                          assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                            (assoc t p q ⊗ₘ
                                                                                              𝟙 (r ⊗ v)))).hom ≫
                                                                              (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v) ◁
                                                                                  (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v) ◁
                                                                                    (tensorLeftComp s
                                                                                        (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)
                                                                                        (assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                                          (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                                            assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                              (assoc t p q ⊗ₘ
                                                                                                𝟙 (r ⊗ v)))).hom ≫
                                                                                (α_ (𝟙 s ⊗ₘ assoc t (p ⊗ q ⊗ r) v)
                                                                                      (𝟙 s ⊗ₘ assocInv t (p ⊗ q ⊗ r) v)
                                                                                      (𝟙 s ⊗ₘ
                                                                                        (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                                          assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                                            (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                                              assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                                (assoc t p q ⊗ₘ
                                                                                                  𝟙 (r ⊗ v)))).inv ≫
                                                                                  (tensorLeftComp s (assoc t (p ⊗ q ⊗ r) v)
                                                                                          (assocInv t (p ⊗ q ⊗ r) v)).hom ▷
                                                                                      (𝟙 s ⊗ₘ
                                                                                        (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                                          assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                                            (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                                              assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                                (assoc t p q ⊗ₘ
                                                                                                  𝟙 (r ⊗ v))) ≫
                                                                                    (tensorFun B).map₂
                                                                                          (𝟙 (𝟙 s) ×ₘ
                                                                                            (assocUnit t (p ⊗ q ⊗ r)
                                                                                                v).inv) ▷
                                                                                        (𝟙 s ⊗ₘ
                                                                                          (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                                            assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                                              (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                                                assocInv (t ⊗ p) q (r ⊗ v) ≫
                                                                                                  (assoc t p q ⊗ₘ
                                                                                                    𝟙 (r ⊗ v))) ≫
                                                                                      ((tensorFun B).mapId
                                                                                              (s,
                                                                                                (t ⊗ p ⊗ q ⊗ r) ⊗ v)).hom ▷
                                                                                          (𝟙 s ⊗ₘ
                                                                                            (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                                                                                              assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                                                (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                                                                                  assocInv (t ⊗ p) q
                                                                                                      (r ⊗ v) ≫
                                                                                                    (assoc t p q ⊗ₘ
                                                                                                      𝟙 (r ⊗ v))) ≫
                                                                                        (λ_
                                                                                            (𝟙 s ⊗ₘ
                                                                                              (assocInv t p (q ⊗ r) ⊗ₘ
                                                                                                  𝟙 v) ≫
                                                                                                assoc (t ⊗ p) (q ⊗ r) v ≫
                                                                                                  (𝟙 (t ⊗ p) ⊗ₘ
                                                                                                      assoc q r v) ≫
                                                                                                    assocInv (t ⊗ p) q
                                                                                                        (r ⊗ v) ≫
                                                                                                      (assoc t p q ⊗ₘ
                                                                                                        𝟙 (r ⊗ v)))).hom) ≫
                            (tensorLeftComp s (assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v)
                                  (assoc (t ⊗ p) (q ⊗ r) v ≫
                                    (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                      assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).inv ≫
                              (𝟙 s ⊗ₘ assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ◁
                                ((tensorLeftComp s (assoc (t ⊗ p) (q ⊗ r) v)
                                      ((𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                                        assocInv (t ⊗ p) q (r ⊗ v) ≫ (assoc t p q ⊗ₘ 𝟙 (r ⊗ v)))).inv ≫
                                  (𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v) ◁
                                    (tensorLeftComp₃ s (𝟙 (t ⊗ p) ⊗ₘ assoc q r v) (assocInv (t ⊗ p) q (r ⊗ v))
                                        (assoc t p q ⊗ₘ 𝟙 (r ⊗ v))).inv)) ▷
                        (assocInv s (t ⊗ p ⊗ q) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))) ⊗≫
                𝟙
                  ((assoc s (t ⊗ p) (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                    ((𝟙 s ⊗ₘ assoc t p (q ⊗ r)) ⊗ₘ 𝟙 v) ≫
                      assoc s (t ⊗ p ⊗ q ⊗ r) v ≫
                        (𝟙 s ⊗ₘ assocInv t p (q ⊗ r) ⊗ₘ 𝟙 v) ≫
                          (𝟙 s ⊗ₘ assoc (t ⊗ p) (q ⊗ r) v) ≫
                            (𝟙 s ⊗ₘ 𝟙 (t ⊗ p) ⊗ₘ assoc q r v) ≫
                              (𝟙 s ⊗ₘ assocInv (t ⊗ p) q (r ⊗ v)) ≫
                                (𝟙 s ⊗ₘ assoc t p q ⊗ₘ 𝟙 (r ⊗ v)) ≫
                                  assocInv s (t ⊗ p ⊗ q) (r ⊗ v) ≫ (assocInv s t (p ⊗ q) ⊗ₘ 𝟙 (r ⊗ v))) := by
  rw [rebracketPostAMirror_hom_normal, ← chiSimpMirror_hom_normal, chiSimpMirror_tensorLeft_hom]

end OuterRows

end Cattrace.MonoidalBicategory
