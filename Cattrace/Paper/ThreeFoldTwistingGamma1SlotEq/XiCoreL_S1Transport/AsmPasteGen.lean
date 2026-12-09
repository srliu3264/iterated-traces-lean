import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Paste
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1UnitSide.Skel

/-! # `XiCoreL_S1Transport.AsmPasteGen`: pasting six letter skeletons, and the `comp` clauses on a six-fold composite

Support for (T) `xcLS1_transport` (G1 worker, 2026-10-30, after G3 worker a450e's unlanded draft `Assembly2.lean` of 2026-10-27; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmPasteGen`; no `sorry`; prefix `xcLS1_t`). Generic, on abstract data:
`xcLS1_t_skel_paste6` (the right-nested `squarePaste` of six consecutive letter skeletons is the skeleton of the composite letter,
`Paste.xcLS1_t_skel_paste` five times); the `comp` clauses of `Word.transport`, `Word.eraseNat`, `Word.erase` on a right-nested six-fold
composite (`xcLS1_t_*_comp6`); and the `rebr` calculus of the pasted bookkeeping: `squarePaste` of two bookkeeping cells is the bookkeeping
cell of the pasted composites (`XiCoreL_S1UnitSide.Skel.xcLS1_u_sp_rebr`, landed), a right whiskering of a bookkeeping cell followed by a
left whiskering of another is the bookkeeping cell of the composites (`xcLS1_t_rebr_wrwl'`; `rebr_compR`, `rebr_compL`, `rebr_trans`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- **Six letter skeletons pasted** (`xcLS1_t_skel_paste` five times, on abstract data): the right-nested staircase of six consecutive
letter skeletons is the skeleton of the composite letter. -/
theorem xcLS1_t_skel_paste6 {X0 X'0 H0 Y0 X1 X'1 H1 Y1 X2 X'2 H2 Y2 X3 X'3 H3 Y3 X4 X'4 H4 Y4 X5 X'5 H5 Y5 X6 X'6 H6 Y6 : B}
    {c1 : X0 ⟶ X1}
    {c2 : X1 ⟶ X2}
    {c3 : X2 ⟶ X3}
    {c4 : X3 ⟶ X4}
    {c5 : X4 ⟶ X5}
    {c6 : X5 ⟶ X6}
    {AIn0 : X0 ⟶ X'0}
    {AIn1 : X1 ⟶ X'1}
    {AIn2 : X2 ⟶ X'2}
    {AIn3 : X3 ⟶ X'3}
    {AIn4 : X4 ⟶ X'4}
    {AIn5 : X5 ⟶ X'5}
    {AIn6 : X6 ⟶ X'6}
    {tσ1 : X'0 ⟶ X'1}
    {tσ2 : X'1 ⟶ X'2}
    {tσ3 : X'2 ⟶ X'3}
    {tσ4 : X'3 ⟶ X'4}
    {tσ5 : X'4 ⟶ X'5}
    {tσ6 : X'5 ⟶ X'6}
    {h0a : X'0 ⟶ H0} {h0b : H0 ⟶ Y0}
    {h1a : X'1 ⟶ H1} {h1b : H1 ⟶ Y1}
    {h2a : X'2 ⟶ H2} {h2b : H2 ⟶ Y2}
    {h3a : X'3 ⟶ H3} {h3b : H3 ⟶ Y3}
    {h4a : X'4 ⟶ H4} {h4b : H4 ⟶ Y4}
    {h5a : X'5 ⟶ H5} {h5b : H5 ⟶ Y5}
    {h6a : X'6 ⟶ H6} {h6b : H6 ⟶ Y6}
    {tI1 : H0 ⟶ H1} {tE1 : Y0 ⟶ Y1} {c'1 : Y0 ⟶ Y1}
    {tI2 : H1 ⟶ H2} {tE2 : Y1 ⟶ Y2} {c'2 : Y1 ⟶ Y2}
    {tI3 : H2 ⟶ H3} {tE3 : Y2 ⟶ Y3} {c'3 : Y2 ⟶ Y3}
    {tI4 : H3 ⟶ H4} {tE4 : Y3 ⟶ Y4} {c'4 : Y3 ⟶ Y4}
    {tI5 : H4 ⟶ H5} {tE5 : Y4 ⟶ Y5} {c'5 : Y4 ⟶ Y5}
    {tI6 : H5 ⟶ H6} {tE6 : Y5 ⟶ Y6} {c'6 : Y5 ⟶ Y6}
    {S0 : X'0 ⟶ Y0} {C0 : X0 ⟶ Y0}
    {S1 : X'1 ⟶ Y1} {C1 : X1 ⟶ Y1}
    {S2 : X'2 ⟶ Y2} {C2 : X2 ⟶ Y2}
    {S3 : X'3 ⟶ Y3} {C3 : X3 ⟶ Y3}
    {S4 : X'4 ⟶ Y4} {C4 : X4 ⟶ Y4}
    {S5 : X'5 ⟶ Y5} {C5 : X5 ⟶ Y5}
    {S6 : X'6 ⟶ Y6} {C6 : X6 ⟶ Y6}
    {r1 : c1 ≫ AIn1 ≅ AIn0 ≫ tσ1}
    {r2 : c2 ≫ AIn2 ≅ AIn1 ≫ tσ2}
    {r3 : c3 ≫ AIn3 ≅ AIn2 ≫ tσ3}
    {r4 : c4 ≫ AIn4 ≅ AIn3 ≫ tσ4}
    {r5 : c5 ≫ AIn5 ≅ AIn4 ≫ tσ5}
    {r6 : c6 ≫ AIn6 ≅ AIn5 ≫ tσ6}
    {σ0 : h0a ≫ h0b ≅ S0}
    {σ1 : h1a ≫ h1b ≅ S1}
    {σ2 : h2a ≫ h2b ≅ S2}
    {σ3 : h3a ≫ h3b ≅ S3}
    {σ4 : h4a ≫ h4b ≅ S4}
    {σ5 : h5a ≫ h5b ≅ S5}
    {σ6 : h6a ≫ h6b ≅ S6}
    {𝕋1 : h0a ≫ tI1 ≅ tσ1 ≫ h1a} {𝔼1 : h0b ≫ tE1 ≅ tI1 ≫ h1b} {rE1 : tE1 ≅ c'1}
    {𝕋2 : h1a ≫ tI2 ≅ tσ2 ≫ h2a} {𝔼2 : h1b ≫ tE2 ≅ tI2 ≫ h2b} {rE2 : tE2 ≅ c'2}
    {𝕋3 : h2a ≫ tI3 ≅ tσ3 ≫ h3a} {𝔼3 : h2b ≫ tE3 ≅ tI3 ≫ h3b} {rE3 : tE3 ≅ c'3}
    {𝕋4 : h3a ≫ tI4 ≅ tσ4 ≫ h4a} {𝔼4 : h3b ≫ tE4 ≅ tI4 ≫ h4b} {rE4 : tE4 ≅ c'4}
    {𝕋5 : h4a ≫ tI5 ≅ tσ5 ≫ h5a} {𝔼5 : h4b ≫ tE5 ≅ tI5 ≫ h5b} {rE5 : tE5 ≅ c'5}
    {𝕋6 : h5a ≫ tI6 ≅ tσ6 ≫ h6a} {𝔼6 : h5b ≫ tE6 ≅ tI6 ≫ h6b} {rE6 : tE6 ≅ c'6}
    {M0 : AIn0 ≫ S0 ≅ C0}
    {M1 : AIn1 ≫ S1 ≅ C1}
    {M2 : AIn2 ≫ S2 ≅ C2}
    {M3 : AIn3 ≫ S3 ≅ C3}
    {M4 : AIn4 ≫ S4 ≅ C4}
    {M5 : AIn5 ≫ S5 ≅ C5}
    {M6 : AIn6 ≫ S6 ≅ C6} :
    squarePaste (xcLS1_tlift_skel c1 AIn1 S1 M1 AIn0 tσ1 r1 h1a h1b σ1 h0a h0b tI1 tE1 𝕋1 𝔼1 S0 σ0 c'1 rE1 M0)
        (squarePaste (xcLS1_tlift_skel c2 AIn2 S2 M2 AIn1 tσ2 r2 h2a h2b σ2 h1a h1b tI2 tE2 𝕋2 𝔼2 S1 σ1 c'2 rE2 M1)
          (squarePaste (xcLS1_tlift_skel c3 AIn3 S3 M3 AIn2 tσ3 r3 h3a h3b σ3 h2a h2b tI3 tE3 𝕋3 𝔼3 S2 σ2 c'3 rE3 M2)
            (squarePaste (xcLS1_tlift_skel c4 AIn4 S4 M4 AIn3 tσ4 r4 h4a h4b σ4 h3a h3b tI4 tE4 𝕋4 𝔼4 S3 σ3 c'4 rE4 M3)
              (squarePaste (xcLS1_tlift_skel c5 AIn5 S5 M5 AIn4 tσ5 r5 h5a h5b σ5 h4a h4b tI5 tE5 𝕋5 𝔼5 S4 σ4 c'5 rE5 M4) (xcLS1_tlift_skel c6 AIn6 S6 M6 AIn5 tσ6 r6 h6a h6b σ6 h5a h5b tI6 tE6 𝕋6 𝔼6 S5 σ5 c'6 rE6 M5))))) =
      xcLS1_tlift_skel (c1 ≫ (c2 ≫ (c3 ≫ (c4 ≫ (c5 ≫ c6))))) AIn6 S6 M6 AIn0 (tσ1 ≫ (tσ2 ≫ (tσ3 ≫ (tσ4 ≫ (tσ5 ≫ tσ6))))) (squarePaste r1 (squarePaste r2 (squarePaste r3 (squarePaste r4 (squarePaste r5 (r6)))))) h6a h6b σ6 h0a h0b (tI1 ≫ (tI2 ≫ (tI3 ≫ (tI4 ≫ (tI5 ≫ tI6))))) (tE1 ≫ (tE2 ≫ (tE3 ≫ (tE4 ≫ (tE5 ≫ tE6)))))
        (compNat 𝕋1 (compNat 𝕋2 (compNat 𝕋3 (compNat 𝕋4 (compNat 𝕋5 (𝕋6)))))) (compNat 𝔼1 (compNat 𝔼2 (compNat 𝔼3 (compNat 𝔼4 (compNat 𝔼5 (𝔼6)))))) S0 σ0 (c'1 ≫ (c'2 ≫ (c'3 ≫ (c'4 ≫ (c'5 ≫ c'6))))) (whiskerRightIso rE1 (tE2 ≫ (tE3 ≫ (tE4 ≫ (tE5 ≫ tE6)))) ≪≫ whiskerLeftIso c'1 (whiskerRightIso rE2 (tE3 ≫ (tE4 ≫ (tE5 ≫ tE6))) ≪≫ whiskerLeftIso c'2 (whiskerRightIso rE3 (tE4 ≫ (tE5 ≫ tE6)) ≪≫ whiskerLeftIso c'3 (whiskerRightIso rE4 (tE5 ≫ tE6) ≪≫ whiskerLeftIso c'4 (whiskerRightIso rE5 (tE6) ≪≫ whiskerLeftIso c'5 (rE6)))))) M0 := by
  rw [xcLS1_t_skel_paste, xcLS1_t_skel_paste, xcLS1_t_skel_paste, xcLS1_t_skel_paste, xcLS1_t_skel_paste]

end Generic

section Words

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The transport of a right-nested six-fold composite is the `compNat` nest of the transports (the `comp` clause of `Word.transport`,
on abstract words: no evaluation of the letters). -/
theorem xcLS1_t_transport_comp6 {X X' : B} (f : X ⟶ X') {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Obj (Option B)} (f₁ : Word s₀ s₁) (f₂ : Word s₁ s₂)
    (f₃ : Word s₂ s₃) (f₄ : Word s₃ s₄) (f₅ : Word s₄ s₅) (f₆ : Word s₅ s₆) :
    Word.transport f (f₁.comp (f₂.comp (f₃.comp (f₄.comp (f₅.comp f₆))))) =
      compNat (Word.transport f f₁) (compNat (Word.transport f f₂) (compNat (Word.transport f f₃) (compNat (Word.transport f f₄)
        (compNat (Word.transport f f₅) (Word.transport f f₆))))) := by
  simp only [Word.transport, compNat, Word.fill, Word.eval]

/-- The unit removal of a right-nested six-fold composite is the `compNat` nest of the unit removals (the `comp` clause of `Word.eraseNat`). -/
theorem xcLS1_t_eraseNat_comp6 {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Obj (Option B)} (f₁ : Word s₀ s₁) (f₂ : Word s₁ s₂) (f₃ : Word s₂ s₃) (f₄ : Word s₃ s₄)
    (f₅ : Word s₄ s₅) (f₆ : Word s₅ s₆) (hp : (f₁.comp (f₂.comp (f₃.comp (f₄.comp (f₅.comp f₆))))).Proper) (h : s₀.holes ≤ 1)
    (p₁ : f₁.Proper) (p₂ : f₂.Proper) (p₃ : f₃.Proper) (p₄ : f₄.Proper) (p₅ : f₅.Proper) (p₆ : f₆.Proper) (h₁ : s₁.holes ≤ 1)
    (h₂ : s₂.holes ≤ 1) (h₃ : s₃.holes ≤ 1) (h₄ : s₄.holes ≤ 1) (h₅ : s₅.holes ≤ 1) :
    Word.eraseNat (f₁.comp (f₂.comp (f₃.comp (f₄.comp (f₅.comp f₆))))) hp h =
      compNat (Word.eraseNat f₁ p₁ h) (compNat (Word.eraseNat f₂ p₂ h₁) (compNat (Word.eraseNat f₃ p₃ h₂) (compNat (Word.eraseNat f₄ p₄ h₃)
        (compNat (Word.eraseNat f₅ p₅ h₄) (Word.eraseNat f₆ p₆ h₅))))) := by
  simp only [Word.eraseNat]
  rfl

/-- The erased right-nested six-fold composite is the composite of the erased letters (the `comp` clause of `Word.erase`). -/
theorem xcLS1_t_erase_comp6 {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Obj (Option B)} (f₁ : Word s₀ s₁) (f₂ : Word s₁ s₂) (f₃ : Word s₂ s₃) (f₄ : Word s₃ s₄)
    (f₅ : Word s₄ s₅) (f₆ : Word s₅ s₆) (hp : (f₁.comp (f₂.comp (f₃.comp (f₄.comp (f₅.comp f₆))))).Proper) (h : s₀.holes ≤ 1)
    (p₁ : f₁.Proper) (p₂ : f₂.Proper) (p₃ : f₃.Proper) (p₄ : f₄.Proper) (p₅ : f₅.Proper) (p₆ : f₆.Proper) (h₁ : s₁.holes ≤ 1)
    (h₂ : s₂.holes ≤ 1) (h₃ : s₃.holes ≤ 1) (h₄ : s₄.holes ≤ 1) (h₅ : s₅.holes ≤ 1) :
    Word.erase (f₁.comp (f₂.comp (f₃.comp (f₄.comp (f₅.comp f₆))))) hp h =
      (f₁.erase p₁ h).comp ((f₂.erase p₂ h₁).comp ((f₃.erase p₃ h₂).comp ((f₄.erase p₄ h₃).comp ((f₅.erase p₅ h₄).comp (f₆.erase p₆ h₅))))) := by
  simp only [Word.erase]

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The braids of composed fired letters. -/
theorem xcLS1_t_br_wrwl {s t r : Obj B} {a b : Word s t} {c d : Word t r} (h₁ : a.braids = b.braids) (h₂ : c.braids = d.braids) :
    (a.comp c).braids = (b.comp d).braids := by
  simp only [Word.braids, Word.braidsAux] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- A right whiskering of a bookkeeping cell followed by a left whiskering of another is the bookkeeping cell of the composites
(`rebr_compR`, `rebr_compL`, `rebr_trans`). -/
theorem xcLS1_t_rebr_wrwl' {s t r : Obj B} (a b : Word s t) (c d : Word t r) (h₁ : a.braids = b.braids) (h₂ : c.braids = d.braids) :
    whiskerRightIso (rebr a b h₁) c.eval ≪≫ whiskerLeftIso b.eval (rebr c d h₂) = rebr (a.comp c) (b.comp d) (xcLS1_t_br_wrwl h₁ h₂) := by
  rw [← rebr_compR a b c h₁ (xcLS1_t_br_wrwl h₁ rfl), ← rebr_compL b c d h₂ (xcLS1_t_br_wrwl rfl h₂)]
  erw [rebr_trans]

end Words

end TwoDualizableData

end Cattrace
