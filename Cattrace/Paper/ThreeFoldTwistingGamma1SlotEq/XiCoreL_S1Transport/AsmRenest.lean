import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Paste

/-! # `XiCoreL_S1Transport.AsmRenest`: re-nesting a six-fold pasting

Support for (T) `xcLS1_transport` (G1 worker, 2026-10-30, after G3 worker a450e's unlanded draft `Renest.lean` of 2026-10-27; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.AsmRenest`; no `sorry`; prefix `xcLS1_t`). Pure coherence on abstract
data: the left-nested `compNat` of six squares is the right-nested one conjugated by the associator composite `xcLS1_t_assocL6`
(`xcLS1_t_compNat_renest6`); the `squarePaste` of two left-nested nests is the `squarePaste` of the right-nested nests between the associator
composites of the lower edges (`xcLS1_t_sp_renest6`, the shape of the reshaping `hSP` of `XiCoreL_S1UnitSide.Skel.xcLS1_u_skel_assemble`).
On words the associator composite is the bookkeeping cell of the re-nesting (`xcLS1_t_assocL6_rebr`, `Cell.compAssoc` four times). The
`comp` clauses of `Word.transport`, `Word.eraseNat`, `Word.erase` on a left-nested six-fold composite (`xcLS1_t_*_comp6L`) and the
re-typing of a left-nested `compNat` nest across equal lower edges (`xcLS1_t_compNat6L_heq`) complete the kit. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

section Assoc

variable {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : B}

/-- The associator composite from the left-nested to the right-nested six-fold composite (four associators). -/
abbrev xcLS1_t_assocL6 (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ X₂) (f₃ : X₂ ⟶ X₃) (f₄ : X₃ ⟶ X₄) (f₅ : X₄ ⟶ X₅) (f₆ : X₅ ⟶ X₆) :
    ((((f₁ ≫ f₂) ≫ f₃) ≫ f₄) ≫ f₅) ≫ f₆ ≅ f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆)))) :=
  α_ (((f₁ ≫ f₂) ≫ f₃) ≫ f₄) f₅ f₆ ≪≫ α_ ((f₁ ≫ f₂) ≫ f₃) f₄ (f₅ ≫ f₆) ≪≫ α_ (f₁ ≫ f₂) f₃ (f₄ ≫ (f₅ ≫ f₆)) ≪≫
    α_ f₁ f₂ (f₃ ≫ (f₄ ≫ (f₅ ≫ f₆)))

variable {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B}

/-- The left-nested `compNat` of six squares is the right-nested one conjugated by the associator composites of the upper and lower edges. -/
theorem xcLS1_t_compNat_renest6 {x : X₀ ⟶ Y₀} {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ : X₀ ⟶ X₁} {t₂ : X₁ ⟶ X₂} {t₃ : X₂ ⟶ X₃} {t₄ : X₃ ⟶ X₄} {t₅ : X₄ ⟶ X₅} {t₆ : X₅ ⟶ X₆} {y₁ : X₁ ⟶ Y₁} {y₂ : X₂ ⟶ Y₂} {y₃ : X₃ ⟶ Y₃}
    {y₄ : X₄ ⟶ Y₄} {y₅ : X₅ ⟶ Y₅} {y : X₆ ⟶ Y₆} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y₂) (n₃ : y₂ ≫ s₃ ≅ t₃ ≫ y₃)
    (n₄ : y₃ ≫ s₄ ≅ t₄ ≫ y₄) (n₅ : y₄ ≫ s₅ ≅ t₅ ≫ y₅) (n₆ : y₅ ≫ s₆ ≅ t₆ ≫ y) :
    compNat (compNat (compNat (compNat (compNat n₁ n₂) n₃) n₄) n₅) n₆ =
      whiskerLeftIso x (xcLS1_t_assocL6 s₁ s₂ s₃ s₄ s₅ s₆) ≪≫ compNat n₁ (compNat n₂ (compNat n₃ (compNat n₄ (compNat n₅ n₆)))) ≪≫
        whiskerRightIso (xcLS1_t_assocL6 t₁ t₂ t₃ t₄ t₅ t₆).symm y := by
  ext
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Assoc

section SP

variable {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''}

/-- `xcLS1_t_sp_cancel` with the iso direct in the first square and inverted in the second. -/
theorem xcLS1_t_sp_cancel' {w₀' : X' ⟶ Y'} (e : w₀' ≅ w') (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerLeftIso a e ≪≫ σ) (τ ≪≫ whiskerRightIso e.symm b') = squarePaste σ τ := by
  have := xcLS1_t_sp_cancel e.symm σ τ
  rwa [Iso.symm_symm_eq] at this

end SP

section Renest

variable {X₀ X₁ X₂ X₃ X₄ X₅ X₆ H₀ H₁ H₂ H₃ H₄ H₅ H₆ Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B}

/-- **Re-nesting the pasting**: the `squarePaste` of the left-nested transport and erase nests is the `squarePaste` of the right-nested
nests between the associator composite of the erased letters (in front) and that of the ten-strand letters (behind) — the shape of the
reshaping `hSP` of `xcLS1_t_skel_assemble'`. -/
theorem xcLS1_t_sp_renest6 {tσ₁ : X₀ ⟶ X₁} {tσ₂ : X₁ ⟶ X₂} {tσ₃ : X₂ ⟶ X₃} {tσ₄ : X₃ ⟶ X₄} {tσ₅ : X₄ ⟶ X₅} {tσ₆ : X₅ ⟶ X₆}
    {h0a : X₀ ⟶ H₀} {h1a : X₁ ⟶ H₁} {h2a : X₂ ⟶ H₂} {h3a : X₃ ⟶ H₃} {h4a : X₄ ⟶ H₄} {h5a : X₅ ⟶ H₅} {h6a : X₆ ⟶ H₆}
    {h0b : H₀ ⟶ Y₀} {h1b : H₁ ⟶ Y₁} {h2b : H₂ ⟶ Y₂} {h3b : H₃ ⟶ Y₃} {h4b : H₄ ⟶ Y₄} {h5b : H₅ ⟶ Y₅} {h6b : H₆ ⟶ Y₆}
    {tI₁ : H₀ ⟶ H₁} {tI₂ : H₁ ⟶ H₂} {tI₃ : H₂ ⟶ H₃} {tI₄ : H₃ ⟶ H₄} {tI₅ : H₄ ⟶ H₅} {tI₆ : H₅ ⟶ H₆}
    {tE₁ : Y₀ ⟶ Y₁} {tE₂ : Y₁ ⟶ Y₂} {tE₃ : Y₂ ⟶ Y₃} {tE₄ : Y₃ ⟶ Y₄} {tE₅ : Y₄ ⟶ Y₅} {tE₆ : Y₅ ⟶ Y₆}
    (𝕋₁ : h0a ≫ tI₁ ≅ tσ₁ ≫ h1a) (𝕋₂ : h1a ≫ tI₂ ≅ tσ₂ ≫ h2a) (𝕋₃ : h2a ≫ tI₃ ≅ tσ₃ ≫ h3a) (𝕋₄ : h3a ≫ tI₄ ≅ tσ₄ ≫ h4a)
    (𝕋₅ : h4a ≫ tI₅ ≅ tσ₅ ≫ h5a) (𝕋₆ : h5a ≫ tI₆ ≅ tσ₆ ≫ h6a)
    (𝔼₁ : h0b ≫ tE₁ ≅ tI₁ ≫ h1b) (𝔼₂ : h1b ≫ tE₂ ≅ tI₂ ≫ h2b) (𝔼₃ : h2b ≫ tE₃ ≅ tI₃ ≫ h3b) (𝔼₄ : h3b ≫ tE₄ ≅ tI₄ ≫ h4b)
    (𝔼₅ : h4b ≫ tE₅ ≅ tI₅ ≫ h5b) (𝔼₆ : h5b ≫ tE₆ ≅ tI₆ ≫ h6b) :
    squarePaste (compNat (compNat (compNat (compNat (compNat 𝕋₁ 𝕋₂) 𝕋₃) 𝕋₄) 𝕋₅) 𝕋₆)
        (compNat (compNat (compNat (compNat (compNat 𝔼₁ 𝔼₂) 𝔼₃) 𝔼₄) 𝔼₅) 𝔼₆) =
      whiskerLeftIso (h0a ≫ h0b) (xcLS1_t_assocL6 tE₁ tE₂ tE₃ tE₄ tE₅ tE₆) ≪≫
        squarePaste (compNat 𝕋₁ (compNat 𝕋₂ (compNat 𝕋₃ (compNat 𝕋₄ (compNat 𝕋₅ 𝕋₆)))))
          (compNat 𝔼₁ (compNat 𝔼₂ (compNat 𝔼₃ (compNat 𝔼₄ (compNat 𝔼₅ 𝔼₆))))) ≪≫
        whiskerRightIso (xcLS1_t_assocL6 tσ₁ tσ₂ tσ₃ tσ₄ tσ₅ tσ₆).symm (h6a ≫ h6b) := by
  rw [xcLS1_t_compNat_renest6, xcLS1_t_compNat_renest6]
  simp only [← Iso.trans_assoc]
  rw [xcLS1_t_sp_pullR, xcLS1_t_sp_cancel', xcLS1_t_sp_pullL]

end Renest

section HEq

variable {X₀ X₁ X₂ X₃ X₄ X₅ X₆ Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : B}

/-- Re-typing the lower edges of a left-nested `compNat` nest: squares equal as terms (`HEq`) with lower edges equal as 1-cells give
`HEq` nests (used with `rfl` proofs at the `fill` boundary of each letter, where it is cheap). -/
theorem xcLS1_t_compNat6L_heq {x : X₀ ⟶ Y₀} {s₁ : Y₀ ⟶ Y₁} {s₂ : Y₁ ⟶ Y₂} {s₃ : Y₂ ⟶ Y₃} {s₄ : Y₃ ⟶ Y₄} {s₅ : Y₄ ⟶ Y₅} {s₆ : Y₅ ⟶ Y₆}
    {t₁ t₁' : X₀ ⟶ X₁} {t₂ t₂' : X₁ ⟶ X₂} {t₃ t₃' : X₂ ⟶ X₃} {t₄ t₄' : X₃ ⟶ X₄} {t₅ t₅' : X₄ ⟶ X₅} {t₆ t₆' : X₅ ⟶ X₆}
    {y₁ : X₁ ⟶ Y₁} {y₂ : X₂ ⟶ Y₂} {y₃ : X₃ ⟶ Y₃} {y₄ : X₄ ⟶ Y₄} {y₅ : X₅ ⟶ Y₅} {y : X₆ ⟶ Y₆}
    (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y₂) (n₃ : y₂ ≫ s₃ ≅ t₃ ≫ y₃) (n₄ : y₃ ≫ s₄ ≅ t₄ ≫ y₄) (n₅ : y₄ ≫ s₅ ≅ t₅ ≫ y₅)
    (n₆ : y₅ ≫ s₆ ≅ t₆ ≫ y)
    (m₁ : x ≫ s₁ ≅ t₁' ≫ y₁) (m₂ : y₁ ≫ s₂ ≅ t₂' ≫ y₂) (m₃ : y₂ ≫ s₃ ≅ t₃' ≫ y₃) (m₄ : y₃ ≫ s₄ ≅ t₄' ≫ y₄) (m₅ : y₄ ≫ s₅ ≅ t₅' ≫ y₅)
    (m₆ : y₅ ≫ s₆ ≅ t₆' ≫ y)
    (h₁ : t₁ = t₁') (h₂ : t₂ = t₂') (h₃ : t₃ = t₃') (h₄ : t₄ = t₄') (h₅ : t₅ = t₅') (h₆ : t₆ = t₆')
    (e₁ : HEq n₁ m₁) (e₂ : HEq n₂ m₂) (e₃ : HEq n₃ m₃) (e₄ : HEq n₄ m₄) (e₅ : HEq n₅ m₅) (e₆ : HEq n₆ m₆) :
    HEq (compNat (compNat (compNat (compNat (compNat n₁ n₂) n₃) n₄) n₅) n₆)
      (compNat (compNat (compNat (compNat (compNat m₁ m₂) m₃) m₄) m₅) m₆) := by
  subst h₁ h₂ h₃ h₄ h₅ h₆
  cases e₁; cases e₂; cases e₃; cases e₄; cases e₅; cases e₆
  rfl

end HEq

section Words

variable [SymmetricMonoidalBicategory B]

/-- On words, the associator composite of the re-nesting is the bookkeeping cell (`Cell.compAssoc` four times). -/
theorem xcLS1_t_assocL6_rebr {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Obj B} (u₁ : Word s₀ s₁) (u₂ : Word s₁ s₂) (u₃ : Word s₂ s₃) (u₄ : Word s₃ s₄)
    (u₅ : Word s₄ s₅) (u₆ : Word s₅ s₆) (h : ((((((u₁.comp u₂).comp u₃).comp u₄).comp u₅).comp u₆)).braids =
      (u₁.comp (u₂.comp (u₃.comp (u₄.comp (u₅.comp u₆))))).braids) :
    xcLS1_t_assocL6 u₁.eval u₂.eval u₃.eval u₄.eval u₅.eval u₆.eval =
      rebr (((((u₁.comp u₂).comp u₃).comp u₄).comp u₅).comp u₆) (u₁.comp (u₂.comp (u₃.comp (u₄.comp (u₅.comp u₆))))) h := by
  have e₁ : α_ (((u₁.eval ≫ u₂.eval) ≫ u₃.eval) ≫ u₄.eval) u₅.eval u₆.eval =
      rebr (((((u₁.comp u₂).comp u₃).comp u₄).comp u₅).comp u₆) ((((u₁.comp u₂).comp u₃).comp u₄).comp (u₅.comp u₆))
        (by simp only [Word.braids, Word.braidsAux, List.append_assoc]) :=
    (rebr_eq_cell (Cell.compAssoc (((u₁.comp u₂).comp u₃).comp u₄) u₅ u₆) _).symm
  have e₂ : α_ ((u₁.eval ≫ u₂.eval) ≫ u₃.eval) u₄.eval (u₅.eval ≫ u₆.eval) =
      rebr ((((u₁.comp u₂).comp u₃).comp u₄).comp (u₅.comp u₆)) (((u₁.comp u₂).comp u₃).comp (u₄.comp (u₅.comp u₆)))
        (by simp only [Word.braids, Word.braidsAux, List.append_assoc]) :=
    (rebr_eq_cell (Cell.compAssoc ((u₁.comp u₂).comp u₃) u₄ (u₅.comp u₆)) _).symm
  have e₃ : α_ (u₁.eval ≫ u₂.eval) u₃.eval (u₄.eval ≫ u₅.eval ≫ u₆.eval) =
      rebr (((u₁.comp u₂).comp u₃).comp (u₄.comp (u₅.comp u₆))) ((u₁.comp u₂).comp (u₃.comp (u₄.comp (u₅.comp u₆))))
        (by simp only [Word.braids, Word.braidsAux, List.append_assoc]) :=
    (rebr_eq_cell (Cell.compAssoc (u₁.comp u₂) u₃ (u₄.comp (u₅.comp u₆))) _).symm
  have e₄ : α_ u₁.eval u₂.eval (u₃.eval ≫ u₄.eval ≫ u₅.eval ≫ u₆.eval) =
      rebr ((u₁.comp u₂).comp (u₃.comp (u₄.comp (u₅.comp u₆)))) (u₁.comp (u₂.comp (u₃.comp (u₄.comp (u₅.comp u₆)))))
        (by simp only [Word.braids, Word.braidsAux, List.append_assoc]) :=
    (rebr_eq_cell (Cell.compAssoc u₁ u₂ (u₃.comp (u₄.comp (u₅.comp u₆)))) _).symm
  unfold xcLS1_t_assocL6
  rw [e₁, e₂, e₃, e₄]
  erw [rebr_trans, rebr_trans, rebr_trans]

/-- The `comp` clause of `Word.transport` on a left-nested six-fold composite. -/
theorem xcLS1_t_transport_comp6L {X X' : B} (f : X ⟶ X') {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Obj (Option B)} (f₁ : Word s₀ s₁) (f₂ : Word s₁ s₂)
    (f₃ : Word s₂ s₃) (f₄ : Word s₃ s₄) (f₅ : Word s₄ s₅) (f₆ : Word s₅ s₆) :
    Word.transport f (((((f₁.comp f₂).comp f₃).comp f₄).comp f₅).comp f₆) =
      compNat (compNat (compNat (compNat (compNat (Word.transport f f₁) (Word.transport f f₂)) (Word.transport f f₃)) (Word.transport f f₄))
        (Word.transport f f₅)) (Word.transport f f₆) := by
  simp only [Word.transport, compNat, Word.fill, Word.eval]

/-- The `comp` clause of `Word.eraseNat` on a left-nested six-fold composite. -/
theorem xcLS1_t_eraseNat_comp6L {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Obj (Option B)} (f₁ : Word s₀ s₁) (f₂ : Word s₁ s₂) (f₃ : Word s₂ s₃) (f₄ : Word s₃ s₄)
    (f₅ : Word s₄ s₅) (f₆ : Word s₅ s₆) (hp : (((((f₁.comp f₂).comp f₃).comp f₄).comp f₅).comp f₆).Proper) (h : s₀.holes ≤ 1)
    (p₁ : f₁.Proper) (p₂ : f₂.Proper) (p₃ : f₃.Proper) (p₄ : f₄.Proper) (p₅ : f₅.Proper) (p₆ : f₆.Proper) (h₁ : s₁.holes ≤ 1)
    (h₂ : s₂.holes ≤ 1) (h₃ : s₃.holes ≤ 1) (h₄ : s₄.holes ≤ 1) (h₅ : s₅.holes ≤ 1) :
    Word.eraseNat (((((f₁.comp f₂).comp f₃).comp f₄).comp f₅).comp f₆) hp h =
      compNat (compNat (compNat (compNat (compNat (Word.eraseNat f₁ p₁ h) (Word.eraseNat f₂ p₂ h₁)) (Word.eraseNat f₃ p₃ h₂))
        (Word.eraseNat f₄ p₄ h₃)) (Word.eraseNat f₅ p₅ h₄)) (Word.eraseNat f₆ p₆ h₅) := by
  simp only [Word.eraseNat]
  rfl

/-- The `comp` clause of `Word.erase` on a left-nested six-fold composite. -/
theorem xcLS1_t_erase_comp6L {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Obj (Option B)} (f₁ : Word s₀ s₁) (f₂ : Word s₁ s₂) (f₃ : Word s₂ s₃) (f₄ : Word s₃ s₄)
    (f₅ : Word s₄ s₅) (f₆ : Word s₅ s₆) (hp : (((((f₁.comp f₂).comp f₃).comp f₄).comp f₅).comp f₆).Proper) (h : s₀.holes ≤ 1)
    (p₁ : f₁.Proper) (p₂ : f₂.Proper) (p₃ : f₃.Proper) (p₄ : f₄.Proper) (p₅ : f₅.Proper) (p₆ : f₆.Proper) (h₁ : s₁.holes ≤ 1)
    (h₂ : s₂.holes ≤ 1) (h₃ : s₃.holes ≤ 1) (h₄ : s₄.holes ≤ 1) (h₅ : s₅.holes ≤ 1) :
    Word.erase (((((f₁.comp f₂).comp f₃).comp f₄).comp f₅).comp f₆) hp h =
      (((((f₁.erase p₁ h).comp (f₂.erase p₂ h₁)).comp (f₃.erase p₃ h₂)).comp (f₄.erase p₄ h₃)).comp (f₅.erase p₅ h₄)).comp (f₆.erase p₆ h₅) := by
  simp only [Word.erase]

end Words

end TwoDualizableData

end Cattrace
