import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TlCompPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnnestTower
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump

/-! # `XiCoreL_S1Transport.Lift`: the prefix lift of the letter shape

Shared helper module (G3 worker a3502, 2026-10-27; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Lift`; no `sorry`;
prefix `xcLS1_tlift_`). The two generic shapes `xcLS1_t_W_sq`, `xcLS1_t_Z_sq` (`Shapes_stmt`) and the six letter statements share one skeleton,
`xcLS1_tlift_skel`: the merge at the end station (inverted), `α⁻¹`, the pair-grouping bookkeeping `r`, `α`, under the start station's associator
the sink form at the end (inverted), the transport-and-erase square `squarePaste 𝕋 𝔼` (inverted), the sink form at the start, the fired
bookkeeping `rE`, then `α⁻¹` and the merge at the start station. The letters under a prefix strand `P` (letters 2, 3 under `A`; letter 1 under
`A` and `A*`) are `tlComp₂₂ P` of the shape; `xcLS1_tlift_skel_tlComp₂₂` distributes `tlComp₂₂ P` over the skeleton: every 1-cell becomes
`U_P ⊗ −`, the merges and sink forms become `tensorLeftComp P ≪≫ tlWhisk P −` (the shape of `xcLS1_tSinkDk`, `xcLS1_tMk`), the squares
`r`, `𝕋`, `𝔼` become `tlComp₂₂ P −` (`= whiskerNatLeft (𝟙 P) −`, i.e. `Word.transport F (P ◁ w)`), the fired `rebr` becomes `tlWhisk P −`.
`xcLS1_tlift_skel_refl_start`/`_refl_end` are the shapes without a merge (the Z statement's start, the W statement's end: the station at
depth 0, where the merge is the identity); `xcLS1_tlift_rebr_comp_whiskerL` writes the letter statements' pair-grouping `rebr` on the words
`(P ◁ w₁) ⬝ (P ◁ w₂)` as `tlComp₂₂ P` of the `rebr` on `w₁ ⬝ w₂`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section Skel

variable {X₀ X₁ X₁' X₀' X₀'' Y S₁ E₁ : B}

/-- **The letter shape.** `c` is G4's letter (the crossing word), `Cend`/`Cstart` G4's sinks at the end/start station, `AIn₁`/`AIn₀` the
pair-grouping associators, `s'`/`S` the sinks without their associator, `Mend`/`Mstart` the merges, `r` the pair-grouping bookkeeping
(G4's letter then the pair grouped = the pair grouped then the template `tσ`), `hE₁ ⊙ hE₂`/`hS₁ ⊙ hS₂` the hole-word sinks (`hom F ⊙ ε`)
with the sink forms `σend`/`σstart`, `tI` the template at the unit, `tE` the erased template, `𝕋`/`𝔼` the transport and erase squares,
`c'` G4's fired letter, `rE` the fired bookkeeping. -/
def xcLS1_tlift_skel (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y) {Cend : X₁ ⟶ Y} (Mend : AIn₁ ≫ s' ≅ Cend)
    (AIn₀ : X₀ ⟶ X₀'') (tσ : X₀'' ⟶ X₁') (r : c ≫ AIn₁ ≅ AIn₀ ≫ tσ)
    (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y) (σend : hE₁ ≫ hE₂ ≅ s')
    (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') (tI : S₁ ⟶ E₁) (tE : X₀' ⟶ Y)
    (𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁) (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂)
    (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) (c' : X₀' ⟶ Y) (rE : tE ≅ c')
    {Cstart : X₀ ⟶ X₀'} (Mstart : AIn₀ ≫ S ≅ Cstart) : c ≫ Cend ≅ Cstart ≫ c' :=
  whiskerLeftIso c Mend.symm ≪≫ (α_ c AIn₁ s').symm ≪≫ whiskerRightIso r s' ≪≫ α_ AIn₀ tσ s' ≪≫
    whiskerLeftIso AIn₀ (whiskerLeftIso tσ σend.symm ≪≫ (squarePaste 𝕋 𝔼).symm ≪≫ whiskerRightIso σstart tE ≪≫
      whiskerLeftIso S rE) ≪≫
    (α_ AIn₀ S c').symm ≪≫ whiskerRightIso Mstart c'

/-- The shape without a merge at the start station (the Z statement: the hole at depth 0 there). -/
theorem xcLS1_tlift_skel_refl_start (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y) {Cend : X₁ ⟶ Y} (Mend : AIn₁ ≫ s' ≅ Cend)
    (AIn₀ : X₀ ⟶ X₀'') (tσ : X₀'' ⟶ X₁') (r : c ≫ AIn₁ ≅ AIn₀ ≫ tσ)
    (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y) (σend : hE₁ ≫ hE₂ ≅ s')
    (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') (tI : S₁ ⟶ E₁) (tE : X₀' ⟶ Y)
    (𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁) (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂)
    (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) (c' : X₀' ⟶ Y) (rE : tE ≅ c') :
    xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ tσ r hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' rE (Iso.refl (AIn₀ ≫ S)) =
      whiskerLeftIso c Mend.symm ≪≫ (α_ c AIn₁ s').symm ≪≫ whiskerRightIso r s' ≪≫ α_ AIn₀ tσ s' ≪≫
        whiskerLeftIso AIn₀ (whiskerLeftIso tσ σend.symm ≪≫ (squarePaste 𝕋 𝔼).symm ≪≫ whiskerRightIso σstart tE ≪≫
          whiskerLeftIso S rE) ≪≫
        (α_ AIn₀ S c').symm := by
  simp only [xcLS1_tlift_skel, whiskerRightIso_refl', Iso.trans_refl]

/-- The shape without a merge at the end station (the W statement: the hole at depth 0 there). -/
theorem xcLS1_tlift_skel_refl_end (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y)
    (AIn₀ : X₀ ⟶ X₀'') (tσ : X₀'' ⟶ X₁') (r : c ≫ AIn₁ ≅ AIn₀ ≫ tσ)
    (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y) (σend : hE₁ ≫ hE₂ ≅ s')
    (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') (tI : S₁ ⟶ E₁) (tE : X₀' ⟶ Y)
    (𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁) (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂)
    (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) (c' : X₀' ⟶ Y) (rE : tE ≅ c')
    {Cstart : X₀ ⟶ X₀'} (Mstart : AIn₀ ≫ S ≅ Cstart) :
    xcLS1_tlift_skel c AIn₁ s' (Iso.refl (AIn₁ ≫ s')) AIn₀ tσ r hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' rE Mstart =
      (α_ c AIn₁ s').symm ≪≫ whiskerRightIso r s' ≪≫ α_ AIn₀ tσ s' ≪≫
        whiskerLeftIso AIn₀ (whiskerLeftIso tσ σend.symm ≪≫ (squarePaste 𝕋 𝔼).symm ≪≫ whiskerRightIso σstart tE ≪≫
          whiskerLeftIso S rE) ≪≫
        (α_ AIn₀ S c').symm ≪≫ whiskerRightIso Mstart c' := by
  simp only [xcLS1_tlift_skel, Iso.refl_symm, whiskerLeftIso_refl', Iso.refl_trans]

end Skel

/-! ### `tlComp₂₂ P` on the pieces -/

section Pieces

variable (P : B)

/-- `tlComp₂₂ P` of the associator: the associator of the whiskered 1-cells between the tensorators. -/
theorem xcLS1_tlift_assoc {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    tlComp₂₂ P (α_ f g h) =
      whiskerRightIso (tensorLeftComp P f g).symm (𝟙 P ⊗ₘ h) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 P ⊗ₘ f) (tensorLeftComp P g h) := by
  unfold tlComp₂₂
  rw [tlWhisk_associator]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- `tlComp₂₂ P` of the inverse associator. -/
theorem xcLS1_tlift_assocInv {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    tlComp₂₂ P (α_ f g h).symm =
      whiskerLeftIso (𝟙 P ⊗ₘ f) (tensorLeftComp P g h).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorLeftComp P f g) (𝟙 P ⊗ₘ h) := by
  rw [tlComp₂₂_symm, xcLS1_tlift_assoc]
  simp only [Iso.trans_symm, Iso.trans_assoc, whiskerLeftIso_symm'', whiskerRightIso_symm'', Iso.symm_symm_eq]

/-- `tlComp₂₂ P` of a right whiskering: the whiskered image, the tensorators cancelled. -/
theorem xcLS1_tlift_wr {X Y Z : B} {a a' : X ⟶ Y} (ψ : a ≅ a') (b : Y ⟶ Z) :
    tlComp₂₂ P (whiskerRightIso ψ b) = whiskerRightIso (tlWhisk P ψ) (𝟙 P ⊗ₘ b) := by
  unfold tlComp₂₂
  rw [tlWhisk_whiskerRightIso]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- `tlComp₂₂ P` of a left whiskering (`tlComp₂₂_whiskerLeftIso`). -/
theorem xcLS1_tlift_wl {X Y Z : B} (a : X ⟶ Y) {b b' : Y ⟶ Z} (φ : b ≅ b') :
    tlComp₂₂ P (whiskerLeftIso a φ) = whiskerLeftIso (𝟙 P ⊗ₘ a) (tlWhisk P φ) :=
  tlComp₂₂_whiskerLeftIso P a φ

/-- `tlWhisk P` of a square is `tlComp₂₂ P` of it between the tensorators (`tlComp₂₂` solved for `tlWhisk`). -/
theorem xcLS1_tlift_tlWhisk_eq {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (h : a ≫ b ≅ a' ≫ b') :
    tlWhisk P h = (tensorLeftComp P a b).symm ≪≫ tlComp₂₂ P h ≪≫ tensorLeftComp P a' b' := by
  unfold tlComp₂₂
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]

end Pieces

/-! ### The lift -/

section Lift

variable (P : B) {X₀ X₁ X₁' X₀' X₀'' Y S₁ E₁ : B}

/-- **The prefix lift of the letter shape.** `tlComp₂₂ P` of the shape is the shape of the whiskered 1-cells with the merges and the
sink forms `tensorLeftComp P ≪≫ tlWhisk P −`, the squares `tlComp₂₂ P −` and the fired bookkeeping `tlWhisk P −`. -/
theorem xcLS1_tlift_skel_tlComp₂₂ (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y) {Cend : X₁ ⟶ Y} (Mend : AIn₁ ≫ s' ≅ Cend)
    (AIn₀ : X₀ ⟶ X₀'') (tσ : X₀'' ⟶ X₁') (r : c ≫ AIn₁ ≅ AIn₀ ≫ tσ)
    (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y) (σend : hE₁ ≫ hE₂ ≅ s')
    (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') (tI : S₁ ⟶ E₁) (tE : X₀' ⟶ Y)
    (𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁) (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂)
    (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) (c' : X₀' ⟶ Y) (rE : tE ≅ c')
    {Cstart : X₀ ⟶ X₀'} (Mstart : AIn₀ ≫ S ≅ Cstart) :
    tlComp₂₂ P (xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ tσ r hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' rE Mstart) =
      xcLS1_tlift_skel (𝟙 P ⊗ₘ c) (𝟙 P ⊗ₘ AIn₁) (𝟙 P ⊗ₘ s') (tensorLeftComp P AIn₁ s' ≪≫ tlWhisk P Mend)
        (𝟙 P ⊗ₘ AIn₀) (𝟙 P ⊗ₘ tσ) (tlComp₂₂ P r)
        (𝟙 P ⊗ₘ hE₁) (𝟙 P ⊗ₘ hE₂) (tensorLeftComp P hE₁ hE₂ ≪≫ tlWhisk P σend)
        (𝟙 P ⊗ₘ hS₁) (𝟙 P ⊗ₘ hS₂) (𝟙 P ⊗ₘ tI) (𝟙 P ⊗ₘ tE)
        (tlComp₂₂ P 𝕋) (tlComp₂₂ P 𝔼)
        (𝟙 P ⊗ₘ S) (tensorLeftComp P hS₁ hS₂ ≪≫ tlWhisk P σstart) (𝟙 P ⊗ₘ c') (tlWhisk P rE)
        (tensorLeftComp P AIn₀ S ≪≫ tlWhisk P Mstart) := by
  unfold xcLS1_tlift_skel
  rw [tlComp₂₂_trans, tlComp₂₂_trans, tlComp₂₂_trans, tlComp₂₂_trans, tlComp₂₂_trans, tlComp₂₂_trans]
  rw [xcLS1_tlift_wl, xcLS1_tlift_assocInv, xcLS1_tlift_wr, xcLS1_tlift_assoc, xcLS1_tlift_wl, xcLS1_tlift_assocInv,
    xcLS1_tlift_wr]
  simp only [tlWhisk_trans, tlWhisk_symm, tlWhisk_whiskerLeftIso, tlWhisk_whiskerRightIso]
  rw [xcLS1_tlift_tlWhisk_eq P (squarePaste 𝕋 𝔼), tlComp₂₂_squarePaste, xcLS1_tlift_tlWhisk_eq P r]
  simp only [Iso.trans_symm, Iso.trans_assoc, whiskerLeftIso_trans', whiskerRightIso_trans', ← whiskerLeftIso_symm'',
    ← whiskerRightIso_symm'', Iso.symm_symm_eq, Iso.self_symm_id_assoc, Iso.symm_self_id_assoc,
    Iso.self_symm_id, Iso.symm_self_id, Iso.trans_refl, Iso.refl_trans]

end Lift

/-! ### The pair-grouping `rebr` under a prefix -/

/-- The letter statements' pair-grouping `rebr` on the words `(P ◁ w₁) ⬝ (P ◁ w₂)`, `(P ◁ w₃) ⬝ (P ◁ w₄)` is `tlComp₂₂ P` of the `rebr`
on `w₁ ⬝ w₂`, `w₃ ⬝ w₄` (the tensorators `tensorLeftComp_eq_rebr`, the whiskering `rebr_whiskerL`). -/
theorem xcLS1_tlift_rebr_comp_whiskerL (p : Obj B) {s m t : Obj B} (w₁ : Word s m) (w₂ : Word m t) {m' : Obj B} (w₃ : Word s m')
    (w₄ : Word m' t) (h : (w₁.comp w₂).braids = (w₃.comp w₄).braids)
    (h' : ((Word.whiskerL p w₁).comp (Word.whiskerL p w₂)).braids = ((Word.whiskerL p w₃).comp (Word.whiskerL p w₄)).braids) :
    rebr ((Word.whiskerL p w₁).comp (Word.whiskerL p w₂)) ((Word.whiskerL p w₃).comp (Word.whiskerL p w₄)) h' =
      tlComp₂₂ p.eval (rebr (w₁.comp w₂) (w₃.comp w₄) h) := by
  have h₁ : ((Word.whiskerL p w₁).comp (Word.whiskerL p w₂)).braids = (Word.whiskerL p (w₁.comp w₂)).braids := by
    simp only [Word.braids, Word.braidsAux, List.nil_append]
  have h₂ : (Word.whiskerL p (w₁.comp w₂)).braids = (Word.whiskerL p (w₃.comp w₄)).braids := braids_whiskerL p h
  have h₃ : (Word.whiskerL p (w₃.comp w₄)).braids = ((Word.whiskerL p w₃).comp (Word.whiskerL p w₄)).braids := by
    simp only [Word.braids, Word.braidsAux, List.nil_append]
  have h₄ : rebr (Word.whiskerL p (w₃.comp w₄)) ((Word.whiskerL p w₃).comp (Word.whiskerL p w₄)) h₃ =
      (tensorLeftComp p.eval w₃.eval w₄.eval).symm := by
    rw [tensorLeftComp_eq_rebr p w₃ w₄ h₃.symm]
    exact (rebr_symm _ _ _).symm
  rw [← rebr_trans _ _ _ h₁ (h₂.trans h₃), ← rebr_trans _ _ _ h₂ h₃, ← tensorLeftComp_eq_rebr p w₁ w₂ h₁,
    rebr_whiskerL p _ _ h h₂, h₄]
  rfl


/-! ### The hole-word side under a prefix strand: `whiskerNatLeft (𝟙 P)` is `tlComp₂₂ P` -/

/-- The transport of a hole-word under an idle prefix strand `P` is `whiskerNatLeft (𝟙 P)` of the transport (by definition). -/
theorem xcLS1_tlift_transport_whiskerL (P : B) {X X' : B} (F : X ⟶ X') {s t : Obj (Option B)} (L : Word s t) :
    Word.transport F (Word.whiskerL (Obj.atom (some P)) L) = whiskerNatLeft (𝟙 P) (Word.transport F L) := rfl

/- The unit removal `Word.eraseNat (Word.whiskerL (Obj.atom (some P)) L) _ _` is `whiskerNatLeft (𝟙 P) (Word.eraseNat L _ _)` by `rfl`
at every concrete station (the `Word.glueLNat false false false` case; the Booleans `isHole` compute there). It is not stated generically:
for an abstract source `s` the match on `s.isHole` does not reduce. -/

/-- The transport-and-erase square under a prefix, written with `tlComp₂₂ P` (`tlComp₂₂_eq_whiskerNatLeft`): the form the lift produces. -/
theorem xcLS1_tlift_squarePaste_whiskerNatLeft (P : B) {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (𝕋 : a ≫ w' ≅ w ≫ a') (𝔼 : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerNatLeft (𝟙 P) 𝕋) (whiskerNatLeft (𝟙 P) 𝔼) = squarePaste (tlComp₂₂ P 𝕋) (tlComp₂₂ P 𝔼) := by
  rw [tlComp₂₂_eq_whiskerNatLeft, tlComp₂₂_eq_whiskerNatLeft]

end

end TwoDualizableData

end Cattrace
