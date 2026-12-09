import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letters
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Lift
/-! # `XiCoreL_S1Transport.Letter3`: letter 3 (`s4^Z`, Z shape under the prefix strand `A`) — the helpers of the assembly
G3 worker a3502, 2026-10-27. Prefix `xcLS1_t3_`. No `sorry`. Module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter3`.
`xcLS1_tLet3` (Letter3_stmt) is the generic Z shape `xcLS1_t_Z_sq` (Shapes_stmt) at letter 3's data — the bundle `Z = A A* A A*`, `W = A*`, the rest
`T = A* A`, the unnested `Zn = A A* A A* A* A* A` and re-nested `Zn' = A A* A A* A* A`, G4's nesting words `E`, `E'` lifted to `Option B` — under the
prefix strand `A` by the Lift (`xcLS1_tlift_skel_refl_start`, `xcLS1_tlift_skel_tlComp₂₂`), then reshaped from the Z template `xcLS1_t3_L3g` to the
station's hole-word letter `xcLS1_tL3` (`xcLS1_t_squarePaste_rebr`, `rebr_subst`), on the skeleton by `xcLS1_t3_skel_reshape`. This module holds:
* the template data `xcLS1_t3_Zh … xcLS1_t3_E'w`, the template word `xcLS1_t3_L3g = A ◁ xcLS1_tZtplh …` and its braid facts against `xcLS1_tL3`;
* `xcLS1_t3_skel_reshape`: the skeleton with its square reshaped by two bookkeeping isos (generic);
* `xcLS1_t3_SP`: the station letter's transport-and-erase square is the lifted template square conjugated by the two reshaping `rebr`s;
* `xcLS1_t3_kappa`, `xcLS1_t3_rE_lift`: the folded `rebr`s are `tlComp₂₂ A` / `tlWhisk A` of the template's;
* `xcLS1_t3_Mend`, `xcLS1_t3_σend`, `xcLS1_t3_σstart`, `xcLS1_t3_Mstart`: the lifted merges and sink forms are the station's.
The assembly is the proof of `xcLS1_tLet3` in `Letter3_stmt`. -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
set_option linter.unusedSimpArgs false
noncomputable section

/-! ### Letter 3's data for the Z template -/

abbrev xcLS1_t3_oA (_d : TwoDualizableData A) : Obj (Option B) := Obj.atom (some A)
abbrev xcLS1_t3_oD (d : TwoDualizableData A) : Obj (Option B) := Obj.atom (some d.dual)
/-- The bundle `Z = A A* A A*` (the strands after the pair at station 3, before `W = A*`). -/
abbrev xcLS1_t3_Zh (d : TwoDualizableData A) : Obj (Option B) := (xcLS1_t3_oA d).tensor ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oA d).tensor (xcLS1_t3_oD d)))
/-- The rest `T = A* A`. -/
abbrev xcLS1_t3_Th (d : TwoDualizableData A) : Obj (Option B) := (xcLS1_t3_oD d).tensor (xcLS1_t3_oA d)
/-- The unnested strands after the pair at station 2: `Zn = A A* A A* A* A* A`. -/
abbrev xcLS1_t3_Znh (d : TwoDualizableData A) : Obj (Option B) :=
  (xcLS1_t3_oA d).tensor ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oA d).tensor ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oD d).tensor (xcLS1_t3_oA d))))))
/-- The re-nested strands after the pair at station 3: `Zn' = A A* A A* A* A`. -/
abbrev xcLS1_t3_Zn'h (d : TwoDualizableData A) : Obj (Option B) :=
  (xcLS1_t3_oA d).tensor ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oA d).tensor ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oD d).tensor (xcLS1_t3_oA d)))))
/-- G4's nesting `E` (`g1eBSinkZAcross2`'s) lifted to `Option B`. -/
abbrev xcLS1_t3_Ewh (d : TwoDualizableData A) : Word (xcLS1_t3_Znh d) ((xcLS1_t3_Zh d).tensor ((xcLS1_t3_oD d).tensor (xcLS1_t3_Th d))) :=
  Word.comp (Word.whiskerL (xcLS1_t3_oA d) (Word.comp (Word.whiskerL (xcLS1_t3_oD d) (Word.assocInv (xcLS1_t3_oA d) (xcLS1_t3_oD d) ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oD d).tensor (xcLS1_t3_oA d)))))
      (Word.assocInv (xcLS1_t3_oD d) ((xcLS1_t3_oA d).tensor (xcLS1_t3_oD d)) ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oD d).tensor (xcLS1_t3_oA d))))))
    (Word.assocInv (xcLS1_t3_oA d) ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oA d).tensor (xcLS1_t3_oD d))) ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oD d).tensor (xcLS1_t3_oA d))))
/-- G4's re-nesting `E'` lifted to `Option B`. -/
abbrev xcLS1_t3_E'wh (d : TwoDualizableData A) : Word ((xcLS1_t3_Zh d).tensor (xcLS1_t3_Th d)) (xcLS1_t3_Zn'h d) :=
  Word.comp (Word.assoc (xcLS1_t3_oA d) ((xcLS1_t3_oD d).tensor ((xcLS1_t3_oA d).tensor (xcLS1_t3_oD d))) ((xcLS1_t3_oD d).tensor (xcLS1_t3_oA d)))
    (Word.whiskerL (xcLS1_t3_oA d) (Word.comp (Word.assoc (xcLS1_t3_oD d) ((xcLS1_t3_oA d).tensor (xcLS1_t3_oD d)) ((xcLS1_t3_oD d).tensor (xcLS1_t3_oA d)))
      (Word.whiskerL (xcLS1_t3_oD d) (Word.assoc (xcLS1_t3_oA d) (xcLS1_t3_oD d) ((xcLS1_t3_oD d).tensor (xcLS1_t3_oA d))))))
/-- The Z template at letter 3's data, under the prefix `A` (the G4-shaped twin of the station letter `xcLS1_tL3`). -/
abbrev xcLS1_t3_L3g (d : TwoDualizableData A) :=
  Word.whiskerL (xcLS1_t3_oA d) (xcLS1_tZtplh d.dual (xcLS1_t3_Zh d) (xcLS1_t3_Th d) (xcLS1_t3_Znh d) (xcLS1_t3_Zn'h d) (xcLS1_t3_Ewh d) (xcLS1_t3_E'wh d))
/-- The `B`-level data. -/
abbrev xcLS1_t3_Z (d : TwoDualizableData A) : Obj B := (xcLS1_t3_Zh d).fill (unitObj B)
abbrev xcLS1_t3_T (d : TwoDualizableData A) : Obj B := (xcLS1_t3_Th d).fill (unitObj B)
abbrev xcLS1_t3_Zn (d : TwoDualizableData A) : Obj B := (xcLS1_t3_Znh d).fill (unitObj B)
abbrev xcLS1_t3_Zn' (d : TwoDualizableData A) : Obj B := (xcLS1_t3_Zn'h d).fill (unitObj B)
abbrev xcLS1_t3_Ew (d : TwoDualizableData A) := Word.fill (unitObj B) (xcLS1_t3_Ewh d)
abbrev xcLS1_t3_E'w (d : TwoDualizableData A) := Word.fill (unitObj B) (xcLS1_t3_E'wh d)
/-- The template with the pair substituted for the hole, on the ten strands (= `A ◁ xcLS1_tZtplσ …`, by definition). -/
abbrev xcLS1_t3_L3gσ (d : TwoDualizableData A) := ((xcLS1_t3_L3g d).subst (xcLS1_tPair d)).fill (unitObj B)

theorem xcLS1_t3_L3g_proper (d : TwoDualizableData A) : (xcLS1_t3_L3g d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_t3_L3g_holes (d : TwoDualizableData A) : (xcLS1_t3_L3g d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-! ### The braid facts: the station letter `xcLS1_tL3` against the template `xcLS1_t3_L3g` -/

theorem xcLS1_t3_br_pair (d : TwoDualizableData A) :
    (Word.fill (A ⊗ d.dual) (xcLS1_tL3 d)).braids = (Word.fill (A ⊗ d.dual) (xcLS1_t3_L3g d)).braids := by
  simp only [xcLS1_tL3, xcLS1_t3_L3g, xcLS1_tZtplh, xcLS1_t3_Ewh, xcLS1_t3_E'wh, xcLS1_t3_Zh, xcLS1_t3_Th, xcLS1_t3_Znh, xcLS1_t3_Zn'h, xcLS1_t3_oA, xcLS1_t3_oD,
    Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_t3_br_unit (d : TwoDualizableData A) :
    (Word.fill (unitObj B) (xcLS1_tL3 d)).braids = (Word.fill (unitObj B) (xcLS1_t3_L3g d)).braids := by
  simp only [xcLS1_tL3, xcLS1_t3_L3g, xcLS1_tZtplh, xcLS1_t3_Ewh, xcLS1_t3_E'wh, xcLS1_t3_Zh, xcLS1_t3_Th, xcLS1_t3_Znh, xcLS1_t3_Zn'h, xcLS1_t3_oA, xcLS1_t3_oD,
    Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_t3_br_erase (d : TwoDualizableData A) :
    ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)).braids =
      ((xcLS1_t3_L3g d).erase (xcLS1_t3_L3g_proper d) (xcLS1_t3_L3g_holes d)).braids := by
  simp only [xcLS1_tL3, xcLS1_t3_L3g, xcLS1_tZtplh, xcLS1_t3_Ewh, xcLS1_t3_E'wh, xcLS1_t3_Zh, xcLS1_t3_Th, xcLS1_t3_Znh, xcLS1_t3_Zn'h, xcLS1_t3_oA, xcLS1_t3_oD,
    Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux,
    Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_t3_br_σ (d : TwoDualizableData A) : (xcLS1_tL3σ d).braids = (xcLS1_t3_L3gσ d).braids := by
  simp only [xcLS1_tL3σ, xcLS1_t3_L3gσ, xcLS1_tL3, xcLS1_t3_L3g, xcLS1_tZtplh, xcLS1_t3_Ewh, xcLS1_t3_E'wh, xcLS1_t3_Zh, xcLS1_t3_Th, xcLS1_t3_Znh, xcLS1_t3_Zn'h,
    xcLS1_t3_oA, xcLS1_t3_oD, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands,
    List.append_assoc, List.nil_append, List.append_nil]

/-! ### The skeleton with its square reshaped -/

variable {X₀ X₁ X₁' Y X₀'' X₀' E₁ S₁ : B} in
/-- **The skeleton with its square reshaped**: if `squarePaste 𝕋 𝔼` is `squarePaste 𝕋' 𝔼'` between the bookkeeping isos `ρE` (on the
erased letter) and `ρX⁻¹` (on the filled letter) — the shape of `xcLS1_t_squarePaste_rebr` —, the skeleton on `(tσ, 𝕋, 𝔼, tE, r, rE)` is the
skeleton on `(tσ', 𝕋', 𝔼', tE', r ≪≫ AIn₀ ◁ ρX, ρE⁻¹ ≪≫ rE)`: two whisker exchanges and the associator's naturality. -/
theorem xcLS1_t3_skel_reshape (c : X₀ ⟶ X₁) (AIn₁ : X₁ ⟶ X₁') (s' : X₁' ⟶ Y) {Cend : X₁ ⟶ Y} (Mend : AIn₁ ≫ s' ≅ Cend)
    (AIn₀ : X₀ ⟶ X₀'') (tσ : X₀'' ⟶ X₁') (r : c ≫ AIn₁ ≅ AIn₀ ≫ tσ)
    (hE₁ : X₁' ⟶ E₁) (hE₂ : E₁ ⟶ Y) (σend : hE₁ ≫ hE₂ ≅ s')
    (hS₁ : X₀'' ⟶ S₁) (hS₂ : S₁ ⟶ X₀') (tI : S₁ ⟶ E₁) (tE : X₀' ⟶ Y)
    (𝕋 : hS₁ ≫ tI ≅ tσ ≫ hE₁) (𝔼 : hS₂ ≫ tE ≅ tI ≫ hE₂)
    (S : X₀'' ⟶ X₀') (σstart : hS₁ ≫ hS₂ ≅ S) (c' : X₀' ⟶ Y) (rE : tE ≅ c')
    {Cstart : X₀ ⟶ X₀'} (Mstart : AIn₀ ≫ S ≅ Cstart)
    {tσ' : X₀'' ⟶ X₁'} {tI' : S₁ ⟶ E₁} {tE' : X₀' ⟶ Y} (𝕋' : hS₁ ≫ tI' ≅ tσ' ≫ hE₁) (𝔼' : hS₂ ≫ tE' ≅ tI' ≫ hE₂)
    (ρX : tσ ≅ tσ') (ρE : tE ≅ tE')
    (hsq : squarePaste 𝕋 𝔼 =
      whiskerLeftIso (hS₁ ≫ hS₂) ρE ≪≫ squarePaste 𝕋' 𝔼' ≪≫ whiskerRightIso ρX.symm (hE₁ ≫ hE₂)) :
    xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ tσ r hE₁ hE₂ σend hS₁ hS₂ tI tE 𝕋 𝔼 S σstart c' rE Mstart =
      xcLS1_tlift_skel c AIn₁ s' Mend AIn₀ tσ' (r ≪≫ whiskerLeftIso AIn₀ ρX) hE₁ hE₂ σend hS₁ hS₂ tI' tE' 𝕋' 𝔼'
        S σstart c' (ρE.symm ≪≫ rE) Mstart := by
  unfold xcLS1_tlift_skel
  rw [hsq]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  have e1 : AIn₀ ◁ tσ ◁ σend.inv ≫ AIn₀ ◁ ρX.hom ▷ (hE₁ ≫ hE₂) = AIn₀ ◁ ρX.hom ▷ s' ≫ AIn₀ ◁ tσ' ◁ σend.inv := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]
  have e2 : (α_ AIn₀ tσ s').hom ≫ AIn₀ ◁ ρX.hom ▷ s' = (AIn₀ ◁ ρX.hom) ▷ s' ≫ (α_ AIn₀ tσ' s').hom := by
    rw [whisker_assoc]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have e3 : AIn₀ ◁ (hS₁ ≫ hS₂) ◁ ρE.inv ≫ AIn₀ ◁ σstart.hom ▷ tE = AIn₀ ◁ σstart.hom ▷ tE' ≫ AIn₀ ◁ S ◁ ρE.inv := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]
  slice_lhs 5 6 => rw [e1]
  slice_lhs 4 5 => rw [e2]
  slice_lhs 8 9 => rw [e3]
  simp only [Category.assoc]

/-! ### The squares: the template's are `whiskerNatLeft (𝟙 A)` of the generic Z squares (`unitSwapIso` on the hole-free nestings) -/

/-- The generic `𝕋` of the Z shape at letter 3's data (the idle cells `Obj.hom d.coevDual` on the hole-free objects, the nestings as unit swaps). -/
abbrev xcLS1_t3_𝕋 (d : TwoDualizableData A) :=
  xcLS1_tZ𝕋 d.dual (xcLS1_t3_Ew d) (xcLS1_t3_E'w d) d.coevDual (Obj.hom d.coevDual (xcLS1_t3_Zh d)) (Obj.hom d.coevDual (xcLS1_t3_Th d))
    (Obj.hom d.coevDual (xcLS1_t3_Znh d)) (Obj.hom d.coevDual (xcLS1_t3_Zn'h d))
    (unitSwapIso (Obj.homIdIso (unitObj B) (xcLS1_t3_Znh d))
      (xcLS1_tιTens (Obj.homIdIso (unitObj B) (xcLS1_t3_Zh d)) (xcLS1_tιCons d.dual (Obj.homIdIso (unitObj B) (xcLS1_t3_Th d)))) (xcLS1_t3_Ew d).eval)
    (unitSwapIso (xcLS1_tιTens (Obj.homIdIso (unitObj B) (xcLS1_t3_Zh d)) (Obj.homIdIso (unitObj B) (xcLS1_t3_Th d)))
      (Obj.homIdIso (unitObj B) (xcLS1_t3_Zn'h d)) (xcLS1_t3_E'w d).eval)
/-- The generic `𝔼` of the Z shape at letter 3's data. -/
abbrev xcLS1_t3_𝔼 (d : TwoDualizableData A) :=
  xcLS1_tZ𝔼 d.dual (xcLS1_t3_Ew d) (xcLS1_t3_E'w d) (Obj.hom d.coevDual (xcLS1_t3_Zh d)) (Obj.hom d.coevDual (xcLS1_t3_Th d))
    (Obj.hom d.coevDual (xcLS1_t3_Znh d)) (Obj.hom d.coevDual (xcLS1_t3_Zn'h d))
    (unitSwapIso (Obj.homIdIso (unitObj B) (xcLS1_t3_Znh d))
      (xcLS1_tιTens (Obj.homIdIso (unitObj B) (xcLS1_t3_Zh d)) (xcLS1_tιCons d.dual (Obj.homIdIso (unitObj B) (xcLS1_t3_Th d)))) (xcLS1_t3_Ew d).eval)
    (unitSwapIso (xcLS1_tιTens (Obj.homIdIso (unitObj B) (xcLS1_t3_Zh d)) (Obj.homIdIso (unitObj B) (xcLS1_t3_Th d)))
      (Obj.homIdIso (unitObj B) (xcLS1_t3_Zn'h d)) (xcLS1_t3_E'w d).eval)

theorem xcLS1_t3_tr_Ewh (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_t3_Ewh d) =
      unitSwapIso (Obj.homIdIso (unitObj B) (xcLS1_t3_Znh d))
        (xcLS1_tιTens (Obj.homIdIso (unitObj B) (xcLS1_t3_Zh d)) (xcLS1_tιCons d.dual (Obj.homIdIso (unitObj B) (xcLS1_t3_Th d)))) (xcLS1_t3_Ew d).eval := by
  rw [show Word.transport d.coevDual (xcLS1_t3_Ewh d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_t3_Ewh d) from rfl, Word.transport_id]; rfl
theorem xcLS1_t3_tr_E'wh (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_t3_E'wh d) =
      unitSwapIso (xcLS1_tιTens (Obj.homIdIso (unitObj B) (xcLS1_t3_Zh d)) (Obj.homIdIso (unitObj B) (xcLS1_t3_Th d)))
        (Obj.homIdIso (unitObj B) (xcLS1_t3_Zn'h d)) (xcLS1_t3_E'w d).eval := by
  rw [show Word.transport d.coevDual (xcLS1_t3_E'wh d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_t3_E'wh d) from rfl, Word.transport_id]; rfl
theorem xcLS1_t3_er_Ewh (d : TwoDualizableData A) (hp : (xcLS1_t3_Ewh d).Proper) (h : (xcLS1_t3_Ewh d).src.holes ≤ 1) :
    Word.eraseNat (xcLS1_t3_Ewh d) hp h =
      unitSwapIso (Obj.homIdIso (unitObj B) (xcLS1_t3_Znh d))
        (xcLS1_tιTens (Obj.homIdIso (unitObj B) (xcLS1_t3_Zh d)) (xcLS1_tιCons d.dual (Obj.homIdIso (unitObj B) (xcLS1_t3_Th d)))) (xcLS1_t3_Ew d).eval := by
  rw [show Word.eraseNat (xcLS1_t3_Ewh d) hp h = Word.transport (𝟙 (unitObj B)) (xcLS1_t3_Ewh d) from rfl, Word.transport_id]; rfl
theorem xcLS1_t3_er_E'wh (d : TwoDualizableData A) (hp : (xcLS1_t3_E'wh d).Proper) (h : (xcLS1_t3_E'wh d).src.holes ≤ 1) :
    Word.eraseNat (xcLS1_t3_E'wh d) hp h =
      unitSwapIso (xcLS1_tιTens (Obj.homIdIso (unitObj B) (xcLS1_t3_Zh d)) (Obj.homIdIso (unitObj B) (xcLS1_t3_Th d)))
        (Obj.homIdIso (unitObj B) (xcLS1_t3_Zn'h d)) (xcLS1_t3_E'w d).eval := by
  rw [show Word.eraseNat (xcLS1_t3_E'wh d) hp h = Word.transport (𝟙 (unitObj B)) (xcLS1_t3_E'wh d) from rfl, Word.transport_id]; rfl

/-- The template's transport is `whiskerNatLeft (𝟙 A)` of the generic `𝕋` (by definition, the nestings' transports as unit swaps). -/
theorem xcLS1_t3_tr (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_t3_L3g d) = whiskerNatLeft (𝟙 A) (xcLS1_t3_𝕋 d) := by
  show whiskerNatLeft (𝟙 A) (xcLS1_tZ𝕋 d.dual (xcLS1_t3_Ew d) (xcLS1_t3_E'w d) d.coevDual _ _ _ _
    (Word.transport d.coevDual (xcLS1_t3_Ewh d)) (Word.transport d.coevDual (xcLS1_t3_E'wh d))) = _
  rw [xcLS1_t3_tr_Ewh, xcLS1_t3_tr_E'wh]
/-- The template's erase square is `whiskerNatLeft (𝟙 A)` of the generic `𝔼`. -/
theorem xcLS1_t3_er (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_t3_L3g d) (xcLS1_t3_L3g_proper d) (xcLS1_t3_L3g_holes d) = whiskerNatLeft (𝟙 A) (xcLS1_t3_𝔼 d) := by
  show whiskerNatLeft (𝟙 A) (xcLS1_tZ𝔼 d.dual (xcLS1_t3_Ew d) (xcLS1_t3_E'w d) _ _ _ _
    (Word.eraseNat (xcLS1_t3_Ewh d) _ _) (Word.eraseNat (xcLS1_t3_E'wh d) _ _)) = _
  rw [xcLS1_t3_er_Ewh, xcLS1_t3_er_E'wh]; rfl

/-- **The reshaping of the square**: the station letter's square is the lifted template square (`tlComp₂₂ A` of the generic `𝕋`, `𝔼`) conjugated by
the two reshaping `rebr`s (`xcLS1_t_squarePaste_rebr`). -/
theorem xcLS1_t3_SP (d : TwoDualizableData A) :
    squarePaste (Word.transport d.coevDual (xcLS1_tL3 d)) (Word.eraseNat (xcLS1_tL3 d) (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) =
      whiskerLeftIso _ (rebr ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d))
          ((xcLS1_t3_L3g d).erase (xcLS1_t3_L3g_proper d) (xcLS1_t3_L3g_holes d)) (xcLS1_t3_br_erase d)) ≪≫
        squarePaste (tlComp₂₂ A (xcLS1_t3_𝕋 d)) (tlComp₂₂ A (xcLS1_t3_𝔼 d)) ≪≫
        whiskerRightIso (rebr (Word.fill (A ⊗ d.dual) (xcLS1_tL3 d)) (Word.fill (A ⊗ d.dual) (xcLS1_t3_L3g d)) (xcLS1_t3_br_pair d)).symm _ := by
  have e := xcLS1_tlift_squarePaste_whiskerNatLeft A (xcLS1_t3_𝕋 d) (xcLS1_t3_𝔼 d)
  rw [xcLS1_t_squarePaste_rebr d.coevDual (xcLS1_tL3 d) (xcLS1_t3_L3g d) (xcLS1_tL3_proper d) (xcLS1_t3_L3g_proper d) (xcLS1_tL3_holes d)
    (xcLS1_t3_br_pair d) (xcLS1_t3_br_unit d) (xcLS1_t3_br_erase d), xcLS1_t3_tr, xcLS1_t3_er]
  erw [e]; rfl

/-! ### The folded `rebr`s are the lifted template's -/

/-- The reshaping `rebr` at the fill boundary, on the ten strands (`rebr_subst`). -/
theorem xcLS1_t3_rebr_fill (d : TwoDualizableData A) :
    rebr (Word.fill (A ⊗ d.dual) (xcLS1_tL3 d)) (Word.fill (A ⊗ d.dual) (xcLS1_t3_L3g d)) (xcLS1_t3_br_pair d) =
      rebr (xcLS1_tL3σ d) (xcLS1_t3_L3gσ d) (xcLS1_t3_br_σ d) :=
  (eq_of_heq (rebr_subst (xcLS1_tPair d) (unitObj B) (xcLS1_tL3 d) (xcLS1_t3_L3g d) (xcLS1_t3_br_σ d) (xcLS1_t3_br_pair d))).symm

/-- **κ**: the station's pair-grouping `rebr` followed by the reshaping `rebr` under `AIn2` is `tlComp₂₂ A` of the Z shape's `rebr`. -/
theorem xcLS1_t3_kappa (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tG3 d) (xcLS1_tAIn3w d)) (Word.comp (xcLS1_tAIn2w d) (xcLS1_tL3σ d)) (xcLS1_tLet3_br d) ≪≫
        whiskerLeftIso (xcLS1_tAIn2w d).eval
          (rebr (Word.fill (A ⊗ d.dual) (xcLS1_tL3 d)) (Word.fill (A ⊗ d.dual) (xcLS1_t3_L3g d)) (xcLS1_t3_br_pair d)) =
      tlComp₂₂ A (rebr (Word.comp (xcLS1_tZcross A d.dual d.dual (xcLS1_t3_Z d) (xcLS1_t3_T d) (xcLS1_t3_Zn d) (xcLS1_t3_Zn' d) (xcLS1_t3_Ew d) (xcLS1_t3_E'w d))
          (xcLS1_tZAIn₁ A d.dual d.dual (xcLS1_t3_Zn' d)))
        (Word.comp (xcLS1_tZAIn₀ A d.dual (xcLS1_t3_Zn d))
          (xcLS1_tZtplσ A d.dual d.dual (xcLS1_t3_Z d) (xcLS1_t3_T d) (xcLS1_t3_Zn d) (xcLS1_t3_Zn' d) (xcLS1_t3_Ew d) (xcLS1_t3_E'w d)))
        (xcLS1_tZ_br A d.dual d.dual (xcLS1_t3_Z d) (xcLS1_t3_T d) (xcLS1_t3_Zn d) (xcLS1_t3_Zn' d) (xcLS1_t3_Ew d) (xcLS1_t3_E'w d))) := by
  rw [xcLS1_t3_rebr_fill]
  have h1 := rebr_compL (xcLS1_tAIn2w d) (xcLS1_tL3σ d) (xcLS1_t3_L3gσ d) (xcLS1_t3_br_σ d) (braids_compL (xcLS1_tAIn2w d) (xcLS1_t3_br_σ d))
  erw [← h1, rebr_trans]
  exact xcLS1_tlift_rebr_comp_whiskerL (Obj.atom A) _ _ _ _ _ _

/-- The fired `rebr`: the reshaping `rebr` backwards followed by the station's fired `rebr` is `tlWhisk A` of the Z shape's. -/
theorem xcLS1_t3_rE_lift (d : TwoDualizableData A) :
    (rebr ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) ((xcLS1_t3_L3g d).erase (xcLS1_t3_L3g_proper d) (xcLS1_t3_L3g_holes d))
        (xcLS1_t3_br_erase d)).symm ≪≫
      rebr ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)) (xcLS1_tF3 d) (xcLS1_tLet3_brE d) =
    tlWhisk A (rebr (xcLS1_tZtplE d.dual (xcLS1_t3_Z d) (xcLS1_t3_T d) (xcLS1_t3_Zn d) (xcLS1_t3_Zn' d) (xcLS1_t3_Ew d) (xcLS1_t3_E'w d))
      (xcLS1_tZcross' d.dual (xcLS1_t3_Z d) (xcLS1_t3_T d) (xcLS1_t3_Zn d) (xcLS1_t3_Zn' d) (xcLS1_t3_Ew d) (xcLS1_t3_E'w d))
      (xcLS1_tZ_brE d.dual (xcLS1_t3_Z d) (xcLS1_t3_T d) (xcLS1_t3_Zn d) (xcLS1_t3_Zn' d) (xcLS1_t3_Ew d) (xcLS1_t3_E'w d))) := by
  rw [rebr_symm]
  exact (rebr_trans _ _ _ _ _).trans (rebr_whiskerL (Obj.atom A) _ _ _ _)

/-! ### The lifted merges and sink forms are the station's -/

theorem xcLS1_t3_Mend (d : TwoDualizableData A) :
    tensorLeftComp A _ _ ≪≫ tlWhisk A (tensorLeftComp d.dual (assocInv A d.dual (xcLS1_t3_Zn' d).eval)
      ((d.coevDual ⊗ₘ 𝟙 (xcLS1_t3_Zn' d).eval) ≫ lunit (xcLS1_t3_Zn' d).eval)) = xcLS1_tM3 d := rfl
theorem xcLS1_t3_σend (d : TwoDualizableData A) :
    tensorLeftComp A _ _ ≪≫ tlWhisk A (xcLS1_tSinkD1 d.dual d.coevDual (Obj.hom d.coevDual (xcLS1_t3_Zn'h d)) (Obj.homIdIso (unitObj B) (xcLS1_t3_Zn'h d))) =
      xcLS1_tσ3 d := rfl
theorem xcLS1_t3_σstart (d : TwoDualizableData A) :
    tensorLeftComp A _ _ ≪≫ tlWhisk A (xcLS1_tSinkBr d.coevDual (Obj.hom d.coevDual (xcLS1_t3_Znh d)) (Obj.homIdIso (unitObj B) (xcLS1_t3_Znh d))) =
      xcLS1_tσ2 d := rfl
theorem xcLS1_t3_Mstart (d : TwoDualizableData A) :
    tensorLeftComp A (xcLS1_tZAIn₀ A d.dual (xcLS1_t3_Zn d)).eval ((d.coevDual ⊗ₘ 𝟙 (xcLS1_t3_Zn d).eval) ≫ lunit (xcLS1_t3_Zn d).eval) ≪≫
      tlWhisk A (Iso.refl _) = xcLS1_tM2 d := by
  rw [tlWhisk_refl, Iso.trans_refl]; rfl

end
end TwoDualizableData
end Cattrace
