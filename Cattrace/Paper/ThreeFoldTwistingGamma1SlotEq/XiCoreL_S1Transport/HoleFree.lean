import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Tools

/-! # `XiCoreL_S1Transport.HoleFree`: the hole-free letter shape — the sink carried past a letter that does not touch the pair

G3 worker a450e, 2026-10-27 08:20Z (shared with G1's (U), whose six EV letters are of this shape). Prefix `xcLS1_t`. No `sorry`.

**The shape.** A letter of the hole-word that does not touch the hole is `Word.whiskerL (Obj.atom none) w` with `w` hole-free (the hole as
the idle LEFT whisker; on the hole-word side after the station's prefix strands). Its transport along `F` is the sink's whisker of the idle
transport of `w`, `whiskerNatLeft F (Word.transport F w)` (by the `whiskerL` equation of `Word.transport`, `(Obj.atom none).hom F = F`), and
for a hole-free `w` the transport along `F` is the SAME TERM as the transport along the identity (`rfl` on a concrete `w`), hence the unit swap
`unitSwapIso (homIdIso) (homIdIso) w.eval` (`Word.transport_id`); its unit removal is the `glueLNat true` square: `L`'s naturality at `w.eval`
and the idle unit swap under `U_I ⊗ −` (`Word.eraseNat w = Word.transport (𝟙 I) w`, again `rfl` on a concrete hole-free `w`). G4's brick is
`sinkBottomPast F w.eval = compNat slotKappaInv (compNat (blockInterchange F w.eval) (lunitNat w.eval))` (`sinkBottomPast_eq_compNat`).

**The lemma** `xcLS1_t_holeFree_sq F g ι ι'` (generic in the letter `g : R ⟶ R'` and in the unit constraints `ι : e ≅ U_R`, `ι' : e' ≅ U_{R'}`
of the idle strands): `sinkBottomPast F g` is the pasting of the transport square `whiskerNatLeft F (unitSwapIso ι ι' g)` and the erase
square, inverted (`squarePaste … .symm`), between the pair-grouping `κ⁻` (`slotKappaInv`) and the sink forms `xcLS1_tSinkBr`. Proof: the two
squares are the interchanger between the unit constraints (`xcLS1_t_whiskerNatLeft_unitSwapIso`, the left twin of `whiskerNatRight_unitSwapIso`;
`whiskerNatLeft_unitSwapIso`), `compNat_conj_upper/lower`, `compNat_unitSwap`, `compNat_sandwich`, and the unit constraints cancel
(`xcLS1_t_*_inv_hom`, inverse pairs two whiskers deep). The instance for letter 6 (`s7`): `xcLS1_tL6g_transport`, `xcLS1_tL6g_eraseNat`
(the explicit squares of the G4-shaped letter `xcLS1_tL6g = whiskerL (atom none) (xcLS1_tE7w)`), and the braid facts relating it to the
station's own letter `xcLS1_tL6` (`xcLS1_tL6_br_pair/_unit/_fired`), for `rebr_transport`/`rebr_eraseNat`. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory


section Cancel
variable {B : Type u} [Bicategory.{w, v} B]

/-! Cancellation of an inverse pair two whiskers deep (Mathlib's simp set stops at one). -/

theorem xcLS1_t_wlwl_inv_hom {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ≅ h') :
    f ◁ (g ◁ η.inv) ≫ f ◁ (g ◁ η.hom) = 𝟙 _ := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id]
theorem xcLS1_t_wlwl_inv_hom_assoc {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ≅ h') {z : a ⟶ d} (k : f ≫ g ≫ h' ⟶ z) :
    f ◁ (g ◁ η.inv) ≫ f ◁ (g ◁ η.hom) ≫ k = k := by
  rw [← Category.assoc, xcLS1_t_wlwl_inv_hom, Category.id_comp]
theorem xcLS1_t_wlwlwr_inv_hom {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ≅ h') (k : d ⟶ e) :
    f ◁ (g ◁ (η.inv ▷ k)) ≫ f ◁ (g ◁ (η.hom ▷ k)) = 𝟙 _ := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]
theorem xcLS1_t_wlwlwr_inv_hom_assoc {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ≅ h') (k : d ⟶ e) {z : a ⟶ e}
    (m : f ≫ g ≫ h' ≫ k ⟶ z) : f ◁ (g ◁ (η.inv ▷ k)) ≫ f ◁ (g ◁ (η.hom ▷ k)) ≫ m = m := by
  rw [← Category.assoc, xcLS1_t_wlwlwr_inv_hom, Category.id_comp]
theorem xcLS1_t_wrwr_inv_hom {a b c d : B} {h h' : a ⟶ b} (η : h ≅ h') (g : b ⟶ c) (k : c ⟶ d) :
    (η.inv ▷ g) ▷ k ≫ (η.hom ▷ g) ▷ k = 𝟙 _ := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight]
theorem xcLS1_t_wrwr_inv_hom_assoc {a b c d : B} {h h' : a ⟶ b} (η : h ≅ h') (g : b ⟶ c) (k : c ⟶ d) {z : a ⟶ d}
    (m : (h' ≫ g) ≫ k ⟶ z) : (η.inv ▷ g) ▷ k ≫ (η.hom ▷ g) ▷ k ≫ m = m := by
  rw [← Category.assoc, xcLS1_t_wrwr_inv_hom, Category.id_comp]
theorem xcLS1_t_wlwrwr_inv_hom {a b c d e : B} (f : a ⟶ b) {h h' : b ⟶ c} (η : h ≅ h') (g : c ⟶ d) (k : d ⟶ e) :
    (f ◁ (η.inv ▷ g)) ▷ k ≫ (f ◁ (η.hom ▷ g)) ▷ k = 𝟙 _ := by
  rw [← comp_whiskerRight, ← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, id_whiskerRight]
theorem xcLS1_t_wlwrwr_inv_hom_assoc {a b c d e : B} (f : a ⟶ b) {h h' : b ⟶ c} (η : h ≅ h') (g : c ⟶ d) (k : d ⟶ e) {z : a ⟶ e}
    (m : (f ≫ h' ≫ g) ≫ k ⟶ z) : (f ◁ (η.inv ▷ g)) ▷ k ≫ (f ◁ (η.hom ▷ g)) ▷ k ≫ m = m := by
  rw [← Category.assoc, xcLS1_t_wlwrwr_inv_hom, Category.id_comp]
theorem xcLS1_t_wlwr_inv_hom {a b c d : B} (f : a ⟶ b) {h h' : b ⟶ c} (η : h ≅ h') (k : c ⟶ d) :
    (f ◁ η.inv) ▷ k ≫ (f ◁ η.hom) ▷ k = 𝟙 _ := by
  rw [← comp_whiskerRight, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]
theorem xcLS1_t_wlwr_inv_hom_assoc {a b c d : B} (f : a ⟶ b) {h h' : b ⟶ c} (η : h ≅ h') (k : c ⟶ d) {z : a ⟶ d}
    (m : (f ≫ h') ≫ k ⟶ z) : (f ◁ η.inv) ▷ k ≫ (f ◁ η.hom) ▷ k ≫ m = m := by
  rw [← Category.assoc, xcLS1_t_wlwr_inv_hom, Category.id_comp]

end Cancel

section Generic
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The left twin of `whiskerNatRight_unitSwapIso`: `whiskerNatLeft f` of a unit swap is the inverse interchanger between the unit
constraints on the idle factor. -/
theorem xcLS1_t_whiskerNatLeft_unitSwapIso {X X' : B} (f : X ⟶ X') {Y Y' : B} {e : Y ⟶ Y} {e' : Y' ⟶ Y'} (ι : e ≅ 𝟙 Y) (ι' : e' ≅ 𝟙 Y')
    (g : Y ⟶ Y') :
    whiskerNatLeft f (unitSwapIso ι ι' g) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ι)) (𝟙 X' ⊗ₘ g) ≪≫ (blockInterchange f g).symm ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ g) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ι'.symm)) := by
  rw [whiskerNatLeft_eq_postNat, blockInterchange_eq_postNat, postNat_symm', postNat_whiskerLeft, postNat_whiskerRight]
  congr 1
  ext
  all_goals simp [unitSwapIso]

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- G4's fired `s7` (`xcLS1_tF6`) as a hole-free word over `Option B`. -/
abbrev xcLS1_tE7w (d : TwoDualizableData A) :=
Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some A)) (Word.whiskerL (Obj.atom (some d.dual)) (Word.comp (Word.comp (Word.comp (Word.comp
    (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.atom (some
    d.dual))))) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (((Obj.atom (some d.dual)).tensor (Obj.atom (some A))).tensor (Obj.atom (some
    d.dual))))) (Word.assocInv ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) (Obj.atom (some
    d.dual)))) (Word.whiskerR (Word.braid ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))) (Obj.atom
    (some d.dual)))) (Word.comp (Word.assoc ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))) ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))
    (Obj.atom (some d.dual))) (Word.comp (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some A)) (((Obj.atom (some d.dual)).tensor (Obj.atom (some A))).tensor
    (Obj.atom (some d.dual)))) (Word.whiskerL (Obj.atom (some d.dual)) (Word.whiskerL (Obj.atom (some A)) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (some
    A)) (Obj.atom (some d.dual))))))))))

/-- The G4-shaped hole-word for letter 6: the hole whiskered on the left of the fired letter. -/
abbrev xcLS1_tL6g (d : TwoDualizableData A) := Word.whiskerL (Obj.atom none) (xcLS1_tE7w d)


theorem xcLS1_tL6g_proper (d : TwoDualizableData A) : (xcLS1_tL6g d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tL6g_holes (d : TwoDualizableData A) : (xcLS1_tL6g d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The unit constraint of the eight idle strands after the pair at the end stations of letter 6. -/
abbrev xcLS1_tι6 (d : TwoDualizableData A) := Obj.homIdIso (A ⊗ d.dual) (xcLS1_tXh d)

/-- The transport of the G4-shaped letter 6 along the sink: the sink's whisker of the unit swap of `s7`. -/
theorem xcLS1_tL6g_transport (d : TwoDualizableData A) :
    Word.transport d.coevDual (xcLS1_tL6g d) = whiskerNatLeft d.coevDual (unitSwapIso (xcLS1_tι6 d) (xcLS1_tι6 d) (xcLS1_tE7 d)) := by
  show whiskerNatLeft d.coevDual (Word.transport d.coevDual (xcLS1_tE7w d)) = _
  rw [show Word.transport d.coevDual (xcLS1_tE7w d) = Word.transport (𝟙 (A ⊗ d.dual)) (xcLS1_tE7w d) from rfl, Word.transport_id]
  rfl

/-- The unit removal of the G4-shaped letter 6: `L_X`'s naturality at `s7` and the idle unit swap under `U_I ⊗ −`. -/
theorem xcLS1_tL6g_eraseNat (d : TwoDualizableData A) :
    Word.eraseNat (xcLS1_tL6g d) (xcLS1_tL6g_proper d) (xcLS1_tL6g_holes d) =
      α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tE7 d)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_tι6 d) (xcLS1_tι6 d) (xcLS1_tE7 d))) _ ≪≫ α_ _ _ _ := by
  show α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (xcLS1_tE7 d)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (Word.eraseNat (xcLS1_tE7w d) (xcLS1_tL6g_proper d).1 (Obj.holes_le_one _ rfl))) _ ≪≫ α_ _ _ _ = _
  rw [show Word.eraseNat (xcLS1_tE7w d) (xcLS1_tL6g_proper d).1 (Obj.holes_le_one _ rfl) = Word.transport (𝟙 (unitObj B)) (xcLS1_tE7w d) from rfl,
    Word.transport_id]
  rfl

omit [SymmetricMonoidalBicategory B] in
/-- `(squarePaste σ τ).symm = compNat σ.symm τ.symm`. -/
theorem xcLS1_t_squarePaste_symm {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    (squarePaste σ τ).symm = compNat σ.symm τ.symm := by
  ext; simp [squarePaste, compNat]

/-- The erase square of a hole whiskered on the left of a hole-free word, as a `compNat`. -/
theorem xcLS1_t_eraseSq_eq {R R' : B} (g : R ⟶ R') {e : R ⟶ R} {e' : R' ⟶ R'} (ι : e ≅ 𝟙 R) (ι' : e' ≅ 𝟙 R') :
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat g).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso ι ι' g)) _ ≪≫ α_ _ _ _ :
        ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit R) ≫ g ≅ (𝟙 (unitObj B) ⊗ₘ g) ≫ ((𝟙 (unitObj B) ⊗ₘ e') ≫ lunit R')) =
      (compNat (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso ι ι' g)).symm (lunitNat g)).symm := by
  ext; simp [compNat]

/-- **The hole-free letter shape**: the sink carried past a letter `g` that does not touch the pair (`sinkBottomPast`) is the pasting of the
transport of `U_u ⊗ g` (the sink's whisker of the unit swap) and its unit removal (`L`'s naturality at `g`), between the pair-grouping
`κ⁻` and the sink forms. Generic in the letter `g : R ⟶ R'` and the unit constraints `ι : e ≅ U_R`, `ι' : e' ≅ U_{R'}` of the idle strands. -/
theorem xcLS1_t_holeFree_sq {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R' : B} (g : R ⟶ R') {e : R ⟶ R} {e' : R' ⟶ R'}
    (ι : e ≅ 𝟙 R) (ι' : e' ≅ 𝟙 R') :
    sinkBottomPast F g =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (slotKappaInv y₁ y₂ g) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assocInv y₁ y₂ R)
        (whiskerLeftIso _ (xcLS1_tSinkBr F e' ι').symm ≪≫
          (squarePaste (whiskerNatLeft F (unitSwapIso ι ι' g))
            (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat g).symm ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso ι ι' g)) _ ≪≫ α_ _ _ _)).symm ≪≫
          whiskerRightIso (xcLS1_tSinkBr F e ι) _) ≪≫
      (α_ _ _ _).symm := by
  have hT : (whiskerNatLeft F (unitSwapIso ι ι' g)).symm =
      whiskerLeftIso (𝟙 (y₁ ⊗ y₂) ⊗ₘ g) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ι')) ≪≫ blockInterchange F g ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ι)).symm (𝟙 (unitObj B) ⊗ₘ g) := by
    rw [xcLS1_t_whiskerNatLeft_unitSwapIso]; ext; simp
  rw [sinkBottomPast_eq_compNat]
  show compNat (slotKappaInv y₁ y₂ g) (compNat (blockInterchange F g) (lunitNat g)) = compNat (slotKappaInv y₁ y₂ g) _
  congr 1
  rw [xcLS1_t_eraseSq_eq, xcLS1_t_squarePaste_symm, Iso.symm_symm_eq, hT, whiskerNatLeft_unitSwapIso, compNat_conj_upper,
    compNat_conj_lower, compNat_unitSwap, compNat_sandwich]
  unfold xcLS1_tSinkBr tlWhisk
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [whiskerLeft_inv_hom_whiskerRight_assoc, xcLS1_t_wlwl_inv_hom_assoc, xcLS1_t_wlwlwr_inv_hom_assoc, xcLS1_t_wrwr_inv_hom_assoc,
    xcLS1_t_wlwrwr_inv_hom_assoc, xcLS1_t_wlwr_inv_hom, Category.comp_id]

end
end TwoDualizableData
end Cattrace
