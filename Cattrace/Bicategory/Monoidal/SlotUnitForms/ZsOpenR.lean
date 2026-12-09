import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcrossW
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpenLift
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TlCompPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossAboveNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Lift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxOverTNest
/-! # The zsopen core of the RIGHT identity's slot step (G4's `g1eRAStg37A`): core forms and the core identity

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms`. The closed slot `Zs = T_A ⊗ U_{A*}` on the pair `(A, A*)`
crossing `⟦z ▷ (A A*)⟧` with the rest `T` (`slotAcrossCrossW`), against its opening `slotBoxLower ≪≫ lowerTriangleOpen` into
the canonical events `C_5` (the source `d.coev` at the bottom) and `E_6` (the sink `d.ev` under `U_A`) carried across by
the bricks `sinkAcrossCrossAbove` and `srcAcrossWL₀''`. Everything is read in CORE FORM: the pass of a 1-cell on the
bundle through the three letters `a• ; b ⊗ U ; a` of the block crossing is `crossNat (𝟙 z) e (𝟙 T)`
(`= Word.transport e (crossWordW z T)`), whose composition law is `Word.transport_comp` and whose naturality is
`Word.transport_natural`. This part: `slotAcrossCrossW_eq_crossNat` (the slot cell is `crossNat (𝟙 z) Z (𝟙 T)` conjugated
by the nesting letters: `tensorLeftComp₃`, `whiskerLeftEquivUnit (assocUnit)`, `tensorIdRight`, `assocUnit`).

II (G3): the core identity `TwoDualizableData.zsOpenR_core'` (H'). The slot cell and the two bricks are written as `compNat`
pastings along the three letters `N₀ ; bc ; N₁` of the crossing `crossNest` (`slotAcrossCrossW_eq_compNat`,
`sinkAcrossCrossAbove_eq_compNat`, `srcAcrossWL₀''_symm_eq_compNat`, with the entry and exit squares `slotEntry`/`slotExit`,
`sinkEntry`/`sinkExit`, `srcEntry`/`srcExit`), assembled by the generic `paste_assembly`; the three letter identities are [N₀]
`zsOpenR_entry` (the unnesting at `T` under `U_{A*} ⊗ −` is the entry squares: `U_{A*} ⊗ −` of the base [N₀₀] `zsOpenR_entry₀`,
whose sink half `zsOpenR_entry_sink` and source half `zsOpenR_entry_src` cancel the unit `nestUnitR` of the re-nesting), [bc]
`squarePaste_crossNat_eq` (the transport of a composite) and [N₁] `zsOpenR_exit` (the exit squares and the unnesting at `A* ⊗ T`).
Generic tools: `srcBottomPast_inv_inv_unit`, `whiskerLeftEquivUnit_nest_inv`, the `tlComp₂₂` conversions of the entry squares and
the pseudofunctor laws of `TlCompPaste`. [N₁] `zsOpenR_exit` and its helpers are by G1's worker: `Cell.eval_whiskerL_hom`,
`Cell.eval_idComp_hom`, `Cell.eval_whiskerLId_hom`, `Cell.eval_assocUnit_inv`, `hcTgt_inv_tensorIdRight_tensorRightComp_inv`,
`MonoidalBicategory.tlWhisk_hom`, `map₂_id_prod_associator_inv'`, `regroupCancel_eq_sinkNestCounitF`, `sinkUnregroup_eq_sinkRegroupInv`
and the sink letter `sinkExit_hom_comp_eq` (the route: `assocNat_natural₃`, `sinkUnregroup = sinkRegroupInv ≪≫ α⁻¹` via
`regroupCancel = sinkNestCounitF`, `tensorLeftComp_assoc`, the fuse law of `hcTgt`, the `a ⊣ a•` triangle, two interchanges). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

example {Y Z : B} {a a' : Y ⟶ Z} (h : a ≅ a') (W : B) : tensorRightIso₁₁ h W = trWhisk h W := rfl

example {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V} (h : a ≫ b ≅ a' ≫ b') (W : B) :
    trComp₂₂ h W = tensorRightComp a b W ≪≫ trWhisk h W ≪≫ (tensorRightComp a' b' W).symm := rfl

/-- The slot cell `slotAcrossCrossW z Z T` in core form: `crossNat (𝟙 z) Z (𝟙 T)` (the pass of the box `Z ⊗ U_T` under
`U_z ⊗ −` through `a• ; b ⊗ U ; a`) conjugated by the nesting letters — the tensorator `tensorLeftComp₃` and the unit
`a ⊙ a• ≅ U` under `U_z ⊗ −` before, the unit constraint `tensorIdRight` and the unit `U ≅ a ⊙ a•` after. -/
theorem slotAcrossCrossW_eq_crossNat {y₁ y₂ : B} (z : B) (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (T : B) :
    slotAcrossCrossW z Z T =
      whiskerRightIso (tensorLeftComp₃ z (assocInv y₁ y₂ T) (Z ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).symm
          ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
            (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T))) ≪⊗≫
        whiskerLeftIso ((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 z ⊗ₘ (Z ⊗ₘ 𝟙 T)))
          (whiskerRightIso (whiskerLeftEquivUnit z (assocUnit y₁ y₂ T)).symm
            (assocInv z (y₁ ⊗ y₂) T ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T)))) ≪⊗≫
        whiskerLeftIso (𝟙 z ⊗ₘ assocInv y₁ y₂ T)
          (whiskerRightIso (crossNat (𝟙 z) Z (𝟙 T)) (assoc y₁ y₂ (z ⊗ T))) ≪⊗≫
        whiskerLeftIso ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
            assoc (y₁ ⊗ y₂) z T)
          (whiskerRightIso (tensorIdRight Z z T) (assoc y₁ y₂ (z ⊗ T))) ≪⊗≫
        whiskerLeftIso ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
            assoc (y₁ ⊗ y₂) z T)
          (whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ (z ⊗ T)) (Z ⊗ₘ 𝟙 (z ⊗ T)))
            (assoc y₁ y₂ (z ⊗ T))) ≪⊗≫
        Iso.refl _ := by
  have hb : tensorRightComp (𝟙 z ⊗ₘ Z) (braid z (y₁ ⊗ y₂)) T ≪≫ tensorRightIso₁₁ (braidNat (𝟙 z) Z) T ≪≫
      (tensorRightComp (braid z (y₁ ⊗ y₂)) (Z ⊗ₘ 𝟙 z) T).symm = whiskerNatRight (braidNat (𝟙 z) Z) (𝟙 T) :=
    trComp₂₂_eq_whiskerNatRight (braidNat (𝟙 z) Z) T
  rw [slotAcrossCrossW, hb]
  ext
  simp only [crossNat, compNat, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

section Sink

/-! ### The sink brick `sinkAcrossCrossAbove` in core form -/

variable (z w : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r T : B)

/-- The transport core of G4's sink brick is the pass of the sink `U_w ⊗ E_6` through the five letters of the generated
crossing: the naturality of the nesting letter `U_z ⊗ a•` under `U_z ⊗ −` (`whiskerNatLeft`), the three letters of the block
crossing (`crossNat`-shaped) and the naturality of the closing letter `a` — `Word.transport` evaluated on the concrete word. -/
theorem sinkAcrossCrossAboveTr_eq :
    sinkAcrossCrossAboveTr z w F r T =
      compNat (whiskerNatLeft (𝟙 z) (assocInvNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 T)))
        (compNat (assocInvNat (𝟙 z) (𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) (𝟙 T))
          (compNat (whiskerNatRight (braidNat (𝟙 z) (𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r))) (𝟙 T))
            (compNat (assocNat (𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) (𝟙 z) (𝟙 T))
              (assocNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 z ⊗ₘ 𝟙 T))))) := rfl

/-- The middle three letters of `sinkAcrossCrossAboveTr` are `crossNat (𝟙 z) (U_w ⊗ E_6) (𝟙 T)` (regrouping the pastes). -/
theorem sinkAcrossCrossAboveTr_eq_crossNat :
    sinkAcrossCrossAboveTr z w F r T =
      compNat (whiskerNatLeft (𝟙 z) (assocInvNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 T)))
        (Iso.refl _ ≪⊗≫
          compNat (crossNat (𝟙 z) (𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) (𝟙 T))
            (assocNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 z ⊗ₘ 𝟙 T)) ≪⊗≫
          Iso.refl _) := by
  rw [sinkAcrossCrossAboveTr_eq, crossNat]
  congr 1
  ext
  simp only [compNat_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

end Sink

section Source

/-! ### The source brick in core form -/

/-- `srcAcrossCore h₁ h₇` is the pass `crossNat evZ evW (𝟙 T)` of the tensored event through the block crossing, conjugated by
the end cells `h₁`, `h₇` (the pastes regrouped, `compNat_assoc`). -/
theorem srcAcrossCore_eq_crossNat {Z Z' W W' T Zn Zn' Zm Zm' : B} {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E' : W ⊗ (Z ⊗ T) ⟶ Zn'}
    {F : Zm ⟶ Z' ⊗ (W' ⊗ T)} {F' : W' ⊗ (Z' ⊗ T) ⟶ Zm'} {ev₀ : Zn ⟶ Zm} {evZ : Z ⟶ Z'} {evW : W ⟶ W'} {ev₁ : Zn' ⟶ Zm'}
    (h₁ : ev₀ ≫ F ≅ E ≫ (evZ ⊗ₘ (evW ⊗ₘ 𝟙 T))) (h₇ : (evW ⊗ₘ (evZ ⊗ₘ 𝟙 T)) ≫ F' ≅ E' ≫ ev₁) :
    srcAcrossCore h₁ h₇ =
      (Iso.refl _ ≪⊗≫ compNat h₁ (compNat (crossNat evZ evW (𝟙 T)) h₇) ≪⊗≫ Iso.refl _).symm := by
  rw [srcAcrossCore, crossNat]
  congr 1
  ext
  simp only [compNat_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

end Source

section Assembly

/-! ### The slot side: the opening of the box moves through the slot cell, the composite box splits -/

/-- The slot cell is natural in the box: `slotIso e T` under `U_z ⊗ −` before the crossing is `slotIso e (z ⊗ T)` after it
(`slotAcrossCrossW_natural` at `e.hom`). -/
theorem slotAcrossCrossW_slotIso {y₁ y₂ : B} (z : B) {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') (T : B) :
    (tlWhisk z (slotIso e T)).hom ▷
        ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
          (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T))) ≫ (slotAcrossCrossW z Z' T).hom =
      (slotAcrossCrossW z Z T).hom ≫
        ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
          (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T))) ◁ (slotIso e (z ⊗ T)).hom := by
  have h := slotAcrossCrossW_natural y₁ y₂ z T e.hom
  simpa only [tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, slotIso_hom_eq_slotCell] using h

/-- The composition law of the block-crossing transport (`Word.transport_comp` on `crossWordW`). -/
theorem crossNat_comp_W (Z T : B) {W W' W'' : B} (e₁ : W ⟶ W') (e₂ : W' ⟶ W'') :
    crossNat (𝟙 Z) (e₁ ≫ e₂) (𝟙 T) =
      whiskerRightIso (Obj.homComp e₁ e₂ (Obj.tensor (Obj.atom (some Z)) (Obj.tensor (Obj.atom none) (Obj.atom (some T)))))
          (blockCross Z W'' T) ≪≫
        squarePaste (crossNat (𝟙 Z) e₁ (𝟙 T)) (crossNat (𝟙 Z) e₂ (𝟙 T)) ≪≫
        whiskerLeftIso (blockCross Z W T)
          (Obj.homComp e₁ e₂ (Obj.tensor (Obj.atom none) (Obj.tensor (Obj.atom (some Z)) (Obj.atom (some T))))).symm := by
  rw [← transport_crossWordW, ← transport_crossWordW, ← transport_crossWordW]
  exact Word.transport_comp e₁ e₂ (crossWordW Z T)

/-- The composition constraint of the hole-filling at the crossing's source shape, explicitly. -/
theorem homComp_crossSrc (Z T : B) {W W' W'' : B} (e₁ : W ⟶ W') (e₂ : W' ⟶ W'') :
    Obj.homComp e₁ e₂ (Obj.tensor (Obj.atom (some Z)) (Obj.tensor (Obj.atom none) (Obj.atom (some T)))) =
      (tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z)).symm
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (e₁ ≫ e₂)) (λ_ (𝟙 T)).symm) ≪≫
            (tensorFun B).mapComp (e₁ ×ₘ 𝟙 T) (e₂ ×ₘ 𝟙 T))) ≪≫
        (tensorFun B).mapComp (𝟙 Z ×ₘ (e₁ ⊗ₘ 𝟙 T)) (𝟙 Z ×ₘ (e₂ ⊗ₘ 𝟙 T)) := rfl

theorem homComp_crossTgt (Z T : B) {W W' W'' : B} (e₁ : W ⟶ W') (e₂ : W' ⟶ W'') :
    Obj.homComp e₁ e₂ (Obj.tensor (Obj.atom none) (Obj.tensor (Obj.atom (some Z)) (Obj.atom (some T)))) =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (e₁ ≫ e₂))
          ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z)).symm (λ_ (𝟙 T)).symm) ≪≫
            (tensorFun B).mapComp (𝟙 Z ×ₘ 𝟙 T) (𝟙 Z ×ₘ 𝟙 T))) ≪≫
        (tensorFun B).mapComp (e₁ ×ₘ (𝟙 Z ⊗ₘ 𝟙 T)) (e₂ ×ₘ (𝟙 Z ⊗ₘ 𝟙 T)) := rfl

end Assembly

omit [SymmetricMonoidalBicategory B] in
/-- `Iso.refl ≪⊗≫ X ≪⊗≫ Iso.refl` with the endpoints of `X` is `X`. -/
theorem bicatIsoComp_refl_refl {a b : B} {f g : a ⟶ b} (X : f ≅ g) :
    (Iso.refl f ≪⊗≫ X ≪⊗≫ Iso.refl g) = X := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
  bicategory

noncomputable section

section Cells
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

theorem Cell.eval_trans_hom {s t : Obj B} {w₁ w₂ w₃ : Word s t} (c : Cell w₁ w₂) (c' : Cell w₂ w₃) :
    (Cell.trans c c').eval.hom = c.eval.hom ≫ c'.eval.hom := rfl
theorem Cell.eval_trans_inv {s t : Obj B} {w₁ w₂ w₃ : Word s t} (c : Cell w₁ w₂) (c' : Cell w₂ w₃) :
    (Cell.trans c c').eval.inv = c'.eval.inv ≫ c.eval.inv := rfl
theorem Cell.eval_symm_hom {s t : Obj B} {w₁ w₂ : Word s t} (c : Cell w₁ w₂) : (Cell.symm c).eval.hom = c.eval.inv := rfl
theorem Cell.eval_symm_inv {s t : Obj B} {w₁ w₂ : Word s t} (c : Cell w₁ w₂) : (Cell.symm c).eval.inv = c.eval.hom := rfl
theorem Cell.eval_compL_hom {r s t : Obj B} (u : Word r s) {w₁ w₂ : Word s t} (c : Cell w₁ w₂) :
    (Cell.compL u c).eval.hom = u.eval ◁ c.eval.hom := rfl
theorem Cell.eval_compL_inv {r s t : Obj B} (u : Word r s) {w₁ w₂ : Word s t} (c : Cell w₁ w₂) :
    (Cell.compL u c).eval.inv = u.eval ◁ c.eval.inv := rfl
theorem Cell.eval_compR_hom {s t r : Obj B} {w₁ w₂ : Word s t} (c : Cell w₁ w₂) (u : Word t r) :
    (Cell.compR c u).eval.hom = c.eval.hom ▷ u.eval := rfl
theorem Cell.eval_compR_inv {s t r : Obj B} {w₁ w₂ : Word s t} (c : Cell w₁ w₂) (u : Word t r) :
    (Cell.compR c u).eval.inv = c.eval.inv ▷ u.eval := rfl
theorem Cell.eval_compAssoc_hom {s t r q : Obj B} (u : Word s t) (v : Word t r) (w : Word r q) :
    (Cell.compAssoc u v w).eval.hom = (α_ u.eval v.eval w.eval).hom := rfl
theorem Cell.eval_compAssoc_inv {s t r q : Obj B} (u : Word s t) (v : Word t r) (w : Word r q) :
    (Cell.compAssoc u v w).eval.inv = (α_ u.eval v.eval w.eval).inv := rfl
theorem Cell.eval_whiskerLComp_hom (p : Obj B) {s t r : Obj B} (u : Word s t) (v : Word t r) :
    (Cell.whiskerLComp p u v).eval.hom = (tensorLeftComp p.eval u.eval v.eval).hom := rfl
theorem Cell.eval_whiskerLComp_inv (p : Obj B) {s t r : Obj B} (u : Word s t) (v : Word t r) :
    (Cell.whiskerLComp p u v).eval.inv = (tensorLeftComp p.eval u.eval v.eval).inv := rfl
theorem Cell.eval_whiskerL_hom (p : Obj B) {s t : Obj B} {w₁ w₂ : Word s t} (c : Cell w₁ w₂) :
    (Cell.whiskerL p c).eval.hom = (tlIso p.eval c.eval).hom := rfl
theorem Cell.eval_idComp_hom {s t : Obj B} (w : Word s t) :
    (Cell.idComp w).eval.hom = (λ_ w.eval).hom := rfl
theorem Cell.eval_whiskerLId_hom (p s : Obj B) :
    (Cell.whiskerLId p s).eval.hom = ((MonoidalBicategory.tensorFun B).mapId (p.eval, s.eval)).hom := rfl
theorem Cell.eval_assocUnit_inv (s t r : Obj B) :
    (Cell.assocUnit s t r).eval.inv = (MonoidalBicategory.assocUnit s.eval t.eval r.eval).inv := rfl

end Cells

section Crossings
variable (z : B)

/-- The generated crossing `⟦z ▷ (y₁ y₂)⟧_T` with its nesting letters `U_z ⊗ a•` before and `a` after (G4's `crossRA`). -/
abbrev crossNest (y₁ y₂ T : B) : z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ y₁ ⊗ (y₂ ⊗ (z ⊗ T)) :=
  (((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
    (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T))

/-- `crossNest` bracketed as its three letters `N₀ ; bc ; N₁`. -/
def crossNestAssoc (y₁ y₂ T : B) :
    crossNest z y₁ y₂ T ≅ ((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ blockCross z (y₁ ⊗ y₂) T) ≫ assoc y₁ y₂ (z ⊗ T) :=
  Iso.refl _ ≪⊗≫ Iso.refl _

/-- The long crossing `⟦z ▷ (w y₁ y₂ r)⟧_T` with the nesting letters of the four-strand bundle, as the bricks write it. -/
abbrev longCross (w y₁ y₂ r T : B) : z ⊗ (w ⊗ (y₁ ⊗ (y₂ ⊗ (r ⊗ T)))) ⟶ w ⊗ (y₁ ⊗ (y₂ ⊗ (r ⊗ (z ⊗ T)))) :=
  (((𝟙 z ⊗ₘ ((𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) ≫ assocInv w (y₁ ⊗ (y₂ ⊗ r)) T)) ≫
        assocInv z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ≫ (braid z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) ⊗ₘ 𝟙 T)) ≫
    (assoc (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) z T ≫ (assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T) ≫
      (𝟙 w ⊗ₘ (assoc y₁ (y₂ ⊗ r) (z ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (z ⊗ T))))))

/-- `longCross` bracketed as its three letters `N₀' ; bc' ; N₁'`. -/
def longCrossAssoc (w y₁ y₂ r T : B) :
    longCross z w y₁ y₂ r T ≅
      ((𝟙 z ⊗ₘ ((𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) ≫ assocInv w (y₁ ⊗ (y₂ ⊗ r)) T)) ≫
          blockCross z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ≫
        (assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T) ≫ (𝟙 w ⊗ₘ (assoc y₁ (y₂ ⊗ r) (z ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (z ⊗ T))))) :=
  Iso.refl _ ≪⊗≫ Iso.refl _

end Crossings

section Slot
variable {y₁ y₂ : B} (z : B) (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (T : B)

/-- The slot cell's square at the nesting letter `U_z ⊗ a•`: the slot under `U_z ⊗ −` split by the tensorator, the unit
`a ⊙ a• ≅ U` under `U_z ⊗ −` cancelled. -/
def slotEntry :
    (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫ (𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≅
      (𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 z ⊗ₘ (Z ⊗ₘ 𝟙 T)) :=
  whiskerRightIso (tensorLeftComp₃ z (assocInv y₁ y₂ T) (Z ⊗ₘ 𝟙 T) (assoc y₁ y₂ T)).symm
      (𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≪⊗≫
    whiskerLeftIso ((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ (𝟙 z ⊗ₘ (Z ⊗ₘ 𝟙 T)))
      (whiskerLeftEquivUnit z (assocUnit y₁ y₂ T)).symm ≪⊗≫ Iso.refl _

/-- The slot cell's square at the closing letter `a`: the unit constraint `tensorIdRight` and the unit `U ≅ a ⊙ a•`
inserted. -/
def slotExit :
    (Z ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T)) ≫ assoc y₁ y₂ (z ⊗ T) ≅
      assoc y₁ y₂ (z ⊗ T) ≫ (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) :=
  whiskerRightIso (tensorIdRight Z z T) (assoc y₁ y₂ (z ⊗ T)) ≪⊗≫
    whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ (z ⊗ T)) (Z ⊗ₘ 𝟙 (z ⊗ T)))
      (assoc y₁ y₂ (z ⊗ T)) ≪⊗≫ Iso.refl _

/-- The slot cell as the pasting of its three letter squares (`slotAcrossCrossW_eq_crossNat` regrouped). -/
theorem slotAcrossCrossW_eq_compNat :
    slotAcrossCrossW z Z T =
      whiskerLeftIso (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) (crossNestAssoc z y₁ y₂ T) ≪≫
        compNat (compNat (slotEntry z Z T) (crossNat (𝟙 z) Z (𝟙 T))) (slotExit z Z T) ≪≫
        whiskerRightIso (crossNestAssoc z y₁ y₂ T).symm
          (assocInv y₁ y₂ (z ⊗ T) ≫ (Z ⊗ₘ 𝟙 (z ⊗ T)) ≫ assoc y₁ y₂ (z ⊗ T)) := by
  rw [slotAcrossCrossW_eq_crossNat]
  ext
  simp only [slotEntry, slotExit, crossNestAssoc, compNat, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Slot

section Sink
variable {y₁ y₂ : B} (z w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r T : B)

/-- The bookkeeping of the sink brick is the tensorator merging the two nesting letters under `z`, with associators
(G2's `sinkAcrossCrossAboveRebr_cell` evaluated). -/
theorem sinkAcrossCrossAboveRebr_eq_tlc :
    sinkAcrossCrossAboveRebr z w y₁ y₂ r T =
      Iso.refl _ ≪⊗≫
        whiskerRightIso
          (tensorLeftComp z (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T))
            (assocInv w (y₁ ⊗ (y₂ ⊗ r)) T))
          (assocInv z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T ≫ ((braid z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) ⊗ₘ 𝟙 T) ≫
            (assoc (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) z T ≫ (assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T) ≫
              (𝟙 w ⊗ₘ (assoc y₁ (y₂ ⊗ r) (z ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (z ⊗ T)))))))) ≪⊗≫ Iso.refl _ := by
  rw [sinkAcrossCrossAboveRebr_cell]
  ext
  erw [Cell.eval_trans_hom]
  simp only [Cell.eval_trans_hom, Cell.eval_symm_hom, Cell.eval_compL_hom,
    Cell.eval_compR_hom, Cell.eval_compAssoc_hom, Cell.eval_compAssoc_inv,
    Cell.eval_whiskerLComp_hom]
  dsimp only [Word.eval, Obj.eval]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerRightIso_hom,
    ]
  bicategory

/-- The sink brick's square at the nesting letter `U_z ⊗ a•`: the regrouping of the sink under `z`, `w`, the
tensorators, the naturality of `a•` at the block sink under `U_z ⊗ −`, and the tensorator merging the two nesting
letters under `z` (the bookkeeping). -/
def sinkEntry :
    (𝟙 z ⊗ₘ (𝟙 w ⊗ₘ (assocInv y₁ y₂ (r ⊗ T) ≫ (F ⊗ₘ 𝟙 (r ⊗ T)) ≫ lunit (r ⊗ T)))) ≫ (𝟙 z ⊗ₘ assocInv w r T) ≅
      (𝟙 z ⊗ₘ ((𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) ≫ assocInv w (y₁ ⊗ (y₂ ⊗ r)) T)) ≫
        (𝟙 z ⊗ₘ ((𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) ⊗ₘ 𝟙 T)) :=
  whiskerRightIso
      (tlWhisk z (tlWhisk w (sinkRegroup F r T) ≪≫
        (tensorLeftComp w ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)
          ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T)).symm) ≪≫
        (tensorLeftComp z (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T))
          (𝟙 w ⊗ₘ ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T))).symm)
      (𝟙 z ⊗ₘ assocInv w r T) ≪⊗≫
    whiskerLeftIso (𝟙 z ⊗ₘ (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)))
      (whiskerNatLeft (𝟙 z) (assocInvNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 T))) ≪⊗≫
    whiskerRightIso
      (tensorLeftComp z (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T))
        (assocInv w (y₁ ⊗ (y₂ ⊗ r)) T))
      (𝟙 z ⊗ₘ ((𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) ⊗ₘ 𝟙 T)) ≪⊗≫ Iso.refl _

/-- The sink brick's square at the closing letter `a`: the naturality of `a` at the block sink under `w`, the unit
constraint, `sinkUnregroup` and the tensorator under `w`. -/
def sinkExit :
    ((𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T)) ≫ assoc w r (z ⊗ T) ≅
      (assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T) ≫
          (𝟙 w ⊗ₘ (assoc y₁ (y₂ ⊗ r) (z ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (z ⊗ T))))) ≫
        (𝟙 w ⊗ₘ (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T)))) :=
  assocNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 z ⊗ₘ 𝟙 T) ≪⊗≫
    whiskerLeftIso (assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T))
      (tlWhisk w (tensorIdRight (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) z T ≪≫ sinkUnregroup F r (z ⊗ T)) ≪≫
        (tensorLeftComp w (assoc y₁ (y₂ ⊗ r) (z ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (z ⊗ T)))
          (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T)))).symm) ≪⊗≫ Iso.refl _

/-- The sink brick as the pasting of its three letter squares. -/
theorem sinkAcrossCrossAbove_eq_compNat :
    sinkAcrossCrossAbove z w F r T =
      whiskerLeftIso (𝟙 z ⊗ₘ (𝟙 w ⊗ₘ (assocInv y₁ y₂ (r ⊗ T) ≫ (F ⊗ₘ 𝟙 (r ⊗ T)) ≫ lunit (r ⊗ T))))
          (crossNestAssoc z w r T) ≪≫
        compNat (compNat (sinkEntry z w F r T)
            (crossNat (𝟙 z) (𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) (𝟙 T)))
          (sinkExit z w F r T) ≪≫
        whiskerRightIso (longCrossAssoc z w y₁ y₂ r T).symm
          (𝟙 w ⊗ₘ (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T)))) := by
  rw [sinkAcrossCrossAbove, sinkAcrossCrossAboveTr_eq_crossNat, sinkAcrossCrossAboveRebr_eq_tlc]
  ext
  simp only [sinkEntry, sinkExit, crossNestAssoc, longCrossAssoc, compNat, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (tlWhisk z (tlWhisk w (sinkRegroup F r T) ≪≫ (tensorLeftComp w ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T)).symm) ≪≫ (tensorLeftComp z (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) (𝟙 w ⊗ₘ ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T))).symm).hom ▷ ((((𝟙 z ⊗ₘ assocInv w r T) ≫ assocInv z (w ⊗ r) T) ≫ (braid z (w ⊗ r) ⊗ₘ 𝟙 T)) ≫ (assoc (w ⊗ r) z T ≫ assoc w r (z ⊗ T))) ⊗≫ (𝟙 z ⊗ₘ (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T))) ◁ ((whiskerNatLeft (𝟙 z) (assocInvNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 T))).hom ▷ ((blockCross z (w ⊗ r) T) ≫ assoc w r (z ⊗ T))) ⊗≫
          (((𝟙 z ⊗ₘ (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T))) ≫ (𝟙 z ⊗ₘ assocInv w (y₁ ⊗ (y₂ ⊗ r)) T)) ◁ ((crossNat (𝟙 z) (𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) (𝟙 T)).hom ▷ assoc w r (z ⊗ T) ≫ (α_ (blockCross z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ((𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T)) (assoc w r (z ⊗ T))).hom ≫ (blockCross z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ◁ (assocNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 z ⊗ₘ 𝟙 T)).hom ≫ (blockCross z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ◁ (assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T) ◁ (tlWhisk w (tensorIdRight (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) z T ≪≫ sinkUnregroup F r (z ⊗ T)) ≪≫ (tensorLeftComp w (assoc y₁ (y₂ ⊗ r) (z ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (z ⊗ T))) (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T)))).symm).hom)) ≫ (tensorLeftComp z (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) (assocInv w (y₁ ⊗ (y₂ ⊗ r)) T)).hom ▷ ((blockCross z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ≫ (assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T) ≫ ((𝟙 w ⊗ₘ (assoc y₁ (y₂ ⊗ r) (z ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (z ⊗ T)))) ≫ (𝟙 w ⊗ₘ (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T)))))))) ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (tlWhisk z (tlWhisk w (sinkRegroup F r T) ≪≫ (tensorLeftComp w ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T) ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T)).symm) ≪≫ (tensorLeftComp z (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) (𝟙 w ⊗ₘ ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T))).symm).hom ▷ ((((𝟙 z ⊗ₘ assocInv w r T) ≫ assocInv z (w ⊗ r) T) ≫ (braid z (w ⊗ r) ⊗ₘ 𝟙 T)) ≫ (assoc (w ⊗ r) z T ≫ assoc w r (z ⊗ T))) ⊗≫ (𝟙 z ⊗ₘ (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T))) ◁ ((whiskerNatLeft (𝟙 z) (assocInvNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 T))).hom ▷ ((blockCross z (w ⊗ r) T) ≫ assoc w r (z ⊗ T))) ⊗≫
          ((tensorLeftComp z (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) (assocInv w (y₁ ⊗ (y₂ ⊗ r)) T)).hom ▷ (((𝟙 z ⊗ₘ ((𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) ⊗ₘ 𝟙 T)) ≫ (blockCross z (w ⊗ r) T)) ≫ assoc w r (z ⊗ T)) ≫ (𝟙 z ⊗ₘ ((𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) ≫ assocInv w (y₁ ⊗ (y₂ ⊗ r)) T)) ◁ ((crossNat (𝟙 z) (𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) (𝟙 T)).hom ▷ assoc w r (z ⊗ T) ≫ (α_ (blockCross z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ((𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T)) (assoc w r (z ⊗ T))).hom ≫ (blockCross z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ◁ (assocNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 z ⊗ₘ 𝟙 T)).hom ≫ (blockCross z (w ⊗ (y₁ ⊗ (y₂ ⊗ r))) T) ◁ (assoc w (y₁ ⊗ (y₂ ⊗ r)) (z ⊗ T) ◁ (tlWhisk w (tensorIdRight (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) z T ≪≫ sinkUnregroup F r (z ⊗ T)) ≪≫ (tensorLeftComp w (assoc y₁ (y₂ ⊗ r) (z ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (z ⊗ T))) (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T)))).symm).hom))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    whiskerLeft_comp, comp_whiskerRight]
        bicategory

end Sink

section Source
variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ T : B)

/-- The source brick's (inverse) square at the nesting letter `U_Z ⊗ a•`: `srcAcrossWL1F` at `a•` with the engine's
tensorator `tensorLeftComp z₁` on the nesting letters. -/
def srcEntry :
    (𝟙 Z ⊗ₘ srcAt S (W₁ ⊗ (W₂ ⊗ T))) ≫
        (𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T) ≫ assocInv z₂ (W₁ ⊗ W₂) T)) ≫
          assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T)) ≅
      (𝟙 Z ⊗ₘ assocInv W₁ W₂ T) ≫ (𝟙 Z ⊗ₘ (srcAt S (W₁ ⊗ W₂) ⊗ₘ 𝟙 T)) :=
  whiskerLeftIso (𝟙 Z ⊗ₘ srcAt S (W₁ ⊗ (W₂ ⊗ T)))
      (tlWhisk Z ((α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T) (assocInv z₂ (W₁ ⊗ W₂) T))
          (assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T))).symm ≪≫
    srcAcrossWL1F S Z (W₁ ⊗ W₂) T (assocInv W₁ W₂ T)

/-- The source brick's (inverse) square at the closing letter `a`: `srcAcrossWL7F` at `a` with the engine's tensorator
`tensorLeftComp z₁` on the re-nesting letters. -/
def srcExit :
    (srcAt S (W₁ ⊗ W₂) ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫
        (assoc z₁ (z₂ ⊗ (W₁ ⊗ W₂)) (Z ⊗ T) ≫
          (𝟙 z₁ ⊗ₘ (assoc z₂ (W₁ ⊗ W₂) (Z ⊗ T) ≫ (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T))))) ≅
      assoc W₁ W₂ (Z ⊗ T) ≫ srcAt S (W₁ ⊗ (W₂ ⊗ (Z ⊗ T))) :=
  whiskerLeftIso (srcAt S (W₁ ⊗ W₂) ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T))
      (α_ _ _ _ ≪≫ whiskerLeftIso (assoc z₁ (z₂ ⊗ (W₁ ⊗ W₂)) (Z ⊗ T))
        (tensorLeftComp z₁ (assoc z₂ (W₁ ⊗ W₂) (Z ⊗ T)) (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T)))).symm ≪≫
    srcAcrossWL7F S Z (W₁ ⊗ W₂) T (assoc W₁ W₂ (Z ⊗ T))

/-- The inverse source brick as the pasting of its three letter squares. -/
theorem srcAcrossWL₀''_symm_eq_compNat :
    (srcAcrossWL₀'' S Z W₁ W₂ T).symm =
      whiskerLeftIso (𝟙 Z ⊗ₘ srcAt S (W₁ ⊗ (W₂ ⊗ T))) (longCrossAssoc Z z₁ z₂ W₁ W₂ T) ≪≫
        compNat (compNat (srcEntry S Z W₁ W₂ T) (crossNat (𝟙 Z) (srcAt S (W₁ ⊗ W₂)) (𝟙 T)))
          (srcExit S Z W₁ W₂ T) ≪≫
        whiskerRightIso (crossNestAssoc Z W₁ W₂ T).symm (srcAt S (W₁ ⊗ (W₂ ⊗ (Z ⊗ T)))) := by
  rw [srcAcrossWL₀'', srcAcrossWL₀', srcAcrossWLF₀, srcAcrossCore_eq_crossNat]
  ext
  simp only [srcEntry, srcExit, crossNestAssoc, longCrossAssoc, compNat, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ (srcAt S (W₁ ⊗ (W₂ ⊗ T)))) ≫ ((𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T) ≫ assocInv z₂ (W₁ ⊗ W₂) T)) ≫ assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T)) ≫ (blockCross Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T))) ◁ (α_ (assoc z₁ (z₂ ⊗ (W₁ ⊗ W₂)) (Z ⊗ T)) (𝟙 z₁ ⊗ₘ assoc z₂ (W₁ ⊗ W₂) (Z ⊗ T)) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T))) ≪≫ whiskerLeftIso (assoc z₁ (z₂ ⊗ (W₁ ⊗ W₂)) (Z ⊗ T)) (tensorLeftComp z₁ (assoc z₂ (W₁ ⊗ W₂) (Z ⊗ T)) (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T)))).inv ≫ ((𝟙 Z ⊗ₘ (srcAt S (W₁ ⊗ (W₂ ⊗ T)))) ◁ ((tlWhisk Z ((α_ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T)) (𝟙 z₁ ⊗ₘ assocInv z₂ (W₁ ⊗ W₂) T) (assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T)).symm ≪≫ whiskerRightIso (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T) (assocInv z₂ (W₁ ⊗ W₂) T)) (assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T))).inv ▷ (blockCross Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T)) ≫ (α_ (𝟙 Z ⊗ₘ (srcAt S (W₁ ⊗ (W₂ ⊗ T)))) (𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T)) ≫ srcNestInv z₁ z₂ (W₁ ⊗ W₂) T)) (blockCross Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T)).inv ≫ (srcAcrossWL1F S Z (W₁ ⊗ W₂) T (assocInv W₁ W₂ T)).hom ▷ (blockCross Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T) ≫ (α_ (𝟙 Z ⊗ₘ assocInv W₁ W₂ T) (𝟙 Z ⊗ₘ ((srcAt S (W₁ ⊗ W₂)) ⊗ₘ 𝟙 T)) (blockCross Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T)).hom ≫ (𝟙 Z ⊗ₘ assocInv W₁ W₂ T) ◁ (crossNat (𝟙 Z) (srcAt S (W₁ ⊗ W₂)) (𝟙 T)).hom) ▷ (srcNest z₁ z₂ (W₁ ⊗ W₂) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T))))) ⊗≫ ((𝟙 Z ⊗ₘ assocInv W₁ W₂ T) ≫ (blockCross Z (W₁ ⊗ W₂) T)) ◁ (srcAcrossWL7F S Z (W₁ ⊗ W₂) T (assoc W₁ W₂ (Z ⊗ T))).hom ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_inv,
    Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (((𝟙 Z ⊗ₘ (srcAt S (W₁ ⊗ (W₂ ⊗ T)))) ◁ ((tlWhisk Z ((α_ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T)) (𝟙 z₁ ⊗ₘ assocInv z₂ (W₁ ⊗ W₂) T) (assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T)).symm ≪≫ whiskerRightIso (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T) (assocInv z₂ (W₁ ⊗ W₂) T)) (assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T))).inv ▷ (blockCross Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T)) ≫ (α_ (𝟙 Z ⊗ₘ (srcAt S (W₁ ⊗ (W₂ ⊗ T)))) (𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T)) ≫ srcNestInv z₁ z₂ (W₁ ⊗ W₂) T)) (blockCross Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T)).inv ≫ (srcAcrossWL1F S Z (W₁ ⊗ W₂) T (assocInv W₁ W₂ T)).hom ▷ (blockCross Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T) ≫ (α_ (𝟙 Z ⊗ₘ assocInv W₁ W₂ T) (𝟙 Z ⊗ₘ ((srcAt S (W₁ ⊗ W₂)) ⊗ₘ 𝟙 T)) (blockCross Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T)).hom ≫ (𝟙 Z ⊗ₘ assocInv W₁ W₂ T) ◁ (crossNat (𝟙 Z) (srcAt S (W₁ ⊗ W₂)) (𝟙 T)).hom) ▷ (assoc z₁ (z₂ ⊗ (W₁ ⊗ W₂)) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ (W₁ ⊗ W₂) (Z ⊗ T) ≫ (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T))))) ≫ ((𝟙 Z ⊗ₘ assocInv W₁ W₂ T) ≫ ((blockCross Z (W₁ ⊗ W₂) T) ≫ ((srcAt S (W₁ ⊗ W₂)) ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)))) ◁ (α_ (assoc z₁ (z₂ ⊗ (W₁ ⊗ W₂)) (Z ⊗ T)) (𝟙 z₁ ⊗ₘ assoc z₂ (W₁ ⊗ W₂) (Z ⊗ T)) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T))) ≪≫ whiskerLeftIso (assoc z₁ (z₂ ⊗ (W₁ ⊗ W₂)) (Z ⊗ T)) (tensorLeftComp z₁ (assoc z₂ (W₁ ⊗ W₂) (Z ⊗ T)) (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T)))).inv) ⊗≫ ((𝟙 Z ⊗ₘ assocInv W₁ W₂ T) ≫ (blockCross Z (W₁ ⊗ W₂) T)) ◁ (srcAcrossWL7F S Z (W₁ ⊗ W₂) T (assoc W₁ W₂ (Z ⊗ T))).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [Iso.trans_inv,
    Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

end Source

section Base
/-! ### The entry squares at the rest `T`, before `U_z ⊗ −` (the base of [N₀]) -/

variable {y₁ y₂ : B} (w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r T : B)

/-- The sink brick's entry square at the rest `T`, under `U_w` only. -/
def sinkEntry₀ :
    (𝟙 w ⊗ₘ (assocInv y₁ y₂ (r ⊗ T) ≫ (F ⊗ₘ 𝟙 (r ⊗ T)) ≫ lunit (r ⊗ T))) ≫ assocInv w r T ≅
      ((𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)) ≫ assocInv w (y₁ ⊗ (y₂ ⊗ r)) T) ≫
        ((𝟙 w ⊗ₘ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)) ⊗ₘ 𝟙 T) :=
  whiskerRightIso (tlWhisk w (sinkRegroup F r T) ≪≫
      (tensorLeftComp w ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)
        ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T)).symm) (assocInv w r T) ≪≫
    α_ _ _ _ ≪≫
    compNat (Iso.refl _) (assocInvNat (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 T))

end Base

section BaseSrc
variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W₁ W₂ T : B)

/-- The source brick's (inverse) entry square at the rest `T`, before `U_Z ⊗ −`. -/
def srcEntry₀ :
    srcAt S (W₁ ⊗ (W₂ ⊗ T)) ≫
        ((𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T) ≫ assocInv z₂ (W₁ ⊗ W₂) T)) ≫ assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T) ≅
      assocInv W₁ W₂ T ≫ (srcAt S (W₁ ⊗ W₂) ⊗ₘ 𝟙 T) :=
  whiskerLeftIso (srcAt S (W₁ ⊗ (W₂ ⊗ T)))
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T) (assocInv z₂ (W₁ ⊗ W₂) T))
          (assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T)).symm ≪≫
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S (assocInv W₁ W₂ T)).symm (srcNestInv z₁ z₂ (W₁ ⊗ W₂) T) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (assocInv W₁ W₂ T) (srcRegroupInv S (W₁ ⊗ W₂) T).symm)

end BaseSrc

section BaseSlot
variable {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (T : B)

/-- The slot cell's entry square at the rest `T`, before `U_z ⊗ −`: the unit `a ⊙ a• ≅ U` cancelled. -/
def slotEntry₀ :
    (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≫ assocInv y₁ y₂ T ≅ assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv y₁ y₂ T)
      (α_ _ _ _ ≪≫ whiskerLeftIso (Z ⊗ₘ 𝟙 T) (assocUnit y₁ y₂ T).symm ≪≫ ρ_ _)

end BaseSlot

section TlComp
variable (W : B)

/-- The sink brick's entry square is `U_z ⊗ −` of its base. -/
theorem sinkEntry_eq_tlComp₂₂ {y₁ y₂ : B} (z w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r T : B) :
    sinkEntry z w F r T = tlComp₂₂ z (sinkEntry₀ w F r T) := by
  rw [sinkEntry₀, tlComp₂₂_trans, tlComp₂₂_trans, tlComp₂₂_whiskerRight_only, tlComp₂₂_assoc, tlComp₂₂_compNat,
    tlComp₂₂_refl, tlComp₂₂_eq_whiskerNatLeft]
  ext
  simp only [sinkEntry, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, compNat_hom, Category.assoc, comp_whiskerRight, whiskerLeft_hom_inv_assoc]
  bicategory

/-- The source brick's entry square is `U_Z ⊗ −` of its base. -/
theorem srcEntry_eq_tlComp₂₂ {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ T : B) :
    srcEntry S Z W₁ W₂ T = tlComp₂₂ Z (srcEntry₀ S W₁ W₂ T) := by
  rw [srcEntry, srcEntry₀, tlComp₂₂_whiskerLeft_first, tlWhisk_symm, srcAcrossWL1F]

/-- The slot cell's entry square is `U_z ⊗ −` of its base (the unit law of the tensorator for `ρ`, its naturality and
associativity). -/
theorem slotEntry_eq_tlComp₂₂ {y₁ y₂ : B} (z : B) (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (T : B) :
    slotEntry z Z T = tlComp₂₂ z (slotEntry₀ Z T) := by
  rw [slotEntry₀, tlComp₂₂_trans_whiskerLeftIso, tlComp₂₂_assoc, tlWhisk_trans, tlWhisk_trans]
  ext
  simp only [slotEntry, tlWhisk, bicategoricalIsoComp, whiskerLeftEquivUnit, tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_inv]
  rw [tlm_assoc, map₂_id_prod_whiskerLeft, tlm_rightUnitor]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc]
  bicategory

end TlComp

section Generic
variable {C : Type u} [Bicategory.{w, v} C]

/-- A horizontal pasting of two squares conjugated at their three vertical 1-cells: the inner conjugations cancel,
the outer ones come out. -/
theorem squarePaste_conj_three {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w w₁ : X ⟶ Y} {w' w'₁ : X' ⟶ Y'} {w'' w''₁ : X'' ⟶ Y''} (ψ : w ≅ w₁) (φ : w' ≅ w'₁) (χ : w'' ≅ w''₁)
    (σ : a ≫ w'₁ ≅ w₁ ≫ a') (τ : b ≫ w''₁ ≅ w'₁ ≫ b') :
    squarePaste (whiskerLeftIso a φ ≪≫ σ ≪≫ whiskerRightIso ψ.symm a')
        (whiskerLeftIso b χ ≪≫ τ ≪≫ whiskerRightIso φ.symm b') =
      whiskerLeftIso (a ≫ b) χ ≪≫ squarePaste σ τ ≪≫ whiskerRightIso ψ.symm (a' ≫ b') := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (a ≫ b) ◁ χ.hom ⊗≫ a ◁ τ.hom ⊗≫ (a ◁ (φ.inv ≫ φ.hom)) ▷ b' ⊗≫ σ.hom ▷ b' ⊗≫
          ψ.inv ▷ (a' ≫ b') ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        simp only [Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight]
        bicategory

/-- Whiskerings on two consecutive 1-cells commute (the interchange, for isos). -/
theorem whiskerRightIso_trans_whiskerLeftIso {a b c : C} {f g : a ⟶ b} {h i : b ⟶ c} (e : f ≅ g) (e' : h ≅ i) :
    whiskerRightIso e h ≪≫ whiskerLeftIso g e' = whiskerLeftIso f e' ≪≫ whiskerRightIso e i := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  exact (whisker_exchange e.hom e'.hom).symm

theorem whiskerRightIso_trans_symm_self {a b c : C} {f g : a ⟶ b} (e : f ≅ g) (h : b ⟶ c) :
    whiskerRightIso e h ≪≫ whiskerRightIso e.symm h = Iso.refl _ := by
  ext; simp

theorem whiskerLeftIso_trans_symm_self {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (e : g ≅ h) :
    whiskerLeftIso f e ≪≫ whiskerLeftIso f e.symm = Iso.refl _ := by
  ext; simp

/-- The slot cell is natural in the box, as an equation of isos (`slotAcrossCrossW_slotIso`). -/
theorem slotAcrossCrossW_slotIso_iso {y₁ y₂ : B} (z : B) {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') (T : B) :
    whiskerRightIso (tlWhisk z (slotIso e T)) (crossNest z y₁ y₂ T) ≪≫ slotAcrossCrossW z Z' T =
      slotAcrossCrossW z Z T ≪≫ whiskerLeftIso (crossNest z y₁ y₂ T) (slotIso e (z ⊗ T)) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  exact slotAcrossCrossW_slotIso z e T

end Generic

section Assembly
variable {C : Type u} [Bicategory.{w, v} C]

/-- **The assembly of a zsopen core from its three letters** (generic): two bricks `σ`, `τ` written as pastings along the
three letters `N₀ ; bc ; N₁` of a crossing `C` (conjugated by the bracketings `cohS`, `cohL` of the two crossings), pasted
horizontally after the split `φ` of the content, equal the slot cell written as such a pasting followed by the unnesting
`U`, provided the entry squares, the crossing squares and the exit squares agree letter by letter ([N₀], [bc], [N₁]). -/
theorem paste_assembly {X X' Y Y' M₁ M₂ M₁' M₂' : C}
    {N₀ : X ⟶ M₁} {bc : M₁ ⟶ M₂} {N₁ : M₂ ⟶ Y} {N₀' : X' ⟶ M₁'} {bc' : M₁' ⟶ M₂'} {N₁' : M₂' ⟶ Y'}
    {Cr : X ⟶ Y} {Cr' : X' ⟶ Y'} (cohS : Cr ≅ (N₀ ≫ bc) ≫ N₁) (cohL : Cr' ≅ (N₀' ≫ bc') ≫ N₁')
    {x : X ⟶ X} {x₁ : X ⟶ X'} {x₂ : X' ⟶ X} (φ : x ≅ x₁ ≫ x₂)
    {a₁ : M₁ ⟶ M₁'} {a₂ : M₂ ⟶ M₂'} {y₁ : Y ⟶ Y'} (sE : x₁ ≫ N₀' ≅ N₀ ≫ a₁) (X₁ : a₁ ≫ bc' ≅ bc ≫ a₂)
    (sX : a₂ ≫ N₁' ≅ N₁ ≫ y₁)
    {b₁ : M₁' ⟶ M₁} {b₂ : M₂' ⟶ M₂} {y₂ : Y' ⟶ Y} (kE : x₂ ≫ N₀ ≅ N₀' ≫ b₁) (X₂ : b₁ ≫ bc ≅ bc' ≫ b₂)
    (kX : b₂ ≫ N₁ ≅ N₁' ≫ y₂)
    {c₁ : M₁ ⟶ M₁} {c₂ : M₂ ⟶ M₂} {s' : Y ⟶ Y} (slotE : x ≫ N₀ ≅ N₀ ≫ c₁) (X₁₂ : c₁ ≫ bc ≅ bc ≫ c₂)
    (slotX : c₂ ≫ N₁ ≅ N₁ ≫ s') (U : s' ≅ y₁ ≫ y₂) (hcS : c₁ ≅ a₁ ≫ b₁) (hcT : c₂ ≅ a₂ ≫ b₂)
    (hN₀ : whiskerRightIso φ N₀ ≪≫ squarePaste sE kE = slotE ≪≫ whiskerLeftIso N₀ hcS)
    (hbc : squarePaste X₁ X₂ = whiskerRightIso hcS.symm bc ≪≫ X₁₂ ≪≫ whiskerLeftIso bc hcT)
    (hN₁ : squarePaste sX kX = whiskerRightIso hcT.symm N₁ ≪≫ slotX ≪≫ whiskerLeftIso N₁ U) :
    whiskerRightIso φ Cr ≪≫
        squarePaste (whiskerLeftIso x₁ cohL ≪≫ compNat (compNat sE X₁) sX ≪≫ whiskerRightIso cohS.symm y₁)
          (whiskerLeftIso x₂ cohS ≪≫ compNat (compNat kE X₂) kX ≪≫ whiskerRightIso cohL.symm y₂) =
      (whiskerLeftIso x cohS ≪≫ compNat (compNat slotE X₁₂) slotX ≪≫ whiskerRightIso cohS.symm s') ≪≫
        whiskerLeftIso Cr U := by
  rw [squarePaste_conj_three, ← compNat_squarePaste, ← compNat_squarePaste, hbc, hN₁, ← Iso.trans_assoc,
    whiskerRightIso_trans_whiskerLeftIso]
  simp only [Iso.trans_assoc]
  rw [whiskerRightIso_trans_whiskerLeftIso cohS.symm U]
  have h0 := congrArg Iso.hom hN₀
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h0
  ext
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  calc _ = x ◁ cohS.hom ≫
          (𝟙 _ ⊗≫ (φ.hom ▷ N₀ ≫ (squarePaste sE kE).hom) ▷ (bc ≫ N₁) ⊗≫
            N₀ ◁ ((hcS.inv ▷ bc ≫ X₁₂.hom ≫ bc ◁ hcT.hom) ▷ N₁) ⊗≫
            (N₀ ≫ bc) ◁ (hcT.inv ▷ N₁ ≫ slotX.hom ≫ N₁ ◁ U.hom) ⊗≫ 𝟙 _) ≫ cohS.inv ▷ (y₁ ≫ y₂) := by
        bicategory
    _ = x ◁ cohS.hom ≫
          (𝟙 _ ⊗≫ (slotE.hom ≫ N₀ ◁ hcS.hom) ▷ (bc ≫ N₁) ⊗≫
            N₀ ◁ ((hcS.inv ▷ bc ≫ X₁₂.hom ≫ bc ◁ hcT.hom) ▷ N₁) ⊗≫
            (N₀ ≫ bc) ◁ (hcT.inv ▷ N₁ ≫ slotX.hom ≫ N₁ ◁ U.hom) ⊗≫ 𝟙 _) ≫ cohS.inv ▷ (y₁ ≫ y₂) := by
        rw [h0]
    _ = x ◁ cohS.hom ≫
          (𝟙 _ ⊗≫ slotE.hom ▷ (bc ≫ N₁) ⊗≫ N₀ ◁ (((hcS.hom ≫ hcS.inv) ▷ bc) ▷ N₁) ⊗≫ N₀ ◁ (X₁₂.hom ▷ N₁) ⊗≫
            (N₀ ≫ bc) ◁ ((hcT.hom ≫ hcT.inv) ▷ N₁) ⊗≫ (N₀ ≫ bc) ◁ slotX.hom ⊗≫ (N₀ ≫ bc) ◁ (N₁ ◁ U.hom) ⊗≫ 𝟙 _) ≫
          cohS.inv ▷ (y₁ ≫ y₂) := by
        bicategory
    _ = _ := by
        simp only [Iso.hom_inv_id, id_whiskerRight]
        bicategory

end Assembly

section BC
variable (Z T : B) {W W' W'' : B} (e₁ : W ⟶ W') (e₂ : W' ⟶ W'')

/-- The composition constraint of the hole-filling at the crossing's source shape `Z ⊗ (□ ⊗ T)`, concretely
(`Obj.homComp e₁ e₂ _` by `homComp_crossSrc`). -/
def hcSrc : 𝟙 Z ⊗ₘ ((e₁ ≫ e₂) ⊗ₘ 𝟙 T) ≅ (𝟙 Z ⊗ₘ (e₁ ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ (e₂ ⊗ₘ 𝟙 T)) :=
  (tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z)).symm
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (e₁ ≫ e₂)) (λ_ (𝟙 T)).symm) ≪≫
        (tensorFun B).mapComp (e₁ ×ₘ 𝟙 T) (e₂ ×ₘ 𝟙 T))) ≪≫
    (tensorFun B).mapComp (𝟙 Z ×ₘ (e₁ ⊗ₘ 𝟙 T)) (𝟙 Z ×ₘ (e₂ ⊗ₘ 𝟙 T))

/-- The composition constraint at the crossing's target shape `□ ⊗ (Z ⊗ T)`, concretely (`homComp_crossTgt`). -/
def hcTgt : (e₁ ≫ e₂) ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T) ≅ (e₁ ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ (e₂ ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (e₁ ≫ e₂))
      ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z)).symm (λ_ (𝟙 T)).symm) ≪≫
        (tensorFun B).mapComp (𝟙 Z ×ₘ 𝟙 T) (𝟙 Z ×ₘ 𝟙 T))) ≪≫
    (tensorFun B).mapComp (e₁ ×ₘ (𝟙 Z ⊗ₘ 𝟙 T)) (e₂ ×ₘ (𝟙 Z ⊗ₘ 𝟙 T))

/-- **[bc]**: the horizontal pasting of two block-crossing transports is the transport of the composite conjugated by
the composition constraints of the hole-filling (`crossNat_comp_W` read backwards, with the constraints concrete). -/
theorem squarePaste_crossNat_eq :
    squarePaste (crossNat (𝟙 Z) e₁ (𝟙 T)) (crossNat (𝟙 Z) e₂ (𝟙 T)) =
      whiskerRightIso (hcSrc Z T e₁ e₂).symm (blockCross Z W'' T) ≪≫ crossNat (𝟙 Z) (e₁ ≫ e₂) (𝟙 T) ≪≫
        whiskerLeftIso (blockCross Z W T) (hcTgt Z T e₁ e₂) := by
  have h : crossNat (𝟙 Z) (e₁ ≫ e₂) (𝟙 T) =
      whiskerRightIso (hcSrc Z T e₁ e₂) (blockCross Z W'' T) ≪≫
        squarePaste (crossNat (𝟙 Z) e₁ (𝟙 T)) (crossNat (𝟙 Z) e₂ (𝟙 T)) ≪≫
        whiskerLeftIso (blockCross Z W T) (hcTgt Z T e₁ e₂).symm := crossNat_comp_W Z T e₁ e₂
  rw [h]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- The concrete composition constraint `hcSrc` is `U_Z ⊗ −` of the inverse tensorator `tensorRightComp`. -/
theorem hcSrc_eq_tlComp₁₂ (Z T : B) {W W' W'' : B} (e₁ : W ⟶ W') (e₂ : W' ⟶ W'') :
    hcSrc Z T e₁ e₂ =
      tlWhisk Z (tensorRightComp e₁ e₂ T).symm ≪≫ (tensorLeftComp Z (e₁ ⊗ₘ 𝟙 T) (e₂ ⊗ₘ 𝟙 T)).symm := by
  ext
  simp only [hcSrc, tensorRightComp, tensorLeftComp, tlWhisk, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← Category.assoc, ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- **The fuse law at the crossing's target shape**: the composition constraint `hcTgt` inverted, the unit constraint of
the composite and the fuse `tensorRightComp` are the unit constraints of the two factors. -/
theorem hcTgt_inv_tensorIdRight_tensorRightComp_inv (Z T : B) {W W' W'' : B} (e₁ : W ⟶ W') (e₂ : W' ⟶ W'') :
    (hcTgt Z T e₁ e₂).inv ≫ (tensorIdRight (e₁ ≫ e₂) Z T).hom ≫ (tensorRightComp e₁ e₂ (Z ⊗ T)).inv =
      (tensorIdRight e₁ Z T).hom ▷ (e₂ ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ (e₁ ⊗ₘ 𝟙 (Z ⊗ T)) ◁ (tensorIdRight e₂ Z T).hom := by
  simp only [hcTgt, tensorIdRight, tensorRightComp, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  have key : (((𝟙 (e₁ ≫ e₂) ×ₘ (((tensorFun B).mapComp (𝟙 Z ×ₘ 𝟙 T) (𝟙 Z ×ₘ 𝟙 T)).inv ≫
          (tensorFun B).map₂ ((λ_ (𝟙 Z)).hom ×ₘ (λ_ (𝟙 T)).hom))) ≫
        (𝟙 (e₁ ≫ e₂) ×ₘ ((tensorFun B).mapId (Z, T)).hom)) ≫ (𝟙 (e₁ ≫ e₂) ×ₘ (λ_ (𝟙 (Z ⊗ T))).inv) :
          (e₁ ×ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ (e₂ ×ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ⟶ (e₁ ×ₘ 𝟙 (Z ⊗ T)) ≫ (e₂ ×ₘ 𝟙 (Z ⊗ T))) =
      (𝟙 e₁ ×ₘ ((tensorFun B).mapId (Z, T)).hom) ▷ (e₂ ×ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫
        (e₁ ×ₘ 𝟙 (Z ⊗ T)) ◁ (𝟙 e₂ ×ₘ ((tensorFun B).mapId (Z, T)).hom) := by
    refine Prod.ext ?_ ?_
    · simp
    · have h : ((tensorFun B).mapComp (𝟙 Z ×ₘ 𝟙 T) (𝟙 Z ×ₘ 𝟙 T)).inv =
          ((tensorFun B).mapId (Z, T)).hom ▷ (𝟙 Z ⊗ₘ 𝟙 T) ≫ (λ_ (𝟙 Z ⊗ₘ 𝟙 T)).hom ≫
            (tensorFun B).map₂ (λ_ (𝟙 Z ×ₘ 𝟙 T)).inv :=
        (tensorFun B).mapComp_id_left_inv (𝟙 Z ×ₘ 𝟙 T)
      have hu : ((λ_ (𝟙 Z ×ₘ 𝟙 T)).inv ≫ ((ρ_ (𝟙 Z)).hom ×ₘ (ρ_ (𝟙 T)).hom) : (𝟙 Z ×ₘ 𝟙 T) ⟶ (𝟙 Z ×ₘ 𝟙 T)) = 𝟙 _ := by
        refine Prod.ext ?_ ?_ <;> simp []
      simp
      rw [h, Category.assoc, Category.assoc, ← PrelaxFunctor.map₂_comp_assoc, hu, PrelaxFunctor.map₂_id,
        Category.id_comp]
  rw [key, PrelaxFunctor.map₂_comp, (tensorFun B).map₂_whisker_right, (tensorFun B).map₂_whisker_left]
  simp

end BC

section SrcCore
variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- The inverse of the nested whiskered unit (`whiskerLeftEquivUnit_nest_hom` inverted). -/
theorem whiskerLeftEquivUnit_nest_inv {R R' : B} {E : R ⟶ R'} {E' : R' ⟶ R} (η : 𝟙 R ≅ E ≫ E') :
    (whiskerLeftEquivUnit z₁ (whiskerLeftEquivUnit z₂ η)).inv =
      (tlComp₂₁ z₁ (tensorLeftComp z₂ E E')).hom ≫ (tlWhisk z₁ (tlWhisk z₂ η)).inv ≫
        (tlWhisk z₁ ((tensorFun B).mapId (z₂, R)) ≪≫ (tensorFun B).mapId (z₁, z₂ ⊗ R)).hom := by
  have h := whiskerLeftEquivUnit_nest_hom z₁ z₂ η
  rw [← cancel_epi (whiskerLeftEquivUnit z₁ (whiskerLeftEquivUnit z₂ η)).hom, Iso.hom_inv_id, h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

/-- **The source carried past an event and back is the unit**: for `η : U ≅ E ⊙ E'`, the inverse carries past `E` then
past `E'` compose to the inverse nested whiskered unit `U ⊗ (U ⊗ η)` on the pair and `η` on the rest
(`srcBottomPast_comp`, `srcBottomPast_natural_right` at `η⁻¹`, `srcBottomPast_id`; the source twin of
`sinkBottomPast_inv_inv_unit`). -/
theorem srcBottomPast_inv_inv_unit {R R' : B} {E : R ⟶ R'} {E' : R' ⟶ R} (η : 𝟙 R ≅ E ≫ E') :
    (srcBottomPast S E).inv ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E')) ≫ (α_ _ _ _).hom ≫ E ◁ (srcBottomPast S E').inv =
      (α_ _ _ _).hom ≫ srcAt S R ◁ (whiskerLeftEquivUnit z₁ (whiskerLeftEquivUnit z₂ η)).inv ≫ (ρ_ _).hom ≫
        (λ_ _).inv ≫ η.hom ▷ srcAt S R ≫ (α_ _ _ _).hom := by
  have h₃ : (squarePaste (srcBottomPast S E) (srcBottomPast S E')).inv =
      srcAt S R ◁ (tlComp₂₁ z₁ (tensorLeftComp z₂ E E')).hom ≫ (srcBottomPast S (E ≫ E')).inv := by
    rw [srcBottomPast_comp]
    simp only [Iso.trans_inv, whiskerLeftIso_inv]
    rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  have h₂ := srcBottomPast_natural_right S η.inv
  rw [srcBottomPast_id] at h₂
  have e : (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 z₂) ×ₘ η.inv)) =
      (tlWhisk z₁ (tlWhisk z₂ η)).inv := by
    simp only [tlWhisk, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  rw [e] at h₂
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom] at h₂
  have hI : srcBottomPast S (E ≫ E') =
      whiskerRightIso η.symm (srcAt S R) ≪≫
        (λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso (srcAt S R)
          (tlWhisk z₁ ((tensorFun B).mapId (z₂, R)) ≪≫ (tensorFun B).mapId (z₁, z₂ ⊗ R)).symm) ≪≫
        whiskerLeftIso (srcAt S R) (tlWhisk z₁ (tlWhisk z₂ η)) := by
    ext
    rw [← cancel_mono (srcAt S R ◁ (tlWhisk z₁ (tlWhisk z₂ η)).inv)]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, whiskerLeft_hom_inv,
      Category.comp_id]
    exact h₂.symm
  have h₄ := congrArg Iso.inv hI
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc] at h₄
  have h₅ : (srcBottomPast S E).inv ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E')) ≫ (α_ _ _ _).hom ≫ E ◁ (srcBottomPast S E').inv =
      (α_ _ _ _).hom ≫ (squarePaste (srcBottomPast S E) (srcBottomPast S E')).inv ≫ (α_ _ _ _).hom := by
    simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h₅, h₃, h₄, whiskerLeftEquivUnit_nest_inv]
  simp only [Category.assoc, whiskerLeft_comp]

end SrcCore

end

end BraidedMonoidalBicategory

namespace MonoidalBicategory

/-! Generic helpers for [N₁] (G1): `tlWhisk` on an iso, `U_Z ⊗ α⁻¹` through the tensorators, and `regroupCancel` as the
counit `sinkNestCounitF` of the sink re-nesting (the counit in the letters of the unnesting is `ZsOpen.sinkNestCounitF_inv_eq`,
the triangle identity of `a ⊣ a•` is `Syllepsis.assoc_left_triangle`). -/

section Mono
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `U_X ⊗ −` on a 2-isomorphism, as `⊗` applied to the pair `(𝟙, h.hom)`. -/
theorem tlWhisk_hom (X : B) {Y Z : B} {a a' : Y ⟶ Z} (h : a ≅ a') :
    (tlWhisk X h).hom = (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ h.hom) := rfl

end Mono

section Sym
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `U_Z ⊗ α⁻¹` through the tensorators, solved for the two left tensorators (`TlCompPaste.tlm_assoc_inv`). -/
theorem map₂_id_prod_associator_inv' (Z : B) {P Q R S : B} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) :
    (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (α_ a b c).inv) ≫ (tensorLeftComp Z (a ≫ b) c).inv ≫
        (tensorLeftComp Z a b).inv ▷ (𝟙 Z ⊗ₘ c) =
      (tensorLeftComp Z a (b ≫ c)).inv ≫ (𝟙 Z ⊗ₘ a) ◁ (tensorLeftComp Z b c).inv ≫ (α_ _ _ _).inv := by
  rw [tlm_assoc_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- `regroupCancel` is the counit `Φ ⊙ Φ• ≅ U` of the sink re-nesting (`regroupCancel_eq_cell` evaluated). -/
theorem regroupCancel_eq_sinkNestCounitF (y₁ y₂ r T : B) :
    BraidedMonoidalBicategory.regroupCancel y₁ y₂ r T = sinkNestCounitF y₁ y₂ r T := by
  rw [regroupCancel_eq_cell]
  ext
  erw [BraidedMonoidalBicategory.Cell.eval_trans_hom]
  simp only [BraidedMonoidalBicategory.Cell.eval_trans_hom, BraidedMonoidalBicategory.Cell.eval_symm_hom,
    BraidedMonoidalBicategory.Cell.eval_compL_hom, BraidedMonoidalBicategory.Cell.eval_compR_hom,
    BraidedMonoidalBicategory.Cell.eval_compAssoc_hom, BraidedMonoidalBicategory.Cell.eval_compAssoc_inv,
    BraidedMonoidalBicategory.Cell.eval_whiskerLComp_hom, BraidedMonoidalBicategory.Cell.eval_whiskerL_hom,
    BraidedMonoidalBicategory.Cell.eval_idComp_hom, BraidedMonoidalBicategory.Cell.eval_whiskerLId_hom,
    BraidedMonoidalBicategory.Cell.eval_assocUnit_inv]
  dsimp only [BraidedMonoidalBicategory.Word.eval, BraidedMonoidalBicategory.Obj.eval]
  simp only [sinkNestCounitF, BraidedMonoidalBicategory.tlIso, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Sym

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-- The generated crossing `⟦A* ▷ (A A*)⟧_T` with its nesting letters, `C₁` of the right identity's words. -/
abbrev crossRA (d : TwoDualizableData A) (T : B) : d.dual ⊗ (A ⊗ (d.dual ⊗ T)) ⟶ A ⊗ (d.dual ⊗ (d.dual ⊗ T)) :=
  (((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T) ≫ (braid d.dual (A ⊗ d.dual) ⊗ₘ 𝟙 T)) ≫
    (assoc (A ⊗ d.dual) d.dual T ≫ assoc A d.dual (d.dual ⊗ T))

noncomputable section

/-- The unit of the re-nesting `Φ ; N₀'₀` of the right identity at the rest `T`: the unit of `a` at `(A, Y, T)` and
`insA` under it. -/
def nestUnitR (d : TwoDualizableData A) (T : B) :
    𝟙 ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ T) ≅ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T))) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) :=
  assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T ≪⊗≫ whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) (whiskerRightIso (insA d T) (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)) ≪⊗≫ Iso.refl _

/-- **(G1) the sink core**: the regrouping of the sink at `T` under `U_A` followed by the brick's regrouping is the unit
`insA` inserted before the block sink (`sinkRegroupInv_eq`, `sinkRegroup` cancelled, the pseudofunctor laws of `U_A ⊗ −`). -/
theorem entry_sink_core (d : TwoDualizableData A) (T : B) :
    (tlWhisk A (d.sinkRegroupInv T)).hom ≫
        (tensorLeftComp₃ A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T) (assocInv d.dual A (d.dual ⊗ T) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ lunit (d.dual ⊗ T))).inv ≫
        (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ◁ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ◁
          ((tlWhisk A (sinkRegroup d.ev d.dual T)).hom ≫ (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T) ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T)).inv) =
      𝟙 _ ⊗≫ (λ_ _).inv ≫ (insA d T).hom ▷ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T)) ⊗≫ 𝟙 _ := by
  rw [sinkRegroupInv_eq]
  simp only [tlWhisk, insA, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, tensorLeftComp₃, Category.assoc]
  repeat rw [← map₂_id_mkHom_comp]
  rw [tlm_leftUnitor_inv, map₂_id_prod_whiskerRight, tlm_assoc, map₂_id_prod_whiskerLeft, tlm_assoc,
    map₂_id_prod_whiskerLeft, map₂_id_prod_whiskerLeft]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc,
    whiskerLeft_hom_inv_assoc,
    ]
  rw [reassoc_of% whiskerLeft₂_map₂_inv_hom (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) (sinkRegroup d.ev d.dual T),
    whiskerLeft₂_hom_inv (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T) ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T)), Category.comp_id]
  bicategory

/-- **(S) the sink part of [N₀₀]**: the sink half of the unnesting at `T`, then the sink brick's base entry square, is the
unit `a ⊙ a• ≅ U` cancelled on the slot's associators and the unit of the re-nesting inserted. -/
theorem zsOpenR_entry_sink (d : TwoDualizableData A) (T : B) :
    (d.slotSinkEventUnnest T).hom ▷ assocInv A d.dual T ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T))) ◁ (sinkEntry₀ A d.ev d.dual T).hom =
      𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ◁ (assocUnit A d.dual T).inv ⊗≫ (nestUnitR d T).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ⊗≫ 𝟙 _ := by
  have hc : (assocCounit A d.dual T).hom ▷ (assocInv A d.dual T) = ((α_ _ _ _).hom ≫ (assocInv A d.dual T) ◁ (assocUnit A d.dual T).inv ≫ (ρ_ _).hom ≫ (λ_ _).inv) := by
    rw [← cancel_epi ((assocInv A d.dual T) ◁ (assocUnit A d.dual T).hom ≫ (α_ _ _ _).inv)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
    exact assoc_right_triangle A d.dual T
  have hG := entry_sink_core d T
  simp only [slotSinkEventUnnest, sinkEntry₀, nestUnitR, compNat_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [assocNat_hom_eq]
  calc _ = 𝟙 _ ⊗≫ (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ ((((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ≫ (assoc A d.dual T)) ≫ (assocInv A d.dual T)) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ ((assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).inv ▷ ((assoc A d.dual T) ≫ (assocInv A d.dual T))) ⊗≫
          (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ ((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T)) ◁ ((assocCounit A d.dual T).hom ▷ (assocInv A d.dual T))) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((tlWhisk A (d.sinkRegroupInv T)).hom ≫ (tensorLeftComp₃ A (assoc d.dual (A ⊗ d.dual) T) (𝟙 d.dual ⊗ₘ assoc A d.dual T) (assocInv d.dual A (d.dual ⊗ T) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ lunit (d.dual ⊗ T))).inv ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ◁ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ◁ ((tlWhisk A (sinkRegroup d.ev d.dual T)).hom ≫ (tensorLeftComp A ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T) ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T)).inv)) ▷ (assocInv A d.dual T)) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T))) ◁ (assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ ((((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ≫ (assoc A d.dual T)) ≫ (assocInv A d.dual T)) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ ((assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).inv ▷ ((assoc A d.dual T) ≫ (assocInv A d.dual T))) ⊗≫
          (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ ((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T)) ◁ ((α_ _ _ _).hom ≫ (assocInv A d.dual T) ◁ (assocUnit A d.dual T).inv ≫ (ρ_ _).hom ≫ (λ_ _).inv)) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ ((𝟙 _ ⊗≫ (λ_ _).inv ≫ (insA d T).hom ▷ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T)) ⊗≫ 𝟙 _) ▷ (assocInv A d.dual T)) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T))) ◁ (assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).hom) ⊗≫ 𝟙 _ := by
        rw [hG, hc]
    _ = 𝟙 _ ⊗≫ (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ≫ ((assoc A d.dual T) ≫ (assocInv A d.dual T))) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ ((assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).inv ▷ ((assoc A d.dual T) ≫ (assocInv A d.dual T)) ≫ ((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T)) ≫ (assocInv A d.dual T)) ◁ (assocUnit A d.dual T).inv) ⊗≫
          (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((λ_ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T))).inv ≫ (insA d T).hom ▷ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T))) ▷ (assocInv A d.dual T)) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T))) ◁ (assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ≫ ((assoc A d.dual T) ≫ (assocInv A d.dual T))) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T)) ◁ (assocUnit A d.dual T).inv ≫ (assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).inv ▷ 𝟙 _) ⊗≫
          (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((λ_ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T))).inv ≫ (insA d T).hom ▷ (𝟙 A ⊗ₘ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T))) ▷ (assocInv A d.dual T)) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T))) ◁ (assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ≫ ((assoc A d.dual T) ≫ (assocInv A d.dual T))) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T)) ◁ (assocUnit A d.dual T).inv) ⊗≫
          (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (𝟙 _ ◁ (assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).inv ≫ (insA d T).hom ▷ ((𝟙 A ⊗ₘ ((assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ⊗ₘ 𝟙 T)) ≫ (assocInv A d.dual T))) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T))) ◁ (assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ≫ ((assoc A d.dual T) ≫ (assocInv A d.dual T))) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T)) ◁ (assocUnit A d.dual T).inv) ⊗≫
          (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ ((insA d T).hom ▷ ((assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T)) ≫ ((𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T))) ◁ (assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).inv) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T))) ◁ (assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ≫ ((assoc A d.dual T) ≫ (assocInv A d.dual T))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)) ◁ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ◁ (assocUnit A d.dual T).inv)) ⊗≫
          (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ ((insA d T).hom ▷ ((assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T))) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ (((𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T))) ◁ ((assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).inv ≫ (assocInvNat (𝟙 A) (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) (𝟙 T)).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ◁ (assocUnit A d.dual T).inv) ≫ (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) T).hom ▷ (((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ≫ 𝟙 _)) ⊗≫
          (assoc A (d.dual ⊗ (A ⊗ d.dual)) T) ◁ ((insA d T).hom ▷ ((assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T))) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id, ← whisker_exchange]
        bicategory
    _ = _ := by
        bicategory

/-- **(G3) the re-nesting cancels its unit**: the tensorator splitting `N•`, the inverse nested whiskered unit of `a` at
`(A, A*, T)` and the counit of the re-nesting `Φ ⊙ Φ•` compose to the inverse of `nestUnitR`. -/
theorem nestUnitR_inv_eq (d : TwoDualizableData A) (T : B) :
    𝟙 _ ⊗≫ ((srcNest A d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T))) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)) ⊗≫ (srcNest A d.dual (A ⊗ d.dual) T) ◁ ((whiskerLeftEquivUnit A (whiskerLeftEquivUnit d.dual (assocUnit A d.dual T))).inv ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (srcNestCounit A d.dual (A ⊗ d.dual) T).hom ⊗≫ 𝟙 _ =
      (nestUnitR d T).inv := by
  simp only [nestUnitR, insA, insStar, srcNestCounit, tlWhisk, tensorLeftComp₃, whiskerLeftEquivUnit, bicategoricalIsoComp,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  repeat rw [← map₂_id_mkHom_comp]
  repeat rw [map₂_id_prod_whiskerLeft]
  repeat rw [map₂_id_prod_whiskerRight]
  rw [tlm_assoc_inv, tlm_leftUnitor]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc,
    comp_whiskerLeft]
  rw [whiskerLeft_whiskerRight_hom_inv_assoc, whiskerLeft₂_whiskerRight_hom_inv_assoc]
  bicategory

/-- **(Src) the source part of [N₀₀]**: the source half of the unnesting at `T`, then the source brick's base entry square,
is the inverse unit of the re-nesting. -/
theorem zsOpenR_entry_src (d : TwoDualizableData A) (T : B) :
    (d.slotSrcEventUnnest T).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ⊗≫ (srcEntry₀ d.coev A d.dual T).hom =
      𝟙 _ ⊗≫ (assocInv A d.dual T ≫ ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ◁ (nestUnitR d T).inv ⊗≫ 𝟙 _ := by
  simp only [slotSrcEventUnnest, srcEntry₀, srcRegroupInv, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫
          (((assocInv A d.dual T) ◁ (srcBottomPast d.coev (assoc A d.dual T)).inv ≫ (α_ _ _ _).inv ≫ (assocCounit A d.dual T).hom ▷ (srcAt d.coev (A ⊗ (d.dual ⊗ T))) ≫ (λ_ _).hom) ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)) ≫ (srcAt d.coev (A ⊗ (d.dual ⊗ T))) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T))) ⊗≫
          (srcBottomPast d.coev (assocInv A d.dual T)).inv ▷ (srcNestInv A d.dual (A ⊗ d.dual) T) ⊗≫ (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).hom ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (assocInv A d.dual T) ◁ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ◁ (srcNestCounit A d.dual (A ⊗ d.dual) T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫
          (((assocInv A d.dual T) ≫ ((srcAt d.coev ((A ⊗ d.dual) ⊗ T)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)) ≫ ((assocInv A d.dual T) ◁ (srcBottomPast d.coev (assoc A d.dual T)).inv ≫ (α_ _ _ _).inv ≫ (assocCounit A d.dual T).hom ▷ (srcAt d.coev (A ⊗ (d.dual ⊗ T))) ≫ (λ_ _).hom) ▷ (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T)) ≫ (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) T)) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T))) ⊗≫
          (srcBottomPast d.coev (assocInv A d.dual T)).inv ▷ (srcNestInv A d.dual (A ⊗ d.dual) T) ⊗≫ (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).hom ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (assocInv A d.dual T) ◁ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ◁ (srcNestCounit A d.dual (A ⊗ d.dual) T).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫ (assocInv A d.dual T) ◁ ((srcAt d.coev ((A ⊗ d.dual) ⊗ T)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫
          (assocInv A d.dual T) ◁ ((srcBottomPast d.coev (assoc A d.dual T)).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T)) ≫ (srcNestInv A d.dual (A ⊗ d.dual) T))) ⊗≫
          ((assocCounit A d.dual T).hom ▷ (((srcAt d.coev (A ⊗ (d.dual ⊗ T))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T))) ≫ (srcNestInv A d.dual (A ⊗ d.dual) T)) ≫ 𝟙 _ ◁ ((srcBottomPast d.coev (assocInv A d.dual T)).inv ▷ (srcNestInv A d.dual (A ⊗ d.dual) T))) ⊗≫
          (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).hom ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (assocInv A d.dual T) ◁ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ◁ (srcNestCounit A d.dual (A ⊗ d.dual) T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫ (assocInv A d.dual T) ◁ ((srcAt d.coev ((A ⊗ d.dual) ⊗ T)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫
          (assocInv A d.dual T) ◁ ((srcBottomPast d.coev (assoc A d.dual T)).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T)) ≫ (srcNestInv A d.dual (A ⊗ d.dual) T))) ⊗≫
          (((assocInv A d.dual T) ≫ (assoc A d.dual T)) ◁ ((srcBottomPast d.coev (assocInv A d.dual T)).inv ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ≫ (assocCounit A d.dual T).hom ▷ (((assocInv A d.dual T) ≫ (srcAt d.coev ((A ⊗ d.dual) ⊗ T))) ≫ (srcNestInv A d.dual (A ⊗ d.dual) T))) ⊗≫
          (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).hom ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (assocInv A d.dual T) ◁ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ◁ (srcNestCounit A d.dual (A ⊗ d.dual) T).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫ (assocInv A d.dual T) ◁ ((srcAt d.coev ((A ⊗ d.dual) ⊗ T)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫
          (assocInv A d.dual T) ◁ (((srcBottomPast d.coev (assoc A d.dual T)).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T)) ≫ (α_ _ _ _).hom ≫ (assoc A d.dual T) ◁ (srcBottomPast d.coev (assocInv A d.dual T)).inv) ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (assocCounit A d.dual T).hom ▷ (((assocInv A d.dual T) ≫ (srcAt d.coev ((A ⊗ d.dual) ⊗ T))) ≫ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫
          (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).hom ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (assocInv A d.dual T) ◁ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ◁ (srcNestCounit A d.dual (A ⊗ d.dual) T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫ (assocInv A d.dual T) ◁ ((srcAt d.coev ((A ⊗ d.dual) ⊗ T)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫
          (assocInv A d.dual T) ◁ (((α_ _ _ _).hom ≫ (srcAt d.coev ((A ⊗ d.dual) ⊗ T)) ◁ (whiskerLeftEquivUnit A (whiskerLeftEquivUnit d.dual (assocUnit A d.dual T))).inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ (assocUnit A d.dual T).hom ▷ (srcAt d.coev ((A ⊗ d.dual) ⊗ T)) ≫ (α_ _ _ _).hom) ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (assocCounit A d.dual T).hom ▷ (((assocInv A d.dual T) ≫ (srcAt d.coev ((A ⊗ d.dual) ⊗ T))) ≫ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫
          (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).hom ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (assocInv A d.dual T) ◁ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ◁ (srcNestCounit A d.dual (A ⊗ d.dual) T).hom) ⊗≫ 𝟙 _ := by
        rw [srcBottomPast_inv_inv_unit d.coev (assocUnit A d.dual T)]
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)))) ⊗≫ (assocInv A d.dual T) ◁ ((srcAt d.coev ((A ⊗ d.dual) ⊗ T)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)) ≫ (α_ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T)) ≫ (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) T)) (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)).inv ≫ (α_ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T)) (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ (α_ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T))) (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) T) (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)).hom ≫ (whiskerLeftEquivUnit A (whiskerLeftEquivUnit d.dual (assocUnit A d.dual T))).inv ▷ (srcNestInv A d.dual (A ⊗ d.dual) T) ≫ (λ_ (srcNestInv A d.dual (A ⊗ d.dual) T)).hom)) ⊗≫
          (((assocInv A d.dual T) ◁ (assocUnit A d.dual T).hom ≫ (α_ _ _ _).inv ≫ (assocCounit A d.dual T).hom ▷ (assocInv A d.dual T)) ▷ ((srcAt d.coev ((A ⊗ d.dual) ⊗ T)) ≫ (srcNestInv A d.dual (A ⊗ d.dual) T))) ⊗≫
          (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).hom ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (assocInv A d.dual T) ◁ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ◁ (srcNestCounit A d.dual (A ⊗ d.dual) T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).inv ▷ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T))) ≫ (srcAt d.coev ((A ⊗ d.dual) ⊗ T)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)) ≫ (α_ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T)) ≫ (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) T)) (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)).inv ≫ (α_ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T)) (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ (α_ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T))) (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) T) (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)).hom ≫ (whiskerLeftEquivUnit A (whiskerLeftEquivUnit d.dual (assocUnit A d.dual T))).inv ▷ (srcNestInv A d.dual (A ⊗ d.dual) T) ≫ (λ_ (srcNestInv A d.dual (A ⊗ d.dual) T)).hom)) ⊗≫
          (assocInv A d.dual T) ◁ ((srcRegroup d.coev (A ⊗ d.dual) T).hom ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫ (assocInv A d.dual T) ◁ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ◁ (srcNestCounit A d.dual (A ⊗ d.dual) T).hom) ⊗≫ 𝟙 _ := by
        rw [assoc_right_triangle]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ (srcNest A d.dual (A ⊗ d.dual) T)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ◁ ((tensorLeftComp A (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)) ≫ (α_ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T)) ≫ (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) T)) (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)).inv ≫ (α_ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T)) (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) T)).inv ▷ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ (α_ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assocInv A d.dual T))) (𝟙 A ⊗ₘ assocInv d.dual (A ⊗ d.dual) T) (assocInv A (d.dual ⊗ (A ⊗ d.dual)) T)).hom ≫ (whiskerLeftEquivUnit A (whiskerLeftEquivUnit d.dual (assocUnit A d.dual T))).inv ▷ (srcNestInv A d.dual (A ⊗ d.dual) T) ≫ (λ_ (srcNestInv A d.dual (A ⊗ d.dual) T)).hom) ≫ ((srcRegroup d.coev (A ⊗ d.dual) T).inv ≫ (srcRegroup d.coev (A ⊗ d.dual) T).hom) ▷ (srcNestInv A d.dual (A ⊗ d.dual) T)) ⊗≫
          (assocInv A d.dual T) ◁ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ◁ (srcNestCounit A d.dual (A ⊗ d.dual) T).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ◁ (nestUnitR d T).inv) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, id_whiskerRight, Category.comp_id, ← nestUnitR_inv_eq]
        bicategory
    _ = _ := by
        bicategory

/-- **[N₀₀]** (the base of [N₀], at the rest `T`): the unnesting at `T` followed by the entry squares of the two bricks is
the entry square of the slot cell followed by the split of the composite content. -/
theorem zsOpenR_entry₀ (d : TwoDualizableData A) (T : B) :
    whiskerRightIso (d.slotEventsUnnestR T) (assocInv A d.dual T) ≪≫
        squarePaste (srcEntry₀ d.coev A d.dual T) (sinkEntry₀ A d.ev d.dual T) =
      slotEntry₀ (srcAt d.coev (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) T ≪≫
        whiskerLeftIso (assocInv A d.dual T)
          (tensorRightComp (srcAt d.coev (A ⊗ d.dual))
            (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) T).symm := by
  ext
  simp only [slotEventsUnnestR, slotEntry₀, squarePaste_hom, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ ((assocInv A d.dual T) ◁ ((tensorRightComp (srcAt d.coev (A ⊗ d.dual)) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) T).inv ▷ assoc A d.dual T)) ▷ (assocInv A d.dual T) ⊗≫ ((assocInv A d.dual T) ≫ ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ◁ ((d.slotSinkEventUnnest T).hom ▷ (assocInv A d.dual T)) ⊗≫
          ((d.slotSrcEventUnnest T).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ T) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ lunit (d.dual ⊗ T))) ≫ (assocInv A d.dual T)) ≫ (srcAt d.coev (A ⊗ (d.dual ⊗ T))) ◁ (sinkEntry₀ A d.ev d.dual T).hom) ⊗≫ (srcEntry₀ d.coev A d.dual T).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocInv A d.dual T) ◁ ((tensorRightComp (srcAt d.coev (A ⊗ d.dual)) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) T).inv ▷ assoc A d.dual T)) ▷ (assocInv A d.dual T) ⊗≫ ((assocInv A d.dual T) ≫ ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ◁ ((d.slotSinkEventUnnest T).hom ▷ (assocInv A d.dual T)) ⊗≫
          (((assocInv A d.dual T) ≫ ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T)))) ◁ (sinkEntry₀ A d.ev d.dual T).hom ≫ (d.slotSrcEventUnnest T).hom ▷ (((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T))) ⊗≫ (srcEntry₀ d.coev A d.dual T).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((assocInv A d.dual T) ◁ ((tensorRightComp (srcAt d.coev (A ⊗ d.dual)) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) T).inv ▷ assoc A d.dual T)) ▷ (assocInv A d.dual T) ⊗≫ ((assocInv A d.dual T) ≫ ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ◁ ((d.slotSinkEventUnnest T).hom ▷ (assocInv A d.dual T) ⊗≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual T))) ◁ (sinkEntry₀ A d.ev d.dual T).hom) ⊗≫
          ((d.slotSrcEventUnnest T).hom ▷ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≫ assocInv d.dual (A ⊗ d.dual) T)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) T) ⊗≫ (srcEntry₀ d.coev A d.dual T).hom) ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocInv A d.dual T) ◁ ((tensorRightComp (srcAt d.coev (A ⊗ d.dual)) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) T).inv ▷ assoc A d.dual T)) ▷ (assocInv A d.dual T) ⊗≫
          ((assocInv A d.dual T) ≫ ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ◁ (𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ◁ (assocUnit A d.dual T).inv ⊗≫ (nestUnitR d T).hom ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ⊗≫ 𝟙 _) ⊗≫
          (𝟙 _ ⊗≫ ((assocInv A d.dual T) ≫ ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ◁ (nestUnitR d T).inv ⊗≫ 𝟙 _) ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T) ⊗≫ 𝟙 _ := by
        rw [zsOpenR_entry_sink, zsOpenR_entry_src]
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((tensorRightComp (srcAt d.coev (A ⊗ d.dual)) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) T).inv ▷ (assoc A d.dual T ≫ (assocInv A d.dual T)) ≫ (((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T)) ◁ (assocUnit A d.dual T).inv) ⊗≫
          ((assocInv A d.dual T) ≫ ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T)) ◁ (((nestUnitR d T).hom ≫ (nestUnitR d T).inv) ▷ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A d.dual T) ◁ ((((srcAt d.coev (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ⊗ₘ 𝟙 T) ◁ (assocUnit A d.dual T).inv ≫ (tensorRightComp (srcAt d.coev (A ⊗ d.dual)) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) T).inv ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, ← whisker_exchange]
        bicategory
    _ = _ := by
        bicategory

/-- **[N₀]** (the right-identity re-nesting identity at the nesting letter `U_{A*} ⊗ a•`): the unnesting at `T` under
`U_{A*} ⊗ −`, split, followed by the entry squares of the two bricks, is the entry square of the slot cell followed by
the split of the composite content. -/
theorem zsOpenR_entry (d : TwoDualizableData A) (T : B) :
    whiskerRightIso (tlWhisk d.dual (d.slotEventsUnnestR T) ≪≫
          (tensorLeftComp d.dual (srcAt d.coev (A ⊗ (d.dual ⊗ T)))
            (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ T) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ lunit (d.dual ⊗ T)))).symm)
        (𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≪≫
      squarePaste (srcEntry d.coev d.dual A d.dual T) (sinkEntry d.dual A d.ev d.dual T) =
    slotEntry d.dual
        (srcAt d.coev (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) T ≪≫
      whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv A d.dual T)
        (hcSrc d.dual T (srcAt d.coev (A ⊗ d.dual))
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
  calc _ = whiskerRightIso (tlWhisk d.dual (d.slotEventsUnnestR T)) (𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≪≫
          (whiskerRightIso (tensorLeftComp d.dual (srcAt d.coev (A ⊗ (d.dual ⊗ T))) (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ T) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ lunit (d.dual ⊗ T)))).symm (𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≪≫
            squarePaste (tlComp₂₂ d.dual (srcEntry₀ d.coev A d.dual T)) (tlComp₂₂ d.dual (sinkEntry₀ A d.ev d.dual T))) := by
        rw [sinkEntry_eq_tlComp₂₂, srcEntry_eq_tlComp₂₂, whiskerRightIso_trans', Iso.trans_assoc]
    _ = whiskerRightIso (tlWhisk d.dual (d.slotEventsUnnestR T)) (𝟙 d.dual ⊗ₘ assocInv A d.dual T) ≪≫
          (tlComp₂₂ d.dual (squarePaste (srcEntry₀ d.coev A d.dual T) (sinkEntry₀ A d.ev d.dual T)) ≪≫
            whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (tensorLeftComp d.dual ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T)).symm) := by
        rw [tlComp₂₂_squarePaste]
        simp only [Iso.trans_assoc, whiskerLeftIso_trans_symm_self, Iso.trans_refl]
    _ = tlComp₂₂ d.dual (whiskerRightIso (d.slotEventsUnnestR T) (assocInv A d.dual T) ≪≫
            squarePaste (srcEntry₀ d.coev A d.dual T) (sinkEntry₀ A d.ev d.dual T)) ≪≫
          whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (tensorLeftComp d.dual ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T)).symm := by
        rw [tlComp₂₂_whiskerRightIso_trans, Iso.trans_assoc]
    _ = tlComp₂₂ d.dual (slotEntry₀ ((srcAt d.coev (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) T ≪≫
            whiskerLeftIso (assocInv A d.dual T) (tensorRightComp (srcAt d.coev (A ⊗ d.dual)) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) T).symm) ≪≫
          whiskerLeftIso (𝟙 d.dual ⊗ₘ assocInv A d.dual T) (tensorLeftComp d.dual ((srcAt d.coev (A ⊗ d.dual)) ⊗ₘ 𝟙 T) ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 T)).symm := by
        rw [zsOpenR_entry₀]
    _ = _ := by
        rw [tlComp₂₂_trans_whiskerLeftIso, slotEntry_eq_tlComp₂₂, hcSrc_eq_tlComp₁₂, whiskerLeftIso_trans', Iso.trans_assoc]

/-- The brick's `sinkUnregroup` is the unnesting's `sinkRegroupInv` (their units of `Φ ⊙ Φ•` agree,
`regroupCancel_eq_sinkNestCounitF`), up to the bracketing of `Φ`. -/
theorem sinkUnregroup_eq_sinkRegroupInv (d : TwoDualizableData A) (R : B) :
    sinkUnregroup d.ev d.dual R = d.sinkRegroupInv R ≪≫ (α_ _ _ _).symm := by
  rw [sinkUnregroup, regroupCancel_eq_sinkNestCounitF]
  ext
  simp only [sinkRegroupInv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    sinkNestCounitF_inv_eq, bicategoricalIsoComp, Iso.refl_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

section ExitLetter
set_option hygiene false in
local notation "E₁" => srcAt d.coev (A ⊗ d.dual)
set_option hygiene false in
local notation "E₆" => (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
set_option hygiene false in
local notation "E₂" => (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))
set_option hygiene false in
local notation "U²" => (𝟙 d.dual ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "RR" => (d.dual ⊗ T)
set_option hygiene false in
local notation "aR" => assoc A d.dual (d.dual ⊗ T)
set_option hygiene false in
local notation "aRi" => assocInv A d.dual (d.dual ⊗ T)
set_option hygiene false in
local notation "a₀" => assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ T)
set_option hygiene false in
local notation "s₁" => assoc d.dual (A ⊗ d.dual) (d.dual ⊗ T)
set_option hygiene false in
local notation "s₂" => (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ T))
set_option hygiene false in
local notation "E₆R" => (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ T)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ T))) ≫
  lunit (d.dual ⊗ (d.dual ⊗ T)))
set_option hygiene false in
local notation "bR" => (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ T)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ T))) ≫
  lunit (d.dual ⊗ (d.dual ⊗ T))))
set_option hygiene false in
local notation "aP" => srcAt d.coev (A ⊗ (d.dual ⊗ (d.dual ⊗ T)))
set_option hygiene false in
local notation "Φₛ" => srcNest A d.dual (A ⊗ d.dual) (d.dual ⊗ T)

/-- **The sink letter**: the exit square of the sink brick, its target re-bracketed by the tensorator, is the unit constraint
`tensorIdRight` on `E₂` followed by the sink half of the unnesting at `A* ⊗ T` (`assocNat_natural₃`,
`sinkUnregroup_eq_sinkRegroupInv`, the associativity of the tensorator). -/
theorem sinkExit_hom_comp_eq (d : TwoDualizableData A) (T : B) :
    (sinkExit d.dual A d.ev d.dual T).hom ≫ (a₀ ◁ (tensorLeftComp A s₁ s₂).inv) ▷ bR =
      (tensorIdRight E₂ d.dual T).hom ▷ aR ≫ (d.slotSinkEventUnnest RR).hom := by
  simp only [sinkExit, slotSinkEventUnnest, sinkUnregroup_eq_sinkRegroupInv, tensorLeftComp₃, tlWhisk_trans,
    tensorIdRight, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc, whiskerLeft_comp,
    ]
  rw [reassoc_of% (assocNat_natural₃ (𝟙 A) E₆ ((tensorFun B).mapId (d.dual, T)).hom)]
  calc _ = 𝟙 _ ⊗≫ (assocNat (𝟙 A) E₆ U²).hom ⊗≫
        a₀ ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 E₆ ×ₘ ((tensorFun B).mapId (d.dual, T)).hom)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (d.sinkRegroupInv RR).hom) ≫
          ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (α_ s₁ s₂ E₆R).inv) ≫ (tensorLeftComp A (s₁ ≫ s₂) E₆R).inv ≫
            (tensorLeftComp A s₁ s₂).inv ▷ (𝟙 A ⊗ₘ E₆R))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocNat (𝟙 A) E₆ U²).hom ⊗≫
        a₀ ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 E₆ ×ₘ ((tensorFun B).mapId (d.dual, T)).hom)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (d.sinkRegroupInv RR).hom) ≫
          ((tensorLeftComp A s₁ (s₂ ≫ E₆R)).inv ≫ (𝟙 A ⊗ₘ s₁) ◁ (tensorLeftComp A s₂ E₆R).inv ≫
            (α_ _ _ _).inv)) ⊗≫ 𝟙 _ := by
        rw [map₂_id_prod_associator_inv']
    _ = _ := by
        bicategory

/-- **[N₁]** (the right-identity unnesting identity at the closing letter `a`): the exit squares of the two bricks are
the fuse of the two contents, the exit square of the slot cell and the unnesting at `A* ⊗ T`. -/
theorem zsOpenR_exit (d : TwoDualizableData A) (T : B) :
    squarePaste (srcExit d.coev d.dual A d.dual T) (sinkExit d.dual A d.ev d.dual T) =
      whiskerRightIso
          (hcTgt d.dual T (srcAt d.coev (A ⊗ d.dual))
            (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).symm
          (assoc A d.dual (d.dual ⊗ T)) ≪≫
        slotExit d.dual
          (srcAt d.coev (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) T ≪≫
        whiskerLeftIso (assoc A d.dual (d.dual ⊗ T)) (d.slotEventsUnnestR (d.dual ⊗ T)) := by
  ext
  simp only [squarePaste_hom, srcExit, slotExit, slotEventsUnnestR, slotSrcEventUnnest, srcAcrossWL7F, srcAcrossWL7,
    bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫
        (E₁ ⊗ₘ U²) ◁ (((sinkExit d.dual A d.ev d.dual T).hom ≫ (a₀ ◁ (tensorLeftComp A s₁ s₂).inv) ▷ bR) ≫
          (α_ _ _ _).inv ▷ bR) ⊗≫
        (((tensorIdRight E₁ d.dual T).hom ▷ Φₛ ≫ (srcRegroup d.coev (A ⊗ d.dual) RR).inv) ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ aR)) ≫
          (srcBottomPast d.coev aR).inv) ▷ bR ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        (E₁ ⊗ₘ U²) ◁ (((tensorIdRight E₂ d.dual T).hom ▷ aR ≫ (d.slotSinkEventUnnest RR).hom) ≫
          (α_ _ _ _).inv ▷ bR) ⊗≫
        (((tensorIdRight E₁ d.dual T).hom ▷ Φₛ ≫ (srcRegroup d.coev (A ⊗ d.dual) RR).inv) ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ aR)) ≫
          (srcBottomPast d.coev aR).inv) ▷ bR ⊗≫ 𝟙 _ := by
        rw [sinkExit_hom_comp_eq d T]
    _ = 𝟙 _ ⊗≫
        ((E₁ ⊗ₘ U²) ◁ ((tensorIdRight E₂ d.dual T).hom ▷ aR ≫ (d.slotSinkEventUnnest RR).hom) ≫
          (tensorIdRight E₁ d.dual T).hom ▷ ((a₀ ≫ (𝟙 A ⊗ₘ s₁) ≫ (𝟙 A ⊗ₘ s₂)) ≫ bR)) ⊗≫
        ((srcRegroup d.coev (A ⊗ d.dual) RR).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ aR))) ▷ bR ⊗≫
        (srcBottomPast d.coev aR).inv ▷ bR ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        ((tensorIdRight E₁ d.dual T).hom ▷ ((E₂ ⊗ₘ U²) ≫ aR) ≫
          (E₁ ⊗ₘ 𝟙 RR) ◁ ((tensorIdRight E₂ d.dual T).hom ▷ aR ≫ (d.slotSinkEventUnnest RR).hom)) ⊗≫
        ((srcRegroup d.coev (A ⊗ d.dual) RR).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ aR))) ▷ bR ⊗≫
        (srcBottomPast d.coev aR).inv ▷ bR ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (tensorIdRight E₁ d.dual T).hom
          ((tensorIdRight E₂ d.dual T).hom ▷ aR ≫ (d.slotSinkEventUnnest RR).hom)]
    _ = 𝟙 _ ⊗≫
        ((tensorIdRight E₁ d.dual T).hom ▷ (E₂ ⊗ₘ U²) ≫ (E₁ ⊗ₘ 𝟙 RR) ◁ (tensorIdRight E₂ d.dual T).hom) ▷ aR ⊗≫
        (E₁ ⊗ₘ 𝟙 RR) ◁ (d.slotSinkEventUnnest RR).hom ⊗≫
        ((srcRegroup d.coev (A ⊗ d.dual) RR).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ aR))) ▷ bR ⊗≫
        (srcBottomPast d.coev aR).inv ▷ bR ⊗≫
        (((λ_ aR).hom ≫ (ρ_ aR).inv) ▷ aP) ▷ bR ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        ((hcTgt d.dual T E₁ E₂).inv ≫ (tensorIdRight (E₁ ≫ E₂) d.dual T).hom ≫ (tensorRightComp E₁ E₂ RR).inv) ▷ aR ⊗≫
        (E₁ ⊗ₘ 𝟙 RR) ◁ (d.slotSinkEventUnnest RR).hom ⊗≫
        ((srcRegroup d.coev (A ⊗ d.dual) RR).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ aR))) ▷ bR ⊗≫
        (srcBottomPast d.coev aR).inv ▷ bR ⊗≫
        (((assocUnit A d.dual RR).hom ▷ aR ≫ (α_ _ _ _).hom ≫ aR ◁ (assocCounit A d.dual RR).hom) ▷ aP) ▷ bR ⊗≫
        𝟙 _ := by
        rw [hcTgt_inv_tensorIdRight_tensorRightComp_inv, assoc_left_triangle]
    _ = 𝟙 _ ⊗≫
        ((hcTgt d.dual T E₁ E₂).inv ≫ (tensorIdRight (E₁ ≫ E₂) d.dual T).hom) ▷ aR ⊗≫
        (𝟙 _ ◁ ((tensorRightComp E₁ E₂ RR).inv ▷ aR ⊗≫ (E₁ ⊗ₘ 𝟙 RR) ◁ (d.slotSinkEventUnnest RR).hom ⊗≫
            ((srcRegroup d.coev (A ⊗ d.dual) RR).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ aR))) ▷ bR ⊗≫
            (srcBottomPast d.coev aR).inv ▷ bR) ≫
          (assocUnit A d.dual RR).hom ▷ ((aR ≫ aP) ≫ bR)) ⊗≫
        aR ◁ (((assocCounit A d.dual RR).hom ▷ aP) ▷ bR) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
        ((hcTgt d.dual T E₁ E₂).inv ≫ (tensorIdRight (E₁ ≫ E₂) d.dual T).hom) ▷ aR ⊗≫
        ((assocUnit A d.dual RR).hom ▷ (((E₁ ≫ E₂) ⊗ₘ 𝟙 RR) ≫ aR) ≫
          (aR ≫ aRi) ◁ ((tensorRightComp E₁ E₂ RR).inv ▷ aR ⊗≫ (E₁ ⊗ₘ 𝟙 RR) ◁ (d.slotSinkEventUnnest RR).hom ⊗≫
            ((srcRegroup d.coev (A ⊗ d.dual) RR).inv ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ aR))) ▷ bR ⊗≫
            (srcBottomPast d.coev aR).inv ▷ bR)) ⊗≫
        aR ◁ (((assocCounit A d.dual RR).hom ▷ aP) ▷ bR) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (assocUnit A d.dual RR).hom]
    _ = _ := by
        bicategory

end ExitLetter

/-- **The core of the right identity's zsopen squares, with the pair-level opening (H')**: the closed slot `Zs = T_A ⊗ U_{A*}`
crossing `⟦A* ▷ (A A*)⟧_T`, then the pair-level opening `slotIso (lowerTriangleOpen A*)` and the unnesting
`slotEventsUnnestR` at the rest `A* ⊗ T`, equals the opening and unnesting at `T` under `U_{A*} ⊗ −` followed by the two bricks
(the sink `E_6` across, the source `C_5` across, backwards). -/
theorem zsOpenR_core' (d : TwoDualizableData A) (T : B) :
    whiskerRightIso (tlComp₁₂ d.dual (slotIso (d.lowerTriangleOpen d.dual) T ≪≫ d.slotEventsUnnestR T)) (crossRA d T) ≪≫
        squarePaste (srcAcrossWL₀'' d.coev d.dual A d.dual T).symm (sinkAcrossCrossAbove d.dual A d.ev d.dual T) =
      slotAcrossCrossW d.dual (d.T ⊗ₘ 𝟙 d.dual) T ≪≫
        whiskerLeftIso (crossRA d T)
          (slotIso (d.lowerTriangleOpen d.dual) (d.dual ⊗ T) ≪≫ d.slotEventsUnnestR (d.dual ⊗ T)) := by
  have hs := slotAcrossCrossW_slotIso_iso d.dual (d.lowerTriangleOpen d.dual) T
  have key := paste_assembly (crossNestAssoc d.dual A d.dual T) (longCrossAssoc d.dual A d.dual A d.dual T)
    (tlWhisk d.dual (d.slotEventsUnnestR T) ≪≫
      (tensorLeftComp d.dual (srcAt d.coev (A ⊗ (d.dual ⊗ T)))
        (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ T) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ T)) ≫ lunit (d.dual ⊗ T)))).symm)
    (srcEntry d.coev d.dual A d.dual T) (crossNat (𝟙 d.dual) (srcAt d.coev (A ⊗ d.dual)) (𝟙 T))
    (srcExit d.coev d.dual A d.dual T)
    (sinkEntry d.dual A d.ev d.dual T)
    (crossNat (𝟙 d.dual) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (𝟙 T))
    (sinkExit d.dual A d.ev d.dual T)
    (slotEntry d.dual (srcAt d.coev (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) T)
    (crossNat (𝟙 d.dual) (srcAt d.coev (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))
      (𝟙 T))
    (slotExit d.dual (srcAt d.coev (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) T)
    (d.slotEventsUnnestR (d.dual ⊗ T))
    (hcSrc d.dual T (srcAt d.coev (A ⊗ d.dual)) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))
    (hcTgt d.dual T (srcAt d.coev (A ⊗ d.dual)) (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))
    (zsOpenR_entry d T) (squarePaste_crossNat_eq d.dual T _ _) (zsOpenR_exit d T)
  rw [← sinkAcrossCrossAbove_eq_compNat, ← srcAcrossWL₀''_symm_eq_compNat, ← slotAcrossCrossW_eq_compNat,
    whiskerRightIso_trans'] at key
  simp only [Iso.trans_assoc] at key
  rw [tlComp₁₂, tlWhisk_trans, whiskerRightIso_trans', whiskerRightIso_trans', whiskerLeftIso_trans']
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (slotAcrossCrossW d.dual (d.T ⊗ₘ 𝟙 d.dual) T), ← hs, Iso.trans_assoc]
  congr 1

end

end TwoDualizableData

end Cattrace
