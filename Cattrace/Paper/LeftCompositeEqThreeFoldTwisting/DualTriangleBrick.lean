import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle4
import Cattrace.Paper.DualTriangleEvents.Left
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif

/-!
# `lem_left_composite_dual_triangle_bridge`, the brick (B0): the dual-triangle square on the segment `E*_8, C*_7, C_1`

Hand-written. After (L1), (L2) and the reduction to a generic rest (`DualTriangle4`), the node's remaining content is the equation
`dtBrickLHS R = dtBrickRHS R` on the segment `E*_8, C*_7, C_1` under `C_c`: the detour collapses `E*_8 ⊙ C*_7` to the unit under `C_1`'s
strands (`T*_A` closed, `(△* ⊗ U)⁻¹`), inserts `E_x ⊙ E*_8` by the unit of `E ⊣ E*` (`π₀` through the slot's conjugation and the syllepsis
cancellations, `slotSinkSrc`), and collapses `C_1 ⊙ E_x` to the unit (`T_A` closed, `△⁻¹`); `pairCancel` cancels `C*_7 ⊙ C_1` under `E*_8`.
It is the dual-triangle square (`lem_dual_triangle_compare`, Figure 6.25) read in events on the stack `A ⊗ A*` — the four events, `dtbUT`,
`dtbLT`, `dtbCE` are the shared module `Cattrace.Paper.DualTriangleEvents` and the square `dtbSquare` (= `leftDualTriangle_events`) its part `.Left`
(`lem_dual_triangle_events`, both bridges' tails) — plus
the necklace bookkeeping: the slides of `C_1` under the block `E*_8 ⊙ C*_7`
(`dtbFront`), the slot's conjugation and the syllepsis cancellations around `π₀` (`dtbSlot`), the slides of `E*_8` past `C_1 ⊙ E_x`
(`dtbBack`). This module fixes the shapes; the four sub-lemmas are the work.

Structure: the bridges to the shared names and the cell `dtbK`; (1) `dtbSquare` (the shared square, imported); (3) `dtbSlot` from
(3a) `dtbSlotA` (coherence) and (3b) `dtbPhi_eq` = (B1) `dtbConjStep`, (B2) `dtbIsoStep`, (B3) `dtbSlotContent` (with (B3-i) `dtbKey1`,
(B3-ii) `dtbZigzag`, the interchange lemmas `dtbPullOut`, `dtbEvOut`), (B4) `dtbUnitStep`; (2) `dtbFront`; (4) `dtbBack`; the assembly
`dtBrickGen` through `dtBrickRHS_eq`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A)

/-- The shared module's `dtbTStarTensor` is the left set's `triangleStarTensor` (the same text). -/
theorem dtbTStarTensor_eq : dtbTStarTensor d = triangleStarTensor d := rfl

/-- The shared module's `dtbTriangleTensor` is the left set's `triangleTensor` (the same text). -/
theorem dtbTriangleTensor_eq : dtbTriangleTensor d = triangleTensor d := rfl

/-- The box `T*_A` on the third strand collapsed to the unit: `(△* ⊗ U)⁻¹` under `U_A ⊗ (U_{A*} ⊗ −)`, the unit boxes merged. -/
def dtbK : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 d.dual))) ⟶ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) :=
  (tlWhisk A (tlWhisk d.dual (triangleStarTensor d).symm)).hom ≫ (tlWhisk A (tensorIdIso d.dual (A ⊗ d.dual))).hom ≫
    (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).hom

/-! ### (3) The slot: the eight cells as one 2-cell on the slot's factor -/

/-- `b4` under `C_1`'s strand: the crossing `(c1A*, ccA) ↦ (ccA, c1A*)` before the slot. -/
abbrev dtbB4 : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ (A ⊗ (d.dual ⊗ d.dual)) :=
  𝟙 A ⊗ₘ (((assocInv d.dual A d.dual) ≫ ((braid d.dual A) ⊗ₘ 𝟙 d.dual)) ≫ (assoc A d.dual d.dual))

/-- `b5` under `C_1`'s strand: the crossing back after the slot. -/
abbrev dtbB5 : A ⊗ (A ⊗ (d.dual ⊗ d.dual)) ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  𝟙 A ⊗ₘ (((assocInv A d.dual d.dual) ≫ ((braid A d.dual) ⊗ₘ 𝟙 d.dual)) ≫ (assoc d.dual A d.dual))

/-- The slot `Z` on `(ccA, c1A*)` under `C_1`'s strand. -/
abbrev dtbZs (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) : A ⊗ (A ⊗ (d.dual ⊗ d.dual)) ⟶ A ⊗ (A ⊗ (d.dual ⊗ d.dual)) :=
  𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (Z ⊗ₘ 𝟙 d.dual) ≫ assoc A d.dual d.dual)

/-- The frame's map on the slot's factor (`dtGSlotMap` without `C_1 ◁` and the rest). -/
def dtbSMc {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (π : Z ⟶ Z') :
    dtbB4 d ≫ (dtbZs d Z ≫ dtbB5 d) ⟶ dtbB4 d ≫ (dtbZs d Z' ≫ dtbB5 d) :=
  dtbB4 d ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (assocInv A d.dual d.dual ◁ ((tensorFun B).map₂ (π ×ₘ 𝟙 (𝟙 d.dual)) ▷ assoc A d.dual d.dual))) ▷ dtbB5 d)

/-- The eight slot cells of the detour as one 2-cell from the box `T*_A` (under two strands) to `E_x ⊙ E*_8`. -/
noncomputable def dtbPhi : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (d.TStar ⊗ₘ 𝟙 d.dual))) ⟶ dtbEx d ≫ dtbE8 d :=
  (tlWhisk A (slotBoxUpper d.TStar d.dual)).inv ≫
  (tlWhisk A (slotIso (whiskerLeftIso (braid d.dual A) (braidNat d.TStar (𝟙 d.dual)) ≪⊗≫ whiskerRightIso (syllepsis d.dual A) (𝟙 d.dual ⊗ₘ d.TStar) ≪⊗≫ Iso.refl _ : (braid d.dual A ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual) ≅ 𝟙 d.dual ⊗ₘ d.TStar) d.dual)).inv ≫
  (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj ((d.TStar ⊗ₘ 𝟙 d.dual)) d.dual ≪⊗≫ Iso.refl _))).inv ≫
  dtbSMc d (triangleStarTensor d).inv ≫ dtbSMc d (pentLPiZ0 d) ≫
  (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj ((braid A d.dual ≫ d.ev ≫ d.evDual ≫ braid d.dual A)) d.dual ≪⊗≫ Iso.refl _))).hom ≫
  (tlWhisk A (slotIso (Iso.refl _ ≪⊗≫ whiskerRightIso (syllepsis d.dual A) (d.ev ≫ d.evDual ≫ braid d.dual A ≫ braid A d.dual) ≪⊗≫ whiskerLeftIso (d.ev ≫ d.evDual) (syllepsis d.dual A) ≪⊗≫ Iso.refl _ : (braid d.dual A ≫ (braid A d.dual ≫ d.ev ≫ d.evDual ≫ braid d.dual A) ≫ braid A d.dual) ≅ d.ev ≫ d.evDual) d.dual)).hom ≫
  (tlComp₁₂ A (slotSinkSrc d.ev d.evDual d.dual)).hom

/-- The 2-cell `U_X ⊗ σ` (`tlWhisk` on a 2-cell). -/
abbrev tlM (X : B) {Y Z : B} {s t : Y ⟶ Z} (σ : s ⟶ t) : 𝟙 X ⊗ₘ s ⟶ 𝟙 X ⊗ₘ t := (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ σ)

/-- (B3-i) The box `T*_A` carried through the braiding and collapsed equals the collapse on the other side: `braidNat` is natural in
`△*⁻¹` and trivial at the identities (`braidNat_natural`, `braidNat_id_id_inv`). -/
theorem dtbKey1 :
    (braidNat d.TStar (𝟙 d.dual)).inv ≫
        ((tensorFun B).map₂ (d.triangleStarIso.inv ×ₘ 𝟙 (𝟙 d.dual)) ≫ ((tensorFun B).mapId (A, d.dual)).hom) ▷ braid A d.dual =
      braid A d.dual ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangleStarIso.inv) ≫ ((tensorFun B).mapId (d.dual, A)).hom) ≫
        (ρ_ (braid A d.dual)).hom ≫ (λ_ (braid A d.dual)).inv := by
  rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, ← Category.assoc ((braidNat d.TStar (𝟙 d.dual)).inv),
    ← braidNat_natural_inv d.triangleStarIso.inv (𝟙 (𝟙 d.dual)), braidNat_id_id_inv]
  simp only [Category.assoc, Bicategory.inv_hom_whiskerRight, Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
/-- (B3-ii) The zig-zag of two syllepses `ν : u ≫ v ≅ 𝟙`, `ν' : v ≫ u ≅ 𝟙` under the symmetric axiom: a pair inserted by `ν⁻¹`, a
second pair inserted by `ν'⁻¹` inside it, then both cancelled by `ν`, is the identity. -/
theorem dtbZigzag {P Q : B} (u : P ⟶ Q) (v : Q ⟶ P) (ν : u ≫ v ≅ 𝟙 P) (ν' : v ≫ u ≅ 𝟙 Q)
    (sym : ν.hom ▷ u ≫ (λ_ u).hom = (α_ u v u).hom ≫ u ◁ ν'.hom ≫ (ρ_ u).hom) :
    ν.inv ≫ u ◁ ((λ_ v).inv ≫ ν'.inv ▷ v ≫ (α_ v u v).hom) ≫ (α_ u v (u ≫ v)).inv ≫
        ν.hom ▷ (u ≫ v) ≫ (λ_ (u ≫ v)).hom ≫ ν.hom = 𝟙 (𝟙 P) := by
  have hsym : u ◁ ν'.inv = (ρ_ u).hom ≫ (λ_ u).inv ≫ ν.inv ▷ u ≫ (α_ u v u).hom := by
    have e : u ◁ ν'.hom = (α_ u v u).inv ≫ ν.hom ▷ u ≫ (λ_ u).hom ≫ (ρ_ u).inv := by
      rw [reassoc_of% sym]; simp
    rw [← cancel_mono (u ◁ ν'.hom), ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id, e]
    simp
  have h1 : u ◁ (ν'.inv ▷ v) = (α_ u (𝟙 Q) v).inv ≫ (u ◁ ν'.inv) ▷ v ≫ (α_ u (v ≫ u) v).hom := by
    rw [Bicategory.whisker_assoc]; simp
  calc _ = ν.inv ≫ (λ_ (u ≫ v)).inv ≫ (α_ (𝟙 P) u v).inv ≫ ((ν.inv ▷ u) ▷ v ≫ (α_ (u ≫ v) u v).hom ≫ ν.hom ▷ (u ≫ v)) ≫
          (λ_ (u ≫ v)).hom ≫ ν.hom := by
        rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, h1, hsym]
        simp only [Category.assoc, Bicategory.comp_whiskerRight]
        bicategory
    _ = ν.inv ≫ (λ_ (u ≫ v)).inv ≫ (α_ (𝟙 P) u v).inv ≫ (α_ (𝟙 P) u v).hom ≫ (λ_ (u ≫ v)).hom ≫ ν.hom := by
        have h2 : ν.inv ▷ u ▷ v = (α_ (𝟙 P) u v).hom ≫ ν.inv ▷ (u ≫ v) ≫ (α_ (u ≫ v) u v).inv := by
          rw [Bicategory.whiskerRight_comp]; simp
        rw [h2]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
          Bicategory.id_whiskerRight, Category.id_comp]
    _ = 𝟙 (𝟙 P) := by simp

omit [SymmetricMonoidalBicategory B] in
/-- A pair inserted by `η` on `W`, then `θ : W ⟶ 𝟙` under the pair: `θ` comes out in front (the interchange law and the left unitor). -/
theorem dtbPullOut {P Q : B} (u : P ⟶ Q) (v : Q ⟶ P) (η : 𝟙 P ⟶ u ≫ v) {W : P ⟶ P} (θ : W ⟶ 𝟙 P) :
    (λ_ W).inv ≫ η ▷ W ≫ (α_ u v W).hom ≫ u ◁ (v ◁ θ) = θ ≫ (λ_ (𝟙 P)).inv ≫ η ▷ 𝟙 P ≫ (α_ u v (𝟙 P)).hom := by
  calc _ = (λ_ W).inv ≫ (η ▷ W ≫ (u ≫ v) ◁ θ) ≫ (α_ u v (𝟙 P)).hom := by bicategory
    _ = (λ_ W).inv ≫ (𝟙 P ◁ θ ≫ η ▷ 𝟙 P) ≫ (α_ u v (𝟙 P)).hom := by rw [Bicategory.whisker_exchange]
    _ = _ := by rw [Category.assoc, ← Bicategory.leftUnitor_inv_naturality_assoc]

omit [SymmetricMonoidalBicategory B] in
/-- A cell `η : 𝟙 ⟶ w` inserted inside the pair `v ≫ u` (itself inside `u ≫ v`), then both pairs cancelled by `ν`: `η` comes out at
the end (the interchange law twice and the unitors). -/
theorem dtbEvOut {P Q : B} (u : P ⟶ Q) (v : Q ⟶ P) (ν : u ≫ v ≅ 𝟙 P) {w : P ⟶ P} (η : 𝟙 P ⟶ w) :
    u ◁ ((v ◁ (η ▷ u)) ▷ v) ≫ u ◁ (α_ v (w ≫ u) v).hom ≫ u ◁ (v ◁ (α_ w u v).hom) ≫ (α_ u v (w ≫ u ≫ v)).inv ≫
        ν.hom ▷ (w ≫ u ≫ v) ≫ (λ_ (w ≫ u ≫ v)).hom ≫ w ◁ ν.hom ≫ (ρ_ w).hom =
      u ◁ (α_ v (𝟙 P ≫ u) v).hom ≫ u ◁ (v ◁ (α_ (𝟙 P) u v).hom) ≫ (α_ u v (𝟙 P ≫ u ≫ v)).inv ≫
        ν.hom ▷ (𝟙 P ≫ u ≫ v) ≫ (λ_ (𝟙 P ≫ u ≫ v)).hom ≫ 𝟙 P ◁ ν.hom ≫ (ρ_ (𝟙 P)).hom ≫ η := by
  calc _ = u ◁ (α_ v (𝟙 P ≫ u) v).hom ≫ u ◁ (v ◁ (α_ (𝟙 P) u v).hom) ≫ (α_ u v (𝟙 P ≫ u ≫ v)).inv ≫
          ((u ≫ v) ◁ (η ▷ (u ≫ v)) ≫ ν.hom ▷ (w ≫ u ≫ v)) ≫ (λ_ (w ≫ u ≫ v)).hom ≫ w ◁ ν.hom ≫ (ρ_ w).hom := by
        bicategory
    _ = u ◁ (α_ v (𝟙 P ≫ u) v).hom ≫ u ◁ (v ◁ (α_ (𝟙 P) u v).hom) ≫ (α_ u v (𝟙 P ≫ u ≫ v)).inv ≫
          ν.hom ▷ (𝟙 P ≫ u ≫ v) ≫ (𝟙 P ◁ (η ▷ (u ≫ v)) ≫ (λ_ (w ≫ u ≫ v)).hom) ≫ w ◁ ν.hom ≫ (ρ_ w).hom := by
        rw [Bicategory.whisker_exchange]; simp only [Category.assoc]
    _ = u ◁ (α_ v (𝟙 P ≫ u) v).hom ≫ u ◁ (v ◁ (α_ (𝟙 P) u v).hom) ≫ (α_ u v (𝟙 P ≫ u ≫ v)).inv ≫
          ν.hom ▷ (𝟙 P ≫ u ≫ v) ≫ (λ_ (𝟙 P ≫ u ≫ v)).hom ≫ (η ▷ (u ≫ v) ≫ w ◁ ν.hom) ≫ (ρ_ w).hom := by
        rw [Bicategory.leftUnitor_naturality]; simp only [Category.assoc]
    _ = u ◁ (α_ v (𝟙 P ≫ u) v).hom ≫ u ◁ (v ◁ (α_ (𝟙 P) u v).hom) ≫ (α_ u v (𝟙 P ≫ u ≫ v)).inv ≫
          ν.hom ▷ (𝟙 P ≫ u ≫ v) ≫ (λ_ (𝟙 P ≫ u ≫ v)).hom ≫ 𝟙 P ◁ ν.hom ≫ (η ▷ 𝟙 P ≫ (ρ_ w).hom) := by
        rw [← Bicategory.whisker_exchange]; simp only [Category.assoc]
    _ = _ := by rw [Bicategory.rightUnitor_naturality]

/-- The slot's content: the conjugated `(△* ⊗ U)⁻¹ ; π₀`, read between the two slot forms, is `U ⊗ △*⁻¹`, the unit constraint and
the unit of `E ⊣ E*`. -/
theorem dtbSlotContent :
    (whiskerLeftIso (braid d.dual A) (braidNat d.TStar (𝟙 d.dual)) ≪⊗≫ whiskerRightIso (syllepsis d.dual A) (𝟙 d.dual ⊗ₘ d.TStar) ≪⊗≫ Iso.refl _ :
        (braid d.dual A ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual) ≅ 𝟙 d.dual ⊗ₘ d.TStar).inv ≫
      braid d.dual A ◁ (((triangleStarTensor d).inv ≫ pentLPiZ0 d) ▷ braid A d.dual) ≫
      (Iso.refl _ ≪⊗≫ whiskerRightIso (syllepsis d.dual A) (d.ev ≫ d.evDual ≫ braid d.dual A ≫ braid A d.dual) ≪⊗≫ whiskerLeftIso (d.ev ≫ d.evDual) (syllepsis d.dual A) ≪⊗≫ Iso.refl _ :
        (braid d.dual A ≫ (braid A d.dual ≫ d.ev ≫ d.evDual ≫ braid d.dual A) ≫ braid A d.dual) ≅ d.ev ≫ d.evDual).hom =
    tlM d.dual d.triangleStarIso.inv ≫ (tensorIdIso d.dual A).hom ≫ d.evUnit := by
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv, triangleStarTensor_inv, pentLPiZ0, Category.assoc, Category.id_comp, Category.comp_id,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso]
  simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp]
  have hK := congrArg (fun z => braid d.dual A ◁ z) (dtbKey1 d)
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc] at hK
  rw [reassoc_of% hK, ← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp,
    reassoc_of% dtbPullOut (braid d.dual A) (braid A d.dual) (syllepsis d.dual A).inv]
  simp only [tlM, tensorIdIso, Category.assoc]
  refine congrArg (fun z => (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangleStarIso.inv) ≫ ((tensorFun B).mapId (d.dual, A)).hom ≫ z) ?_
  calc _ = ((λ_ (𝟙 (d.dual ⊗ A))).inv ≫ (syllepsis d.dual A).inv ▷ 𝟙 (d.dual ⊗ A) ≫
          (α_ (braid d.dual A) (braid A d.dual) (𝟙 (d.dual ⊗ A))).hom ≫ braid d.dual A ◁ (ρ_ (braid A d.dual)).hom ≫
          braid d.dual A ◁ (λ_ (braid A d.dual)).inv ≫ braid d.dual A ◁ ((syllepsis A d.dual).inv ▷ braid A d.dual) ≫
          braid d.dual A ◁ ((braid A d.dual ◁ (λ_ (braid d.dual A)).inv) ▷ braid A d.dual)) ≫
        (braid d.dual A ◁ ((braid A d.dual ◁ (d.evUnit ▷ braid d.dual A)) ▷ braid A d.dual) ≫
          braid d.dual A ◁ (α_ (braid A d.dual) ((d.ev ≫ d.evDual) ≫ braid d.dual A) (braid A d.dual)).hom ≫
          braid d.dual A ◁ (braid A d.dual ◁ (α_ (d.ev ≫ d.evDual) (braid d.dual A) (braid A d.dual)).hom) ≫
          (α_ (braid d.dual A) (braid A d.dual) ((d.ev ≫ d.evDual) ≫ braid d.dual A ≫ braid A d.dual)).inv ≫
          (syllepsis d.dual A).hom ▷ ((d.ev ≫ d.evDual) ≫ braid d.dual A ≫ braid A d.dual) ≫
          (λ_ ((d.ev ≫ d.evDual) ≫ braid d.dual A ≫ braid A d.dual)).hom ≫ (d.ev ≫ d.evDual) ◁ (syllepsis d.dual A).hom ≫
          (ρ_ (d.ev ≫ d.evDual)).hom) := by
        bicategory
    _ = ((λ_ (𝟙 (d.dual ⊗ A))).inv ≫ (syllepsis d.dual A).inv ▷ 𝟙 (d.dual ⊗ A) ≫
          (α_ (braid d.dual A) (braid A d.dual) (𝟙 (d.dual ⊗ A))).hom ≫ braid d.dual A ◁ (ρ_ (braid A d.dual)).hom ≫
          braid d.dual A ◁ (λ_ (braid A d.dual)).inv ≫ braid d.dual A ◁ ((syllepsis A d.dual).inv ▷ braid A d.dual) ≫
          braid d.dual A ◁ ((braid A d.dual ◁ (λ_ (braid d.dual A)).inv) ▷ braid A d.dual)) ≫
        (braid d.dual A ◁ (α_ (braid A d.dual) (𝟙 (d.dual ⊗ A) ≫ braid d.dual A) (braid A d.dual)).hom ≫
          braid d.dual A ◁ (braid A d.dual ◁ (α_ (𝟙 (d.dual ⊗ A)) (braid d.dual A) (braid A d.dual)).hom) ≫
          (α_ (braid d.dual A) (braid A d.dual) (𝟙 (d.dual ⊗ A) ≫ braid d.dual A ≫ braid A d.dual)).inv ≫
          (syllepsis d.dual A).hom ▷ (𝟙 (d.dual ⊗ A) ≫ braid d.dual A ≫ braid A d.dual) ≫
          (λ_ (𝟙 (d.dual ⊗ A) ≫ braid d.dual A ≫ braid A d.dual)).hom ≫ 𝟙 (d.dual ⊗ A) ◁ (syllepsis d.dual A).hom ≫
          (ρ_ (𝟙 (d.dual ⊗ A))).hom ≫ d.evUnit) := by
        rw [dtbEvOut (braid d.dual A) (braid A d.dual) (syllepsis d.dual A) d.evUnit]
    _ = ((syllepsis d.dual A).inv ≫
          braid d.dual A ◁ ((λ_ (braid A d.dual)).inv ≫ (syllepsis A d.dual).inv ▷ braid A d.dual ≫
            (α_ (braid A d.dual) (braid d.dual A) (braid A d.dual)).hom) ≫
          (α_ (braid d.dual A) (braid A d.dual) (braid d.dual A ≫ braid A d.dual)).inv ≫
          (syllepsis d.dual A).hom ▷ (braid d.dual A ≫ braid A d.dual) ≫ (λ_ (braid d.dual A ≫ braid A d.dual)).hom ≫
          (syllepsis d.dual A).hom) ≫ d.evUnit := by
        bicategory
    _ = d.evUnit := by
        rw [dtbZigzag (braid d.dual A) (braid A d.dual) (syllepsis d.dual A) (syllepsis A d.dual)
          (SymmetricMonoidalBicategory.syllepsis_symmetry d.dual A), Category.id_comp]


/-! ### The slot bookkeeping assembled -/

/-- `U_X ⊗ −` on 2-cells is functorial. -/
theorem tlM_comp (X : B) {Y Z : B} {s t u : Y ⟶ Z} (σ : s ⟶ t) (τ : t ⟶ u) : tlM X σ ≫ tlM X τ = tlM X (σ ≫ τ) := by
  rw [tlM, tlM, tlM, ← PrelaxFunctor.map₂_comp]
  exact congrArg _ (Prod.ext (by simp) rfl)

/-- `U_X ⊗ −` on the identity 2-cell. -/
theorem tlM_id (X : B) {Y Z : B} (s : Y ⟶ Z) : tlM X (𝟙 s) = 𝟙 (𝟙 X ⊗ₘ s) := by
  rw [tlM]; exact (tensorFun B).map₂_id _

/-- The slot cell is functorial in the slot's content. -/
theorem slotCell_comp {y₁ y₂ : B} {Z Z' Z'' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (σ : Z ⟶ Z') (τ : Z' ⟶ Z'') (R : B) :
    slotCell σ R ≫ slotCell τ R = slotCell (σ ≫ τ) R := by
  simp only [slotCell, ← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  congr 3
  exact Prod.ext rfl (by simp)

/-- `tlWhisk` on an iso, its `hom`. -/
theorem tlWhisk_hom (X : B) {Y Z : B} {a a' : Y ⟶ Z} (h : a ≅ a') : (tlWhisk X h).hom = tlM X h.hom := by
  simp [tlWhisk, tlM]

/-- `tlWhisk` on an iso, its `inv`. -/
theorem tlWhisk_inv (X : B) {Y Z : B} {a a' : Y ⟶ Z} (h : a ≅ a') : (tlWhisk X h).inv = tlM X h.inv := by
  simp [tlWhisk, tlM]

/-- `slotIso e R`'s inverse is the slot cell of `e.inv` (the twin of `slotIso_hom_eq_slotCell`). -/
theorem slotIso_inv_eq_slotCell {y₁ y₂ : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e : Z ≅ Z') (R : B) :
    (slotIso e R).inv = slotCell e.inv R := by
  simp [slotIso, slotCell]

/-- The engine's `Iso.refl _ ≪⊗≫ slotConj Z T ≪⊗≫ Iso.refl _` is `slotConj Z T` (the coherence wrappers are identities). -/
theorem dtbConjWrap_hom (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) :
    (Iso.refl _ ≪⊗≫ slotConj Z d.dual ≪⊗≫ Iso.refl _ :
      ((assocInv d.dual A d.dual ≫ (braid d.dual A ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual d.dual) ≫
        (assocInv A d.dual d.dual ≫ (Z ⊗ₘ 𝟙 d.dual) ≫ assoc A d.dual d.dual) ≫
        ((assocInv A d.dual d.dual ≫ (braid A d.dual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual) ≅
      assocInv d.dual A d.dual ≫ ((braid d.dual A ≫ Z ≫ braid A d.dual) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual).hom =
    (slotConj Z d.dual).hom := by
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- `tlComp₃₁` of the wrapped `slotConj`, its `hom`: the tensorator then `U_A ⊗ slotConj`. -/
theorem dtbC31hom (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) :
    (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj Z d.dual ≪⊗≫ Iso.refl _))).hom =
      (tensorLeftComp₃ A _ _ _).hom ≫ tlM A (slotConj Z d.dual).hom := by
  rw [tlComp₃₁, Iso.trans_hom, tlWhisk_hom, dtbConjWrap_hom]

/-- The same for the inverse. -/
theorem dtbConjWrap_inv (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) :
    (Iso.refl _ ≪⊗≫ slotConj Z d.dual ≪⊗≫ Iso.refl _ :
      ((assocInv d.dual A d.dual ≫ (braid d.dual A ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual d.dual) ≫
        (assocInv A d.dual d.dual ≫ (Z ⊗ₘ 𝟙 d.dual) ≫ assoc A d.dual d.dual) ≫
        ((assocInv A d.dual d.dual ≫ (braid A d.dual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual) ≅
      assocInv d.dual A d.dual ≫ ((braid d.dual A ≫ Z ≫ braid A d.dual) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual).inv =
    (slotConj Z d.dual).inv := by
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Category.id_comp, Category.comp_id]
  bicategory

/-- `tlComp₃₁` of the wrapped `slotConj`, its `inv`. -/
theorem dtbC31inv (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) :
    (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj Z d.dual ≪⊗≫ Iso.refl _))).inv =
      tlM A (slotConj Z d.dual).inv ≫ (tensorLeftComp₃ A _ _ _).inv := by
  rw [tlComp₃₁, Iso.trans_inv, tlWhisk_inv, dtbConjWrap_inv]

/-- The tensorator on three factors is natural in the middle one. -/
theorem tlC3_mid (X : B) {Y Z₁ Z₂ W : B} (a : Y ⟶ Z₁) {b b' : Z₁ ⟶ Z₂} (c : Z₂ ⟶ W) (σ : b ⟶ b') :
    (tensorLeftComp₃ X a b c).inv ≫ (𝟙 X ⊗ₘ a) ◁ (tlM X σ ▷ (𝟙 X ⊗ₘ c)) ≫ (tensorLeftComp₃ X a b' c).hom =
      tlM X (a ◁ (σ ▷ c)) := by
  simp only [tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
    Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [tensorLeftComp_natural_left, Iso.inv_hom_id_assoc, tensorLeftComp_natural_right, Iso.inv_hom_id_assoc]

/-- (B1) The slot conjugations around the slot map: the conjugated slot map (`slotConj_natural₂`, the tensorator's naturality). -/
theorem dtbConjStep {Z₁ Z₀ : A ⊗ d.dual ⟶ A ⊗ d.dual} (θ : Z₁ ⟶ Z₀) :
    (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj Z₁ d.dual ≪⊗≫ Iso.refl _))).inv ≫ dtbSMc d θ ≫
        (tlComp₃₁ A ((Iso.refl _ ≪⊗≫ slotConj Z₀ d.dual ≪⊗≫ Iso.refl _))).hom =
      tlM A (slotCell (braid d.dual A ◁ θ ▷ braid A d.dual) d.dual) := by
  have hm := tlC3_mid A ((assocInv d.dual A d.dual ≫ (braid d.dual A ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual d.dual)
    ((assocInv A d.dual d.dual ≫ (braid A d.dual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual) (slotCell θ d.dual)
  rw [dtbC31inv, dtbC31hom]
  unfold dtbSMc
  simp only [Category.assoc]
  rw [reassoc_of% hm, tlM_comp, tlM_comp, slotConj_natural₂, Iso.inv_hom_id_assoc]

/-- (B2) `slotIso`s around a slot cell: one slot cell. -/
theorem dtbIsoStep {y₁ y₂ : B} {Z₁ Z₂ Z₃ Z₄ : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (e₁ : Z₁ ≅ Z₂) (σ : Z₁ ⟶ Z₃) (e₂ : Z₃ ≅ Z₄) (R : B) :
    (tlWhisk A (slotIso e₁ R)).inv ≫ tlM A (slotCell σ R) ≫ (tlWhisk A (slotIso e₂ R)).hom =
      tlM A (slotCell (e₁.inv ≫ σ ≫ e₂.hom) R) := by
  rw [tlWhisk_inv, tlWhisk_hom, slotIso_inv_eq_slotCell, slotIso_hom_eq_slotCell, tlM_comp, tlM_comp, slotCell_comp,
    slotCell_comp]

/-- The unit slot followed by the slot cell of the unit constraint and of `evUnit` is `dtbEvUnitSlot`. -/
theorem dtbUnitSlotTail :
    (unitSlot d.dual A d.dual).inv ≫ slotCell (tensorIdIso d.dual A).hom d.dual ≫ slotCell d.evUnit d.dual =
      dtbEvUnitSlot d := by
  have hc : (tensorIdLeft d.dual A (𝟙 d.dual)).inv ▷ assoc d.dual A d.dual ≫
      (tensorFun B).map₂ ((tensorIdIso d.dual A).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷ assoc d.dual A d.dual = 𝟙 _ := by
    rw [← Bicategory.comp_whiskerRight, tensorIdLeft, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
      ← PrelaxFunctor.map₂_comp, tensorIdIso]
    rw [show (((tensorFun B).mapId (d.dual, A)).inv ×ₘ 𝟙 (𝟙 d.dual)) ≫ (((tensorFun B).mapId (d.dual, A)).hom ×ₘ 𝟙 (𝟙 d.dual)) =
      𝟙 _ from Prod.ext (by simp) (by simp)]
    rw [PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight]
  simp only [unitSlot, slotCell, Iso.trans_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, Bicategory.comp_whiskerRight]
  rw [hc, Category.comp_id]
  simp only [dtbEvUnitSlot]

/-- (B4) The box `T*_A` read as the slot `U ⊗ T*_A`, then the slot's content collapsed and `C_E`: the box collapsed, the unit slot
and `C_E` (`slotBoxUpper_natural`, `slotBoxUpper_id`). -/
theorem dtbUnitStep :
    (slotBoxUpper d.TStar d.dual).inv ≫
        slotCell (tlM d.dual d.triangleStarIso.inv ≫ (tensorIdIso d.dual A).hom ≫ d.evUnit) d.dual =
      tlM d.dual (triangleStarTensor d).inv ≫ (tensorIdIso d.dual (A ⊗ d.dual)).hom ≫ dtbEvUnitSlot d := by
  have h1 := congrArg Iso.hom (slotBoxUpper_natural (y₁ := d.dual) d.triangleStarIso.symm d.dual)
  simp only [Iso.trans_hom, slotIso_hom_eq_slotCell, tlWhisk_hom, Iso.symm_hom] at h1
  have h2 : (slotBoxUpper d.TStar d.dual).inv ≫ slotCell (tlM d.dual d.triangleStarIso.inv) d.dual =
      tlM d.dual (trWhisk d.triangleStarIso.symm d.dual).hom ≫ (slotBoxUpper (𝟙 A) d.dual).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h3 : (trWhisk d.triangleStarIso.symm d.dual).hom = (tensorFun B).map₂ (d.triangleStarIso.inv ×ₘ 𝟙 (𝟙 d.dual)) := by
    simp [trWhisk]
  rw [← slotCell_comp, ← slotCell_comp, reassoc_of% h2, slotBoxUpper_id, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, tlWhisk_hom]
  simp only [Category.assoc]
  rw [dtbUnitSlotTail, triangleStarTensor_inv, ← tlM_comp, h3, Category.assoc]
  rfl



variable (M N P : A ⟶ A) (R : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ unitObj B)

/-- The block `E*_8 ⊙ C*_7` under `C_1`'s strands, closed to the box `T*_A`, split as the tensorator and `upperTriangleOpen` under
`U_A ⊗ (U_{A*} ⊗ −)`. -/
theorem dtbSplitOpen :
    (tlComp₁₂ A (tlComp₁₂ d.dual (upperTriangleOpen d d.dual))).inv =
      (tlComp₂₁ A (tensorLeftComp d.dual (dtbE8 d) (dtbC7 d))).hom ≫ tlM A (tlM d.dual (upperTriangleOpen d d.dual).inv) := by
  simp only [tlComp₁₂, tlComp₂₁, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, tlWhisk_inv, tlWhisk_hom, ← tlM_comp, Category.assoc]

/-- The unit constraints of the collapse cancel those of `srcBottomPast_id`. -/
theorem dtbUnitsCancel :
    ((tensorFun B).mapId (A, d.dual ⊗ (A ⊗ d.dual))).inv ≫ (tlWhisk A ((tensorFun B).mapId (d.dual, A ⊗ d.dual))).inv ≫
        tlM A (tensorIdIso d.dual (A ⊗ d.dual)).hom ≫ (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).hom = 𝟙 _ := by
  rw [tlWhisk_inv, tensorIdIso, tensorIdIso, ← Category.assoc (tlM A _), tlM_comp, Iso.inv_hom_id, tlM_id, Category.id_comp,
    Iso.inv_hom_id]

/-- **(2) The front**: `C_1` slid under `E*_8 ⊙ C*_7` (two `srcBottomPast`), the block closed to `T*_A` and collapsed there, equals the
block collapsed before `C_1` (the carry of a source past a composite, `srcBottomPast_comp`; its naturality in the 2-cell
`dtbUT⁻¹`, `srcBottomPast_natural_right`; its value at the identity, `srcBottomPast_id`). -/
theorem dtbFront :
    (dtGBStep6 d M N P R).inv ≫ (dtGBStep5 d M N P R).inv ≫ (dtGBStep4 d M N P R).inv ≫
        dtbC1 d ◁ (dtbK d ▷ R ≫ (λ_ R).hom) =
      (α_ (dtbE8 d) (dtbC7 d) (dtbC1 d ≫ R)).inv ≫ (dtbUT d).inv ▷ (dtbC1 d ≫ R) ≫ (λ_ (dtbC1 d ≫ R)).hom := by
  have hcomp := congrArg Iso.hom (srcBottomPast_comp d.coev (dtbE8 d) (dtbC7 d))
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom] at hcomp
  have hnat := srcBottomPast_natural_right d.coev (dtbUT d).inv
  have hid := congrArg Iso.hom (srcBottomPast_id (R := A ⊗ d.dual) d.coev)
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Bicategory.whiskerLeftIso_hom] at hid
  have hUT : tlM A (tlM d.dual (upperTriangleOpen d d.dual).inv) ≫ tlM A (tlM d.dual (triangleStarTensor d).inv) =
      tlM A (tlM d.dual (dtbUT d).inv) := by
    rw [tlM_comp, tlM_comp, dtbUT, Iso.trans_inv, dtbTStarTensor_eq]
  calc (dtGBStep6 d M N P R).inv ≫ (dtGBStep5 d M N P R).inv ≫ (dtGBStep4 d M N P R).inv ≫
        dtbC1 d ◁ (dtbK d ▷ R ≫ (λ_ R).hom)
      = (α_ (dtbE8 d) (dtbC7 d) (dtbC1 d ≫ R)).inv ≫ (α_ (dtbE8 d ≫ dtbC7 d) (dtbC1 d) R).inv ≫
          ((srcBottomPast d.coev (dtbE8 d ≫ dtbC7 d)).hom ≫ dtbC1 d ◁ tlM A (tlM d.dual (dtbUT d).inv)) ▷ R ≫
          (α_ (dtbC1 d) _ R).hom ≫
          dtbC1 d ◁ ((tlM A (tensorIdIso d.dual (A ⊗ d.dual)).hom ≫ (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).hom) ▷ R ≫
            (λ_ R).hom) := by
        rw [hcomp, ← hUT, squarePaste_hom]
        simp only [dtGBStep4, dtGBStep5, dtGBStep6, dtbK, dtbSplitOpen, tlWhisk_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
          Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, Category.assoc]
        bicategory
    _ = (α_ (dtbE8 d) (dtbC7 d) (dtbC1 d ≫ R)).inv ≫ (α_ (dtbE8 d ≫ dtbC7 d) (dtbC1 d) R).inv ≫
          ((dtbUT d).inv ▷ dtbC1 d ≫ (srcBottomPast d.coev (𝟙 (A ⊗ d.dual))).hom) ▷ R ≫ (α_ (dtbC1 d) _ R).hom ≫
          dtbC1 d ◁ ((tlM A (tensorIdIso d.dual (A ⊗ d.dual)).hom ≫ (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).hom) ▷ R ≫
            (λ_ R).hom) := by
        rw [hnat]
    _ = (α_ (dtbE8 d) (dtbC7 d) (dtbC1 d ≫ R)).inv ≫ (α_ (dtbE8 d ≫ dtbC7 d) (dtbC1 d) R).inv ≫
          ((dtbUT d).inv ▷ dtbC1 d ≫ (λ_ (dtbC1 d)).hom ≫ (ρ_ (dtbC1 d)).inv) ▷ R ≫ (α_ (dtbC1 d) (𝟙 _) R).hom ≫
          dtbC1 d ◁ ((((tensorFun B).mapId (A, d.dual ⊗ (A ⊗ d.dual))).inv ≫
            (tlWhisk A ((tensorFun B).mapId (d.dual, A ⊗ d.dual))).inv ≫
            tlM A (tensorIdIso d.dual (A ⊗ d.dual)).hom ≫ (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).hom) ▷ R ≫ (λ_ R).hom) := by
        rw [hid]
        bicategory
    _ = _ := by
        rw [dtbUnitsCancel, Bicategory.id_whiskerRight, Category.id_comp]
        bicategory

/-- (3a) The eight slot cells of the detour are `dtbPhi` on the slot's factor under `C_1`, up to the associators. -/
theorem dtbSlotA :
    (dtGBStep3 d M N P R).inv ≫ (dtGBStep2 d M N P R).inv ≫ (dtGBStep1 d M N P R).inv ≫
        dtGSlotMap d M N P R (triangleStarTensor d).inv ≫ dtGSlotMap d M N P R (pentLPiZ0 d) ≫
        (dtGRStep1 d M N P R).hom ≫ (dtGRStep2 d M N P R).hom ≫ (dtGRStep3 d M N P R).hom =
      dtbC1 d ◁ (dtbPhi d ▷ R ≫ (α_ (dtbEx d) (dtbE8 d) R).hom) := by
  simp only [dtGBStep1, dtGBStep2, dtGBStep3, dtGSlotMap, dtGRStep1, dtGRStep2, dtGRStep3, dtbPhi, dtbSMc,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, Category.assoc]
  bicategory

/-- The slot map on the slot's factor is functorial. -/
theorem dtbSMc_comp {Z Z' Z'' : A ⊗ d.dual ⟶ A ⊗ d.dual} (π : Z ⟶ Z') (π' : Z' ⟶ Z'') :
    dtbSMc d π ≫ dtbSMc d π' = dtbSMc d (π ≫ π') := by
  unfold dtbSMc
  rw [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight, tlM_comp, slotCell_comp]

/-- (3b) The eight slot cells are the collapse of the box and `C_E`. -/
theorem dtbPhi_eq : dtbPhi d = dtbK d ≫ dtbCE d := by
  unfold dtbPhi
  rw [← Category.assoc (dtbSMc d _), dtbSMc_comp, reassoc_of% dtbConjStep, reassoc_of% dtbIsoStep, dtbSlotContent,
    tlWhisk_inv, ← Category.assoc, tlM_comp, dtbUnitStep]
  unfold dtbK dtbCE
  rw [tlWhisk_hom, tlWhisk_hom, tlWhisk_hom, Iso.symm_hom, ← tlM_comp, ← tlM_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]


/-- **(3) The slot**: from the box `T*_A` under `C_1`'s strands to `E_x ⊙ E*_8`: the slot forms (`slotBoxUpper`, `slotIso`, `slotConj`),
the slot maps `(△* ⊗ U)⁻¹`, `π₀`, the conjugation and the syllepsis cancellations, `slotSinkSrc` — equal `dtbK` then `C_E`. -/
theorem dtbSlot :
    (dtGBStep3 d M N P R).inv ≫ (dtGBStep2 d M N P R).inv ≫ (dtGBStep1 d M N P R).inv ≫
        dtGSlotMap d M N P R (triangleStarTensor d).inv ≫ dtGSlotMap d M N P R (pentLPiZ0 d) ≫
        (dtGRStep1 d M N P R).hom ≫ (dtGRStep2 d M N P R).hom ≫ (dtGRStep3 d M N P R).hom =
      dtbC1 d ◁ ((dtbK d ≫ dtbCE d) ▷ R ≫ (α_ (dtbEx d) (dtbE8 d) R).hom) := by
  rw [dtbSlotA, dtbPhi_eq]

/-- `triangleTensor⁻¹` on the nose: `(△⁻¹ ⊗ U) ; ι`. -/
theorem dtbTriangleTensor_inv :
    (triangleTensor d).inv = (tensorFun B).map₂ (d.triangle.inv ×ₘ 𝟙 (𝟙 d.dual)) ≫ ((tensorFun B).mapId (A, d.dual)).hom := rfl

/-- **(4) The back**: `E*_8` slid before `E_x` and `C_1` (`sinkBottomPast`, `srcBottomPast`), `C_1 ⊙ E_x` closed to `T_A` and collapsed
(`△⁻¹`, the unit box), equals `C_1 ⊙ E_x` collapsed in place: the slide law of the opened lower triangle (`lowerTriangleOpen_slide`),
then `blockInterchange`'s naturality in the box and its value at the identity box. -/
theorem dtbBack :
    (dtGTStep3 d M N P R).inv ≫ (dtGTStep2 d M N P R).inv ≫ (dtGTStep1 d M N P R).inv ≫ dtGTri d M N P R ≫ dtGUnit d M N P R =
      (α_ (dtbC1 d) (dtbEx d) (dtbE8 d ≫ R)).inv ≫ (dtbLT d).inv ▷ (dtbE8 d ≫ R) ≫ (λ_ (dtbE8 d ≫ R)).hom := by
  have hslide := d.lowerTriangleOpen_slide (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)
  have hK : dtbC1 d ◁ (tlComp₂₂ A (sinkBottomPast d.ev (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).inv ≫
      (α_ _ _ _).inv ≫ (srcBottomPast d.coev (dtbE8 d)).inv ▷
        (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫
      (α_ _ _ _).hom ≫ dtbE8 d ◁ (d.lowerTriangleOpen (d.dual ⊗ (A ⊗ d.dual))).inv =
      (α_ (dtbC1 d) (dtbEx d) (dtbE8 d)).inv ≫ (d.lowerTriangleOpen d.dual).inv ▷ dtbE8 d ≫
        (blockInterchange d.T (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).inv := by
    rw [← cancel_epi ((d.lowerTriangleOpen d.dual).hom ▷ dtbE8 d ≫ (α_ (dtbC1 d) (dtbEx d) (dtbE8 d)).hom)]
    simp only [Category.assoc]
    rw [reassoc_of% hslide]
    simp only [Iso.hom_inv_id_assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.comp_id,
      Bicategory.hom_inv_whiskerRight_assoc]
  have hnat : (blockInterchange d.T (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).inv ≫
      dtbE8 d ◁ (tensorFun B).map₂ (d.triangle.inv ×ₘ 𝟙 (𝟙 (d.dual ⊗ (A ⊗ d.dual)))) =
      (tensorFun B).map₂ (d.triangle.inv ×ₘ 𝟙 (𝟙 d.dual)) ▷ dtbE8 d ≫
        (blockInterchange (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← blockInterchange_natural_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hidL : (blockInterchange (𝟙 A) (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).inv ≫
      dtbE8 d ◁ ((tensorFun B).mapId (A, d.dual ⊗ (A ⊗ d.dual))).hom =
      ((tensorFun B).mapId (A, d.dual)).hom ▷ dtbE8 d ≫ (λ_ (dtbE8 d)).hom ≫ (ρ_ (dtbE8 d)).inv := by
    rw [blockInterchange_id_left_inv, unitSwapIso_hom]
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id]
  calc (dtGTStep3 d M N P R).inv ≫ (dtGTStep2 d M N P R).inv ≫ (dtGTStep1 d M N P R).inv ≫ dtGTri d M N P R ≫ dtGUnit d M N P R
      = dtbC1 d ◁ (α_ (dtbEx d) (dtbE8 d) R).inv ≫ (α_ (dtbC1 d) (dtbEx d ≫ dtbE8 d) R).inv ≫
        (dtbC1 d ◁ (tlComp₂₂ A (sinkBottomPast d.ev (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))).inv ≫
          (α_ _ _ _).inv ≫ (srcBottomPast d.coev (dtbE8 d)).inv ▷
            (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual)))) ≫
          (α_ _ _ _).hom ≫ dtbE8 d ◁ (d.lowerTriangleOpen (d.dual ⊗ (A ⊗ d.dual))).inv) ▷ R ≫
        (α_ (dtbE8 d) (d.T ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) R).hom ≫
        dtbE8 d ◁ ((tensorFun B).map₂ (d.triangle.inv ×ₘ 𝟙 (𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ▷ R) ≫
        dtbE8 d ◁ (((tensorFun B).mapId (A, d.dual ⊗ (A ⊗ d.dual))).hom ▷ R ≫ (λ_ R).hom) := by
        simp only [dtGTStep1, dtGTStep2, dtGTStep3, dtGTri, dtGUnit, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
          Bicategory.whiskerRightIso_inv, Category.assoc]
        bicategory
    _ = dtbC1 d ◁ (α_ (dtbEx d) (dtbE8 d) R).inv ≫ (α_ (dtbC1 d) (dtbEx d ≫ dtbE8 d) R).inv ≫
        ((α_ (dtbC1 d) (dtbEx d) (dtbE8 d)).inv ≫ (d.lowerTriangleOpen d.dual).inv ▷ dtbE8 d ≫
          ((blockInterchange d.T (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).inv ≫
            dtbE8 d ◁ (tensorFun B).map₂ (d.triangle.inv ×ₘ 𝟙 (𝟙 (d.dual ⊗ (A ⊗ d.dual)))) ≫
            dtbE8 d ◁ ((tensorFun B).mapId (A, d.dual ⊗ (A ⊗ d.dual))).hom)) ▷ R ≫
        (α_ (dtbE8 d) (𝟙 _) R).hom ≫ dtbE8 d ◁ (λ_ R).hom := by
        rw [hK]
        bicategory
    _ = dtbC1 d ◁ (α_ (dtbEx d) (dtbE8 d) R).inv ≫ (α_ (dtbC1 d) (dtbEx d ≫ dtbE8 d) R).inv ≫
        ((α_ (dtbC1 d) (dtbEx d) (dtbE8 d)).inv ≫ (d.lowerTriangleOpen d.dual).inv ▷ dtbE8 d ≫
          ((tensorFun B).map₂ (d.triangle.inv ×ₘ 𝟙 (𝟙 d.dual)) ▷ dtbE8 d ≫
            ((tensorFun B).mapId (A, d.dual)).hom ▷ dtbE8 d ≫ (λ_ (dtbE8 d)).hom ≫ (ρ_ (dtbE8 d)).inv)) ▷ R ≫
        (α_ (dtbE8 d) (𝟙 _) R).hom ≫ dtbE8 d ◁ (λ_ R).hom := by
        rw [reassoc_of% hnat, hidL]
    _ = _ := by
        rw [dtbLT, Iso.trans_inv, dtbTriangleTensor_eq, dtbTriangleTensor_inv]
        bicategory

/-- The right side of the brick through the square: `P_C` under `E*_8`, whiskered by the rest, in the detour's shape. -/
theorem dtBrickRHS_eq :
    dtBrickRHS d M N P R =
      (α_ (dtbE8 d) (dtbC7 d) (dtbC1 d ≫ R)).inv ≫ (dtbUT d).inv ▷ (dtbC1 d ≫ R) ≫ (λ_ (dtbC1 d ≫ R)).hom ≫
        dtbC1 d ◁ ((λ_ R).inv ≫ dtbCE d ▷ R ≫ (α_ (dtbEx d) (dtbE8 d) R).hom) ≫
        (α_ (dtbC1 d) (dtbEx d) (dtbE8 d ≫ R)).inv ≫ (dtbLT d).inv ▷ (dtbE8 d ≫ R) ≫ (λ_ (dtbE8 d ≫ R)).hom := by
  unfold dtBrickRHS
  calc _ = dtbE8 d ◁ (α_ (dtbC7 d) (dtbC1 d) R).inv ≫ (α_ (dtbE8 d) (dtbC7 d ≫ dtbC1 d) R).inv ≫
          (dtbE8 d ◁ pairCancel d.coevDual d.coev d.coevCounit ≫ (ρ_ (dtbE8 d)).hom) ▷ R := by bicategory
    _ = _ := by rw [dtbSquare]; bicategory

/-- **The brick** with a generic rest: the four sub-lemmas assembled. -/
theorem dtBrickGen : dtBrickLHS d M N P R = dtBrickRHS d M N P R := by
  unfold dtBrickLHS
  rw [reassoc_of% dtbSlot d M N P R, dtbBack d M N P R]
  have e : dtbC1 d ◁ ((dtbK d ≫ dtbCE d) ▷ R ≫ (α_ (dtbEx d) (dtbE8 d) R).hom) =
      dtbC1 d ◁ (dtbK d ▷ R ≫ (λ_ R).hom) ≫ dtbC1 d ◁ ((λ_ R).inv ≫ dtbCE d ▷ R ≫ (α_ (dtbEx d) (dtbE8 d) R).hom) := by
    bicategory
  rw [e, Category.assoc, reassoc_of% dtbFront d M N P R, dtBrickRHS_eq]

end TwoDualizableData

end Cattrace
