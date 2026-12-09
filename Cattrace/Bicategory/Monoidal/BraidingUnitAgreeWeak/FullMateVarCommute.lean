import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.TriangleKitLean
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevAssocDemate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# The full reversal commutes with the edge reversals (V2), (V4) — region B3b's brick for `π₄`

DAG node `lem_braiding_unit_agree_weak_fullmate_var_commute` (G3). Stay's reversal of an edge of a 2-cell along an adjoint
equivalence (`ccb.tex` lines 666-688; the project's `varSrcFirst`, `varTgtFirst`, `varSrcLast`, `varTgtLast`, Struct.lean l. 177-200)
and the full reversal `fullMate` (Struct.lean l. 204) of an invertible 2-cell between composites of adjoint equivalences. The
landed one-edge statement `fullMate_compCounit₂_eq_varTgtLast` (`Cattrace.Bicategory.VerticalMate` l. 583: the full reversal along a
composite counit is the iterated single reversal) is the input; this module states and proves its TWO-EDGE form:

* `fullMate_varTgtLast_varTgtFirst`: for adjoint-equivalence data on `e₁ : X₁ → X₂`, `e₂ : Y₁ → Y₂`, `F : X₂ → Y₁`, `G : X₁ → Y₂` and an
  invertible `Γ : G ≅ e₁ ⊙ F ⊙ e₂`, the full reversal of the (V2)(V4)-variant `Θ := varTgtLast η₂ (varTgtFirst ε₁ Γ) : e₁^• ⊙ G ⊙ e₂^• ≅ F`
  equals the (V2)(V4)-variant, along the INVERSE edges with the roles of units and counits exchanged, of the full reversal of `Γ`.
* `pentVar₄_eq_var_pentRev_inv`: the instance for Stay's `π₄`: `pentVar₄ X Y Z W` (Weak/Basic.lean l. 261-270, the full reversal of the
  (V2)(V4)-variant of `π⁻¹`) is the (V2)(V4)-variant along the inverse edges of `pentRev⁻¹` (`pentRev` = the full reversal of `π`, l. 215-221).
  Region B3b (`lem_braiding_unit_agree_weak_shuffle22_at_unit`) uses it to read face R15 of Stay's axiom (5) at `I⁴` as a `pentRev`-face, to
  which the full reversal of the unit equation (U2) at `(I,I,I)` applies (PLAN.md §10.9 of `lean/.sandbox/G3/braiding_unit_plan_BU/`).

STATUS (2026-11-17 22:0xZ, the Step-5 item `lem_braiding_unit_agree_weak_fullmate_rotation_loop` claimed and PROVED): every declaration of this
module is proved, nothing is postponed. The generic kit (any bicategory): the triangle helpers `right_triangle_of_left`, `left_triangle_inv_of_left`; the
inverse laws of Stay's reversals `varTgtLast_symm`, `varSrcLast_symm`, `varSrcFirst_symm`; the un-reverse laws `varTgtLast_varTgtLast_symm`,
`varTgtLast_varSrcLast`; reversal along a composite edge = iterated reversal `varTgtLast_compUnit₂`, `varTgtFirst_compCounit₂`,
`varSrcFirst_compCounit₂`; the commutations `varSrcFirst_varTgtLast`, `varTgtFirst_varSrcLast`; `demate_symm`, the inverse law of full mates
`fullMate_symm`, the re-nesting `fullMate_compUnit₂_assoc`; and **the rotation identity `fullMate_rotation_loop`** (Step 5: with
`P := varSrcLast η₂ (α ≪≫ Δ)` both sides are the full mate `fullMate (compCounit₂ ε₁ εF) (compUnit₂ ηG ε₂.symm) P`, resp. its inverse, each
peeled by the landed one-edge lemma). The two heads `fullMate_varTgtLast_varTgtFirst` and `pentVar₄_eq_var_pentRev_inv` are proved from them.
Region B3b of `lem_braiding_unit_agree_weak_shuffle22_at_unit` applies `fullMate` to both sides of (U2) at `I³` in the Θ-form of `pentVar₄`
(landed `fullMate_compCounit₂_eq_varTgtLast`, `fullMate_whiskerLeft_demate'` of `TriangleKitLean`, the demate context lemmas, and this kit).
Re-land of 2026-11-18 (PLAN.md §13.2): the two imports `SlotUnitForms.Syllepsis` and `FullMateDemate`, whose cones reach the parent through
`SlotUnitForms`, are replaced by the parent-clean `TriangleKitLean` (`adjOfLeftTriangle`, `compUnit₂_leftZigzag` + `leftZigzag_eq_explicit`,
`whiskerLeft/RightEquiv_assoc_left_triangle`, `fullMate_whiskerLeft_demate'`); every statement of this module is unchanged.
Conventions as in `Cattrace.Bicategory.VerticalMate`; `⊗≫` glue for the associators of the
bicategory. Imports: the defining modules only, never the parent statement module `BraidingUnitAgreeWeak`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

section Generic

open MonoidalBicategory

variable {C : Type u} [CategoryTheory.Bicategory.{w, v} C]

/-! ### Triangles: the right triangle of an adjoint equivalence from its left one, and the inverse equivalence's left triangle -/

/-- The right triangle of `(e, e', η, ε)` from its left triangle (`adjOfLeftTriangle`: for an adjoint equivalence the right triangle
follows from the left one). -/
theorem right_triangle_of_left {X Y : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hT : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    e' ◁ η.hom ≫ (α_ e' e e').inv ≫ ε.hom ▷ e' = (ρ_ e').hom ≫ (λ_ e').inv :=
  (adjOfLeftTriangle η ε hT).right_triangle_explicit

/-- The left triangle of the INVERSE equivalence `(e', e)` with unit `ε⁻¹` and counit `η⁻¹`, from the left triangle of `(e, e')`. -/
theorem left_triangle_inv_of_left {X Y : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hT : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    ε.inv ▷ e' ≫ (α_ e' e e').hom ≫ e' ◁ η.inv = (λ_ e').hom ≫ (ρ_ e').inv := by
  have h := right_triangle_of_left η ε hT
  rw [← cancel_epi (e' ◁ η.hom ≫ (α_ e' e e').inv ≫ ε.hom ▷ e')]
  conv_rhs => rw [h]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-! ### Small kit lemmas on the edge reversals (V3), (V4) -/

/-- The inverse of (V4) is (V3) of the inverse. -/
theorem varTgtLast_symm {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F : W ⟶ Y} {G' : W ⟶ X}
    (θ : F ≅ G' ≫ e) : (varTgtLast η θ).symm = varSrcLast η θ.symm := by
  ext
  simp [varTgtLast, varSrcLast]

/-- The inverse of (V3) is (V4) of the inverse. -/
theorem varSrcLast_symm {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F' : W ⟶ X} {G : W ⟶ Y}
    (θ : F' ≫ e ≅ G) : (varSrcLast η θ).symm = varTgtLast η θ.symm := by
  ext
  simp [varTgtLast, varSrcLast]

/-- Reversing the last edge `e` of the target by (V4) and then reversing it back along `e'` (whose unit is `ε⁻¹`) returns the
cell, up to the associator: the left triangle of `e`. -/
theorem varTgtLast_varTgtLast_symm {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hT : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {F : W ⟶ Y} {G' : W ⟶ X} (θ : F ≅ G' ≫ e) :
    varTgtLast ε.symm ((varTgtLast η θ).symm) = θ.symm := by
  ext
  simp only [varTgtLast, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight]
  -- move `θ⁻¹` past the zigzag of `e` (naturality of the structural cells and one `whisker_exchange`)
  have h1 : (θ.inv ▷ e') ▷ e ≫ (α_ F e' e).hom ≫ F ◁ ε.hom ≫ (ρ_ F).hom =
      (α_ (G' ≫ e) e' e).hom ≫ (G' ≫ e) ◁ ε.hom ≫ (ρ_ (G' ≫ e)).hom ≫ θ.inv := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  rw [h1]
  -- the left triangle of `e`, whiskered by `G'`
  have h2 : (ρ_ G').inv ▷ e ≫ (G' ◁ η.hom) ▷ e ≫ (α_ G' e e').inv ▷ e ≫ (α_ (G' ≫ e) e' e).hom ≫
      (G' ≫ e) ◁ ε.hom ≫ (ρ_ (G' ≫ e)).hom = 𝟙 _ := by
    have h3 : (G' ◁ η.hom) ▷ e ≫ (α_ G' e e').inv ▷ e ≫ (α_ (G' ≫ e) e' e).hom ≫ (G' ≫ e) ◁ ε.hom =
        (α_ G' (𝟙 X) e).hom ≫ G' ◁ (η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom) ≫ (α_ G' e (𝟙 Y)).inv := by
      bicategory
    rw [reassoc_of% h3, hT]
    bicategory
  rw [reassoc_of% h2]


/-- (V4) along a composite edge `a ≫ b` (unit `compUnit₂ ηa ηb`) is (V4) along `b` then (V4) along `a`, up to the associators. -/
theorem varTgtLast_compUnit₂ {X Y Z W : C} {a : X ⟶ Y} {a' : Y ⟶ X} (ηa : 𝟙 X ≅ a ≫ a') {b : Y ⟶ Z} {b' : Z ⟶ Y}
    (ηb : 𝟙 Y ≅ b ≫ b') {F : W ⟶ Z} {G' : W ⟶ X} (θ : F ≅ G' ≫ (a ≫ b)) :
    varTgtLast (compUnit₂ ηa ηb) θ =
      (α_ F b' a').symm ≪≫ varTgtLast ηa (varTgtLast ηb (θ ≪≫ (α_ G' a b).symm)) := by
  ext
  simp only [varTgtLast, compUnit₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  bicategory


/-- (V2) along a composite edge `a ≫ b` (counit `compCounit₂ εa εb`, inverse `b' ≫ a'`) is (V2) along `a` then (V2) along `b`, up to
the associators. -/
theorem varTgtFirst_compCounit₂ {X Y Z W : C} {a : X ⟶ Y} {a' : Y ⟶ X} (εa : a' ≫ a ≅ 𝟙 Y) {b : Y ⟶ Z} {b' : Z ⟶ Y}
    (εb : b' ≫ b ≅ 𝟙 Z) {F : X ⟶ W} {G' : Z ⟶ W} (θ : F ≅ (a ≫ b) ≫ G') :
    varTgtFirst (compCounit₂ εa εb) θ =
      α_ b' a' F ≪≫ varTgtFirst εb (varTgtFirst εa (θ ≪≫ α_ a b G')) := by
  ext
  simp only [varTgtFirst, compCounit₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  bicategory

/-- Reversals along distinct edges commute: (V1) on the first source edge and (V4) on the last target edge. -/
theorem varSrcFirst_varTgtLast {X Y W V : C} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y)
    {d : V ⟶ W} {d' : W ⟶ V} (η : 𝟙 V ≅ d ≫ d') {F' : Y ⟶ W} {G : X ⟶ V} (θ : e ≫ F' ≅ G ≫ d) :
    varSrcFirst ε ((α_ e F' d').symm ≪≫ varTgtLast η θ) =
      varTgtLast η (varSrcFirst ε θ ≪≫ (α_ e' G d).symm) := by
  ext
  simp only [varSrcFirst, varTgtLast, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  bicategory


/-- The inverse of (V1) is (V2) of the inverse (the converse reading of the landed `varTgtFirst_symm`). -/
theorem varSrcFirst_symm {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F' : Y ⟶ W} {G : X ⟶ W}
    (θ : e ≫ F' ≅ G) : (varSrcFirst ε θ).symm = varTgtFirst ε θ.symm := by
  have h := varTgtFirst_symm ε θ.symm
  rw [Iso.symm_symm_eq] at h
  rw [← h, Iso.symm_symm_eq]

/-! ### Step-5 kit: (V1) along a composite counit, the (V3)/(V4) un-reverse, one commutation -/

/-- (V1) along a composite edge `a ≫ b` (counit `compCounit₂ εa εb`, inverse `b' ≫ a'`) is (V1) along `a` then (V1) along `b`, up to
the associators. -/
theorem varSrcFirst_compCounit₂ {X Y Z W : C} {a : X ⟶ Y} {a' : Y ⟶ X} (εa : a' ≫ a ≅ 𝟙 Y) {b : Y ⟶ Z} {b' : Z ⟶ Y}
    (εb : b' ≫ b ≅ 𝟙 Z) {F' : Z ⟶ W} {G : X ⟶ W} (θ : a ≫ b ≫ F' ≅ G) :
    varSrcFirst (compCounit₂ εa εb) (α_ a b F' ≪≫ θ) =
      varSrcFirst εb (varSrcFirst εa θ) ≪≫ (α_ b' a' G).symm := by
  ext
  simp only [varSrcFirst, compCounit₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  bicategory

/-- Reversing the last source edge `e` by (V3) (unit `η`) and then the last target edge `e'` back by (V4) along the inverse
equivalence (unit `ε⁻¹`) returns the cell: the left triangle of `e` (`varTgtLast_varTgtLast_symm` read through `varTgtLast_symm`). -/
theorem varTgtLast_varSrcLast {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hT : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {F' : W ⟶ X} {G : W ⟶ Y} (ψ : F' ≫ e ≅ G) :
    varTgtLast ε.symm (varSrcLast η ψ) = ψ := by
  have h := varTgtLast_varTgtLast_symm η ε hT ψ.symm
  rw [varTgtLast_symm, Iso.symm_symm_eq] at h
  exact h

/-- Reversals along distinct edges commute: (V2) on the first target edge `e` and (V3) on the last source edge `d`. -/
theorem varTgtFirst_varSrcLast {X Y W V : C} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y)
    {d : V ⟶ W} {d' : W ⟶ V} (η : 𝟙 V ≅ d ≫ d') {F : X ⟶ V} {G' : Y ⟶ W} (θ : F ≫ d ≅ e ≫ G') :
    varTgtFirst ε (varSrcLast η θ ≪≫ α_ e G' d') =
      varSrcLast η (α_ e' F d ≪≫ varTgtFirst ε θ) := by
  ext
  simp only [varTgtFirst, varSrcLast, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  bicategory


/-! ### The inverse law of full mates, through the demate relation -/

/-- The demate relation is symmetric under inversion: from `Dm(θ, θ')` (`Y ◁ θ ≫ ηY⁻¹ = θ' ▷ X' ≫ ηX⁻¹`) follows
`Dm(θ⁻¹, θ'⁻¹)`. One `whisker_exchange`; no triangle. -/
theorem demate_symm {P Q : C} {X Y : P ⟶ Q} {X' Y' : Q ⟶ P} (ηX : 𝟙 P ≅ X ≫ X') (ηY : 𝟙 P ≅ Y ≫ Y')
    (θ : X' ≅ Y') (θ' : Y ≅ X) (h : Y ◁ θ.hom ≫ ηY.inv = θ'.hom ▷ X' ≫ ηX.inv) :
    X ◁ θ.inv ≫ ηX.inv = θ'.inv ▷ Y' ≫ ηY.inv := by
  have key : θ'.hom ▷ Y' ≫ X ◁ θ.inv ≫ ηX.inv = θ'.hom ▷ Y' ≫ θ'.inv ▷ Y' ≫ ηY.inv := by
    calc θ'.hom ▷ Y' ≫ X ◁ θ.inv ≫ ηX.inv = Y ◁ θ.inv ≫ θ'.hom ▷ X' ≫ ηX.inv := by
          rw [← whisker_exchange_assoc]
      _ = Y ◁ θ.inv ≫ Y ◁ θ.hom ≫ ηY.inv := by rw [← h]
      _ = ηY.inv := by rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
      _ = θ'.hom ▷ Y' ≫ θ'.inv ▷ Y' ≫ ηY.inv := by
          rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  exact (cancel_epi (θ'.hom ▷ Y')).mp key

/-- **The inverse law**: the inverse of the full reversal of `Γ : X ≅ Y` (counit of `X`, unit of `Y`) is the full reversal of
`Γ⁻¹` (counit of `Y`, unit of `X`), given the left triangles of `X` and `Y`. By `demate_injective`: both demate against `Γ ▷ Y'`. -/
theorem fullMate_symm {P Q : C} {X Y : P ⟶ Q} {X' Y' : Q ⟶ P} (ηX : 𝟙 P ≅ X ≫ X') (εX : X' ≫ X ≅ 𝟙 Q)
    (hX : ηX.hom ▷ X ≫ (α_ X X' X).hom ≫ X ◁ εX.hom = (λ_ X).hom ≫ (ρ_ X).inv)
    (ηY : 𝟙 P ≅ Y ≫ Y') (εY : Y' ≫ Y ≅ 𝟙 Q)
    (hY : ηY.hom ▷ Y ≫ (α_ Y Y' Y).hom ≫ Y ◁ εY.hom = (λ_ Y).hom ≫ (ρ_ Y).inv) (Γ : X ≅ Y) :
    (fullMate εX ηY Γ).symm = fullMate εY ηX Γ.symm := by
  ext
  apply demate_injective ηX εX
  have h₁ := (fullMate_whiskerLeft_demate' εX ηX ηY hX Γ).symm
  have h₂ := (fullMate_whiskerLeft_demate' εY ηY ηX hY Γ.symm).symm
  have h₃ := demate_symm ηX ηY (fullMate εX ηY Γ) Γ.symm (by simpa using h₁)
  simpa using h₃.trans h₂.symm


/-- The full reversal along a left-nested unit `compUnit₂ (compUnit₂ η₁ η₂) η₃` of `Γ ≪≫ α⁻¹` is the full reversal along the
right-nested unit `compUnit₂ η₁ (compUnit₂ η₂ η₃)` of `Γ`, up to the associator of the inverse word (same cells, coherence). -/
theorem fullMate_compUnit₂_assoc {X Y a b : C} {F : X ⟶ Y} {F' : Y ⟶ X} (εF : F' ≫ F ≅ 𝟙 Y)
    {s₁ : X ⟶ a} {t₁ : a ⟶ X} (η₁ : 𝟙 X ≅ s₁ ≫ t₁) {s₂ : a ⟶ b} {t₂ : b ⟶ a} (η₂ : 𝟙 a ≅ s₂ ≫ t₂)
    {s₃ : b ⟶ Y} {t₃ : Y ⟶ b} (η₃ : 𝟙 b ≅ s₃ ≫ t₃) (Γ : F ≅ s₁ ≫ s₂ ≫ s₃) :
    fullMate εF (compUnit₂ (compUnit₂ η₁ η₂) η₃) (Γ ≪≫ (α_ s₁ s₂ s₃).symm) =
      fullMate εF (compUnit₂ η₁ (compUnit₂ η₂ η₃)) Γ ≪≫ α_ t₃ t₂ t₁ := by
  ext
  simp only [fullMate, compUnit₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  bicategory


/-! ### Step 5: the rotation identity (DAG node `lem_braiding_unit_agree_weak_fullmate_rotation_loop`) -/

/-- **The rotation identity.** With `P := varSrcLast η₂ (α ≪≫ Δ) : e₁ ≫ F ≅ G ≫ e₂'`, both sides are the full mate
`fullMate (compCounit₂ ε₁ εF) (compUnit₂ ηG ε₂.symm) P` (the right side), resp. its inverse `fullMate (compCounit₂ εG η₂.symm)
(compUnit₂ η₁ ηF) P.symm` (the left side, by `fullMate_symm`): each full mate is peeled by the landed one-edge lemma
`fullMate_compCounit₂_eq_varTgtLast`, the (V1) along the composite counit is iterated (`varSrcFirst_compCounit₂`), the `e₂`
zigzag is cancelled (`varTgtLast_varSrcLast`), and the two reversals of the right side are reordered by the commutation
`varTgtFirst_varSrcLast` (twice). The left triangles of the composites come from `compUnit₂_leftZigzag`, the right triangles from
`right_triangle_of_left`. -/
theorem fullMate_rotation_loop {X₁ X₂ Y₁ Y₂ : C}
    {e₁ : X₁ ⟶ X₂} {e₁' : X₂ ⟶ X₁} (η₁ : 𝟙 X₁ ≅ e₁ ≫ e₁') (ε₁ : e₁' ≫ e₁ ≅ 𝟙 X₂)
    (hT₁ : η₁.hom ▷ e₁ ≫ (α_ e₁ e₁' e₁).hom ≫ e₁ ◁ ε₁.hom = (λ_ e₁).hom ≫ (ρ_ e₁).inv)
    {e₂ : Y₁ ⟶ Y₂} {e₂' : Y₂ ⟶ Y₁} (η₂ : 𝟙 Y₁ ≅ e₂ ≫ e₂') (ε₂ : e₂' ≫ e₂ ≅ 𝟙 Y₂)
    (hT₂ : η₂.hom ▷ e₂ ≫ (α_ e₂ e₂' e₂).hom ≫ e₂ ◁ ε₂.hom = (λ_ e₂).hom ≫ (ρ_ e₂).inv)
    {F : X₂ ⟶ Y₁} {F' : Y₁ ⟶ X₂} (ηF : 𝟙 X₂ ≅ F ≫ F') (εF : F' ≫ F ≅ 𝟙 Y₁)
    (hTF : ηF.hom ▷ F ≫ (α_ F F' F).hom ≫ F ◁ εF.hom = (λ_ F).hom ≫ (ρ_ F).inv)
    {G : X₁ ⟶ Y₂} {G' : Y₂ ⟶ X₁} (ηG : 𝟙 X₁ ≅ G ≫ G') (εG : G' ≫ G ≅ 𝟙 Y₂)
    (hTG : ηG.hom ▷ G ≫ (α_ G G' G).hom ≫ G ◁ εG.hom = (λ_ G).hom ≫ (ρ_ G).inv)
    (Δ : e₁ ≫ F ≫ e₂ ≅ G) :
    varTgtLast ηG (varSrcFirst εF (varSrcFirst ε₁ Δ) ≪≫ (α_ F' e₁' G).symm) =
      varTgtFirst η₂.symm (varSrcLast η₁ (varSrcLast ηF (α_ G' e₁ F ≪≫ varTgtFirst εG (varSrcLast η₂ (α_ e₁ F e₂ ≪≫ Δ)))) ≪≫
        α_ e₂' F' e₁') := by
  set P : e₁ ≫ F ≅ G ≫ e₂' := varSrcLast η₂ (α_ e₁ F e₂ ≪≫ Δ) with hP
  have hT₂' := left_triangle_inv_of_left η₂ ε₂ hT₂
  have hX : (compUnit₂ η₁ ηF).hom ▷ (e₁ ≫ F) ≫ (α_ _ _ _).hom ≫ (e₁ ≫ F) ◁ (compCounit₂ ε₁ εF).hom =
      (λ_ (e₁ ≫ F)).hom ≫ (ρ_ (e₁ ≫ F)).inv := (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag η₁ ε₁ ηF εF hT₁ hTF)
  have hY : (compUnit₂ ηG ε₂.symm).hom ▷ (G ≫ e₂') ≫ (α_ _ _ _).hom ≫ (G ≫ e₂') ◁ (compCounit₂ εG η₂.symm).hom =
      (λ_ (G ≫ e₂')).hom ≫ (ρ_ (G ≫ e₂')).inv := (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag ηG εG ε₂.symm η₂.symm hTG hT₂')
  have hΔ : α_ e₁ F e₂ ≪≫ Δ = varTgtLast ε₂.symm P := (varTgtLast_varSrcLast η₂ ε₂ hT₂ _).symm
  -- the left side is the full mate along `G ≫ e₂'` of `P⁻¹`
  have hL : fullMate (compCounit₂ εG η₂.symm) (compUnit₂ η₁ ηF) P.symm =
      varTgtLast ηG (varSrcFirst εF (varSrcFirst ε₁ Δ) ≪≫ (α_ F' e₁' G).symm) := by
    rw [fullMate_compCounit₂_eq_varTgtLast ηG εG ε₂.symm η₂.symm hY (compUnit₂ η₁ ηF) (compCounit₂ ε₁ εF)
      (right_triangle_comp_of_explicit _ _ (right_triangle_of_left _ _ hX)) P.symm]
    rw [Iso.symm_symm_eq, ← hΔ, varSrcFirst_compCounit₂]
  -- the right side is the inverse of the full mate along `e₁ ≫ F` of `P`
  have hR : (fullMate (compCounit₂ ε₁ εF) (compUnit₂ ηG ε₂.symm) P).symm =
      varTgtFirst η₂.symm (varSrcLast η₁ (varSrcLast ηF (α_ G' e₁ F ≪≫ varTgtFirst εG P)) ≪≫ α_ e₂' F' e₁') := by
    rw [fullMate_compCounit₂_eq_varTgtLast η₁ ε₁ ηF εF hX (compUnit₂ ηG ε₂.symm) (compCounit₂ εG η₂.symm)
      (right_triangle_comp_of_explicit _ _ (right_triangle_of_left _ _ hY)) P]
    have h3 : varTgtLast ηF P.symm = α_ G e₂' F' ≪≫ ((α_ G e₂' F').symm ≪≫ varTgtLast ηF P.symm) := by
      ext; simp
    rw [h3, varSrcFirst_compCounit₂, varTgtLast_symm, Iso.trans_symm, Iso.symm_symm_eq, varSrcFirst_symm,
      varSrcFirst_symm, Iso.trans_symm, varTgtLast_symm, Iso.symm_symm_eq, Iso.symm_symm_eq,
      varTgtFirst_varSrcLast εG ηF P, varTgtFirst_varSrcLast η₂.symm η₁]
  rw [← hL, ← hR,
    fullMate_symm (compUnit₂ η₁ ηF) (compCounit₂ ε₁ εF) hX (compUnit₂ ηG ε₂.symm) (compCounit₂ εG η₂.symm) hY P]


/-- **(FMV)** The full reversal of the (V2)(V4)-variant is the (V2)(V4)-variant, along the inverse edges, of the full reversal.
Data: `e₁ : X₁ ⟶ X₂` with inverse `e₁'`, unit `η₁`, counit `ε₁`; `e₂ : Y₁ ⟶ Y₂` with `e₂'`, `η₂`, `ε₂`; `F : X₂ ⟶ Y₁` with `F'`, `ηF`, `εF`;
`G : X₁ ⟶ Y₂` with `G'`, `ηG`, `εG`; the left-triangle identities `hT₁ hT₂ hTF hTG` of the four adjoint equivalences (explicit form);
`Γ : G ≅ e₁ ≫ F ≫ e₂`. Left: `Θ = varTgtLast η₂ (varTgtFirst ε₁ Γ) : (e₁' ≫ G) ≫ e₂' ≅ F`, fully reversed along the counit
`compCounit₂ (compCounit₂ η₁.symm εG) η₂.symm` of `(e₁' ≫ G) ≫ e₂'` and the unit `ηF` of `F`: a 2-cell `e₂ ≫ (G' ≫ e₁) ≅ F'`.
Right: `fullMate εG (compUnit₂ (compUnit₂ η₁ ηF) η₂) (Γ ≪≫ α⁻¹) : G' ≅ e₂' ≫ (F' ≫ e₁')`, then (V2) along `e₂'` (counit `η₂.symm`) and
(V4) along `e₁'` (unit `ε₁.symm`): `(e₂ ≫ G') ≫ e₁ ≅ F'`; the two sides agree up to the associator of `e₂ ≫ G' ≫ e₁`.

**Proof** (DAG node `lem_braiding_unit_agree_weak_fullmate_var_commute`; PROVED 2026-11-17 22:0xZ). Steps 1–5 are carried out below in Lean. (1) The one-edge peel `fullMate_compCounit₂_eq_varTgtLast` applied to the left
side with `s₁ := e₁' ≫ G` (unit `compUnit₂ ε₁.symm ηG`, counit `compCounit₂ η₁.symm εG`), `s₂ := e₂'` (unit `ε₂.symm`, counit `η₂.symm`), `g := F`:
its hypotheses are the left triangle of the composite (`compUnit₂_leftZigzag` twice, from `hTG` and the inverse equivalences' left
triangles `left_triangle_inv_of_left hT₁`, `left_triangle_inv_of_left hT₂`) and the right triangle of `F` (`right_triangle_of_left hTF`,
in the `⊗≫` form by `right_triangle_comp_of_explicit`); the result is `varTgtLast (compUnit₂ ε₁.symm ηG) (varSrcFirst εF (varTgtLast ε₂.symm Θ.symm))`.
(2) `varTgtLast ε₂.symm (varTgtLast η₂ θ₀).symm = θ₀.symm` (`varTgtLast_varTgtLast_symm`, the left triangle of `e₂`) and
`(varTgtFirst ε₁ Γ).symm = varSrcFirst ε₁ Γ.symm` (`varTgtFirst_symm`). (3) `varTgtLast` along the composite `e₁' ≫ G` is the iterated reversal
(`varTgtLast_compUnit₂`). So the left side is `α⁻¹ ≪≫ varTgtLast ε₁.symm (varTgtLast ηG (varSrcFirst εF (varSrcFirst ε₁ Γ.symm) ≪≫ α⁻¹))`.
(4) The right side's full mate is along the composite UNIT; by the inverse law `fullMate_symm` it is the inverse of the full mate of
`(Γ ≪≫ α⁻¹).symm` along the composite COUNIT `compCounit₂ (compCounit₂ ε₁ εF) ε₂` and the unit `ηG`, which the one-edge peel (with the
composite left triangle from `hT₁, hTF, hT₂` and the right triangle of `G`) and `varTgtLast_compUnit₂` turn into
`α⁻¹ ≪≫ varTgtLast η₁ (varTgtLast ηF (varSrcFirst εG (varTgtLast η₂ (Γ ≪≫ α⁻¹)) ≪≫ α⁻¹))`; its inverse is read by `varTgtLast_symm`,
`varSrcFirst_symm` (with `(varTgtLast η θ).symm = varSrcLast η θ.symm`, `(varSrcFirst ε θ).symm = varTgtFirst ε θ.symm`).
(5) The ROTATION IDENTITY `fullMate_rotation_loop` (the sub-node `lem_braiding_unit_agree_weak_fullmate_rotation_loop`): `Γ.symm` rotated by
`varSrcFirst ε₁`, `varSrcFirst εF`, `varTgtLast ηG` equals `Γ.symm` rotated by `varSrcLast η₂`, `varSrcLast ηF`, `varTgtFirst εG`, `varSrcLast η₁`,
`varTgtFirst η₂.symm` (both `e₂ ≫ G' ≅ F' ≫ e₁'`), proved as follows: with `P := varSrcLast η₂ (α ≪≫ Δ)`, the left side is the full mate
`fullMate (compCounit₂ εG η₂.symm) (compUnit₂ η₁ ηF) P.symm` (one-edge peel, `varTgtLast_varSrcLast` for the `e₂` zigzag — the left triangle of
`e₂` — and `varSrcFirst_compCounit₂`), the right side is the inverse of `fullMate (compCounit₂ ε₁ εF) (compUnit₂ ηG ε₂.symm) P` (one-edge peel,
`varSrcFirst_compCounit₂`, the symm-laws and the commutation `varTgtFirst_varSrcLast` twice), and `fullMate_symm` identifies the two. The four
left triangles enter through the composite triangles of the peels. The common prefix `α⁻¹ ≪≫ varTgtLast ε₁.symm (·)` is cancelled by `rw`. ∎ -/
theorem fullMate_varTgtLast_varTgtFirst {X₁ X₂ Y₁ Y₂ : C}
    {e₁ : X₁ ⟶ X₂} {e₁' : X₂ ⟶ X₁} (η₁ : 𝟙 X₁ ≅ e₁ ≫ e₁') (ε₁ : e₁' ≫ e₁ ≅ 𝟙 X₂)
    (hT₁ : η₁.hom ▷ e₁ ≫ (α_ e₁ e₁' e₁).hom ≫ e₁ ◁ ε₁.hom = (λ_ e₁).hom ≫ (ρ_ e₁).inv)
    {e₂ : Y₁ ⟶ Y₂} {e₂' : Y₂ ⟶ Y₁} (η₂ : 𝟙 Y₁ ≅ e₂ ≫ e₂') (ε₂ : e₂' ≫ e₂ ≅ 𝟙 Y₂)
    (hT₂ : η₂.hom ▷ e₂ ≫ (α_ e₂ e₂' e₂).hom ≫ e₂ ◁ ε₂.hom = (λ_ e₂).hom ≫ (ρ_ e₂).inv)
    {F : X₂ ⟶ Y₁} {F' : Y₁ ⟶ X₂} (ηF : 𝟙 X₂ ≅ F ≫ F') (εF : F' ≫ F ≅ 𝟙 Y₁)
    (hTF : ηF.hom ▷ F ≫ (α_ F F' F).hom ≫ F ◁ εF.hom = (λ_ F).hom ≫ (ρ_ F).inv)
    {G : X₁ ⟶ Y₂} {G' : Y₂ ⟶ X₁} (ηG : 𝟙 X₁ ≅ G ≫ G') (εG : G' ≫ G ≅ 𝟙 Y₂)
    (hTG : ηG.hom ▷ G ≫ (α_ G G' G).hom ≫ G ◁ εG.hom = (λ_ G).hom ≫ (ρ_ G).inv)
    (Γ : G ≅ e₁ ≫ F ≫ e₂) :
    fullMate (compCounit₂ (compCounit₂ η₁.symm εG) η₂.symm) ηF (varTgtLast η₂ (varTgtFirst ε₁ Γ)) =
      (α_ e₂ G' e₁).symm ≪≫
        varTgtLast ε₁.symm (varTgtFirst η₂.symm
          (fullMate εG (compUnit₂ (compUnit₂ η₁ ηF) η₂) (Γ ≪≫ (α_ e₁ F e₂).symm))) := by
  -- the inverse equivalences' left triangles
  have hT₁' := left_triangle_inv_of_left η₁ ε₁ hT₁
  have hT₂' := left_triangle_inv_of_left η₂ ε₂ hT₂
  -- Step 1: peel the outer composite `(e₁' ≫ G) ≫ e₂'` of the full mate (the landed one-edge lemma)
  have hS₁ : (compUnit₂ ε₁.symm ηG).hom ▷ (e₁' ≫ G) ≫ (α_ _ _ _).hom ≫ (e₁' ≫ G) ◁ (compCounit₂ η₁.symm εG).hom =
      (λ_ (e₁' ≫ G)).hom ≫ (ρ_ (e₁' ≫ G)).inv :=
    (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag ε₁.symm η₁.symm ηG εG hT₁' hTG)
  have hT₁₂ : (compUnit₂ (compUnit₂ ε₁.symm ηG) ε₂.symm).hom ▷ ((e₁' ≫ G) ≫ e₂') ≫ (α_ _ _ _).hom ≫
      ((e₁' ≫ G) ≫ e₂') ◁ (compCounit₂ (compCounit₂ η₁.symm εG) η₂.symm).hom =
      (λ_ ((e₁' ≫ G) ≫ e₂')).hom ≫ (ρ_ ((e₁' ≫ G) ≫ e₂')).inv :=
    (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag (compUnit₂ ε₁.symm ηG) (compCounit₂ η₁.symm εG) ε₂.symm η₂.symm hS₁ hT₂')
  have hTg : F' ◁ ηF.hom ⊗≫ εF.hom ▷ F' = (ρ_ F').hom ≫ (λ_ F').inv :=
    right_triangle_comp_of_explicit ηF εF (right_triangle_of_left ηF εF hTF)
  have step1 := fullMate_compCounit₂_eq_varTgtLast (compUnit₂ ε₁.symm ηG) (compCounit₂ η₁.symm εG) ε₂.symm η₂.symm
    hT₁₂ ηF εF hTg (varTgtLast η₂ (varTgtFirst ε₁ Γ))
  -- Steps 2-3: un-reverse `e₂`, (V2)⁻¹ = (V1) of the inverse, and (V4) along the composite `e₁' ≫ G`
  rw [varTgtLast_varTgtLast_symm η₂ ε₂ hT₂, varTgtFirst_symm, varTgtLast_compUnit₂] at step1
  -- Step 4: the right side's full mate along the composite UNIT, by the inverse law and the one-edge peel on the counit side
  have hY : (compUnit₂ (compUnit₂ η₁ ηF) η₂).hom ▷ ((e₁ ≫ F) ≫ e₂) ≫ (α_ _ _ _).hom ≫
      ((e₁ ≫ F) ≫ e₂) ◁ (compCounit₂ (compCounit₂ ε₁ εF) ε₂).hom =
      (λ_ ((e₁ ≫ F) ≫ e₂)).hom ≫ (ρ_ ((e₁ ≫ F) ≫ e₂)).inv :=
    (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag (compUnit₂ η₁ ηF) (compCounit₂ ε₁ εF) η₂ ε₂
      ((leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag η₁ ε₁ ηF εF hT₁ hTF)) hT₂)
  have hTgG : G' ◁ ηG.hom ⊗≫ εG.hom ▷ G' = (ρ_ G').hom ≫ (λ_ G').inv :=
    right_triangle_comp_of_explicit ηG εG (right_triangle_of_left ηG εG hTG)
  have step4 : fullMate εG (compUnit₂ (compUnit₂ η₁ ηF) η₂) (Γ ≪≫ (α_ e₁ F e₂).symm) =
      (fullMate (compCounit₂ (compCounit₂ ε₁ εF) ε₂) ηG (Γ ≪≫ (α_ e₁ F e₂).symm).symm).symm := by
    rw [fullMate_symm (compUnit₂ (compUnit₂ η₁ ηF) η₂) (compCounit₂ (compCounit₂ ε₁ εF) ε₂) hY ηG εG hTG,
      Iso.symm_symm_eq]
  have step4' := fullMate_compCounit₂_eq_varTgtLast (compUnit₂ η₁ ηF) (compCounit₂ ε₁ εF) η₂ ε₂ hY ηG εG hTgG
    (Γ ≪≫ (α_ e₁ F e₂).symm).symm
  rw [Iso.symm_symm_eq, varTgtLast_compUnit₂] at step4'
  rw [step1, step4, step4']
  -- Step 5: the two ways around the loop (`fullMate_rotation_loop` with `Δ := Γ.symm`), after reading the right side's inverses
  rw [Iso.trans_symm, Iso.symm_symm_eq, varTgtLast_symm, varTgtLast_symm, Iso.trans_symm, Iso.symm_symm_eq,
    varSrcFirst_symm, varTgtLast_symm, Iso.trans_symm, Iso.symm_symm_eq,
    fullMate_rotation_loop η₁ ε₁ hT₁ η₂ ε₂ hT₂ ηF εF hTF ηG εG hTG Γ.symm]



end Generic

section Pentagon

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **(FMV) for `π₄`**: `pentVar₄` is the (V2)(V4)-variant, along the inverse edges, of `pentRev⁻¹` (statement fixed by the probe
compile of 2026-11-17, `probes/BraidUnitProbe1.lean`; the counit for the edge `X ⊗ a^•` is `(whiskerLeftEquivUnit X (assocUnit Y Z W)).symm`,
the unit for `a^• ⊗ W` is `(whiskerRightEquivCounit (assocCounit X Y Z) W).symm`).

**Proof** (PROVED 2026-11-17 22:0xZ). Instance of `fullMate_varTgtLast_varTgtFirst` with `e₁ := a_{X,Y,Z} ⊗ W` (unit `whiskerRightEquivUnit (assocUnit X Y Z) W`,
counit `whiskerRightEquivCounit (assocCounit X Y Z) W`, left triangle `whiskerRightEquiv_assoc_left_triangle X Y Z W`),
`e₂ := X ⊗ a_{Y,Z,W}` (`whiskerLeftEquivUnit/Counit X …`, `whiskerLeftEquiv_assoc_left_triangle X Y Z W`),
`F := a_{X,Y⊗Z,W}` (`assocUnit/assocCounit X (Y ⊗ Z) W`, `assocUnit_assocCounit_left X (Y ⊗ Z) W`), `G := a_{X⊗Y,Z,W} ≫ a_{X,Y,Z⊗W}`
(`compUnit₂/compCounit₂` of the two components, `compUnit₂_leftZigzag` of their `assocUnit_assocCounit_left`), `Γ := (pentagonator X Y Z W).symm`:
the left side is `pentVar₄ X Y Z W` by definition (Weak/Basic.lean l. 261–270; `Iso.refl _ ≪⊗≫` supplies the bracketing), and the right side's
inner `fullMate εG (compUnit₂ (compUnit₂ η₁ ηF) η₂) (Γ ≪≫ α⁻¹)` is re-nested by `fullMate_compUnit₂_assoc` and is `(pentRev X Y Z W).symm` up
to the associator by `fullMate_symm`, since `pentRev` is `α⁻¹ ≪≫ fullMate (compCounit₂ ε₁ (compCounit₂ εF ε₂)) ηG π` (l. 215–221); the
remaining bracketing is the explicit `whiskerLeftIso … (α_ …).symm ≪≫ (α_ …).symm` of the statement against the `Iso.refl _ ≪⊗≫` glue of
`pentVar₄` (`bicategory`). The five triangle identities are landed (`AssocEquivTriangles`, `TriangleKitLean`). ∎ -/
theorem pentVar₄_eq_var_pentRev_inv (X Y Z W : B) :
    pentVar₄ X Y Z W =
      whiskerLeftIso (𝟙 X ⊗ₘ assoc Y Z W)
          (α_ (assocInv X Y (Z ⊗ W)) (assocInv (X ⊗ Y) Z W) (assoc X Y Z ⊗ₘ 𝟙 W)).symm ≪≫
        (α_ (𝟙 X ⊗ₘ assoc Y Z W) (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W)
          (assoc X Y Z ⊗ₘ 𝟙 W)).symm ≪≫
        varTgtLast (whiskerRightEquivCounit (assocCounit X Y Z) W).symm
          (varTgtFirst (whiskerLeftEquivUnit X (assocUnit Y Z W)).symm (pentRev X Y Z W).symm) := by
  have hT₁ := whiskerRightEquiv_assoc_left_triangle X Y Z W
  have hT₂ := whiskerLeftEquiv_assoc_left_triangle X Y Z W
  have hTF := assocUnit_assocCounit_left X (Y ⊗ Z) W
  have hTG := (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag (assocUnit (X ⊗ Y) Z W) (assocCounit (X ⊗ Y) Z W) (assocUnit X Y (Z ⊗ W))
    (assocCounit X Y (Z ⊗ W)) (assocUnit_assocCounit_left (X ⊗ Y) Z W) (assocUnit_assocCounit_left X Y (Z ⊗ W)))
  have hX := (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag (whiskerRightEquivUnit (assocUnit X Y Z) W)
    (whiskerRightEquivCounit (assocCounit X Y Z) W)
    (compUnit₂ (assocUnit X (Y ⊗ Z) W) (whiskerLeftEquivUnit X (assocUnit Y Z W)))
    (compCounit₂ (assocCounit X (Y ⊗ Z) W) (whiskerLeftEquivCounit X (assocCounit Y Z W))) hT₁
    ((leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag _ _ _ _ hTF hT₂)))
  simp only [pentVar₄, pentRev]
  rw [fullMate_varTgtLast_varTgtFirst _ _ hT₁ _ _ hT₂ _ _ hTF _ _ hTG, fullMate_compUnit₂_assoc,
    ← fullMate_symm _ _ hX _ _ hTG (pentagonator X Y Z W), Iso.trans_symm, Iso.symm_symm_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, Category.assoc]
  bicategory

end Pentagon

end Cattrace.BraidedMonoidalBicategory
