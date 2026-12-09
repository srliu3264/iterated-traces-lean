import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.Prefix
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.HEqCell

/-! # R2, layer W: the three generic `HEqCell`/`HEq` helpers of the regular obligation modules `LcWobl<k>` (the identity prefix factor, the fused prefix factor `g = g₁ ≫ g₂`, whiskering by equal 1-cells), stated once. Texts by kit_export_wobl_lc.py; collected into this module by dedup_set.py (G1 hand LC). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace LcCore

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
open Cattrace.MonoidalBicategory.NecklaceSigma.Paper Cattrace.MonoidalBicategory.NecklaceSigma Cattrace.NecklaceSigma Cattrace.Combinatorics

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option maxRecDepth 10000

/-- The identity prefix factor of a landed nest (an identity slot letter the PWord has not) is invisible to `HEqCell`. -/
theorem lcHEqCellIdWhiskerLeft {A₁ B₁ A₂ B₂ : B} {f : A₁ ⟶ A₁} (hf : f = 𝟙 A₁) {u v : A₁ ⟶ B₁} {u' v' : A₂ ⟶ B₂} {θ : u ⟶ v} {θ' : u' ⟶ v'}
    (h : HEqCell θ θ') : HEqCell (f ◁ θ) θ' := by
  obtain ⟨hA, hB, hu, hv, hθ⟩ := h
  subst hf hA hB; cases eq_of_heq hu; cases eq_of_heq hv; cases eq_of_heq hθ
  exact ⟨rfl, rfl, heq_of_eq (Bicategory.Strict.id_comp _), heq_of_eq (Bicategory.Strict.id_comp _), heq_id_whiskerLeft_cells θ⟩
/-- A fused prefix factor `g = g₁ ≫ g₂` of a landed nest (the slot `d.T = C1·Ex` as one whisker) against the two letters of the PWord, under `HEqCell`. -/
theorem lcHEqCellFusedWhiskerLeft {X Y Z W W' : B} {g : X ⟶ Z} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} (hT : g = g₁ ≫ g₂)
    {u v : Z ⟶ W} {u' v' : Z ⟶ W'} {θ : u ⟶ v} {θ' : u' ⟶ v'} (h : HEqCell θ θ') : HEqCell (g ◁ θ) (g₁ ◁ (g₂ ◁ θ')) := by
  obtain ⟨hA, hB, hu, hv, hθ⟩ := h
  subst hT hB; cases eq_of_heq hu; cases eq_of_heq hv; cases eq_of_heq hθ
  exact ⟨rfl, rfl, heq_of_eq (Bicategory.Strict.assoc _ _ _), heq_of_eq (Bicategory.Strict.assoc _ _ _), heq_comp_whiskerLeft_cells g₁ g₂ θ⟩
/-- Whiskering on the left by equal 1-cells (the landed prefix composite against the PWord prefix's `eval`), under `HEq`. -/
theorem lcHeqWhiskerLeftOfEq {X A Y : B} {P P' : X ⟶ A} (h : P = P') {u v : A ⟶ Y} (θ : u ⟶ v) : HEq (P ◁ θ) (P' ◁ θ) := by subst h; rfl

end

end LcCore

end TwoDualizableData

end Cattrace
