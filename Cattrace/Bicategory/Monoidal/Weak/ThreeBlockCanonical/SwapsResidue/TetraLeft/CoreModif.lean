import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.LCoreBreen
import Cattrace.Bicategory.Monoidal.ModificationAxioms

/-!
# The `Ξ`–`ν` core of brick G is a modification in its third slot

DAG node `lem_three_block_swaps_residue_tetra_left` (region S3 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraLeft/CoreModif`: G2 hand t1, 2026-12-02. Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal
symmetry map"); the modification axioms of `Ξ` (`lem_three_block_braiding_modification`), of the syllepsis (Stay,
`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1942–1954) and of the unit of `a`. The statement is the agent's.

This is the slot transport of the left tetrahedron T1: the three-object core `cyclicShiftXiSyllepsisLCore S T Z` of the left half
`Θ_L` (brick G: `Ξ⁻¹_{Z,S,T}`, `ν_{T,Z⊗S}`, the inverse unit of `a` at `(T, Z, S)`) depends on the block `Z = R ⊗ S'` as a single object,
so it is carried along ANY 1-cell `f : Z₁ ⟶ Z₂` — in T1 along the associator `a•_{Bx,Y,Z'} : Bx ⊗ By ⟶ (Bx ⊗ Y) ⊗ Z'`, which is not a
tensor product of 1-cells of the four slots of `Θ_L` (so `cyclicShiftBraidL_isModif` does not apply).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- REGION T1-transport (DAG node `lem_three_block_swaps_residue_tetra_left`; three free objects and a free 1-cell): the core
`cyclicShiftXiSyllepsisLCore S T Z : a•_{S,T,Z} ⊙ b_{S⊗T,Z} ⊙ a•_{Z,S,T} ⊙ b_{Z⊗S,T} ⊙ a•_{T,Z,S} ≅ b_{S,T⊗Z}` satisfies the modification axiom in
`Z` at every `f : Z₁ ⟶ Z₂`, between the `compNat` pasting of the pseudonaturality cells of the five factors of its source word at
`(U_S, U_T, f)` and the pseudonaturality cell `b_{(U_S, U_T ⊗ f)}` of its target.

Proof. The three factors of the core satisfy the axiom: `Ξ⁻¹_{Z,S,T}` by `threeBlockXi_naturality (𝟙 S) (𝟙 T) f` (inverted, `IsModif.symm`),
whiskered on the right by the cells of `b_{Z⊗S,T} ⊙ a•_{T,Z,S}`; `ν_{T,Z⊗S}` by `syllepsis_naturality` at `(U_T, f ⊗ U_S)`
(`syllepsis_isModif`), whiskered on the right by the cell of `a•_{T,Z,S}` and on the left by those of `b_{S,T⊗Z} ⊙ a_{T,Z,S}`; the inverse
unit of `a` by `assocUnit_isModif (𝟙 T) f (𝟙 S)` (inverted), whiskered on the left by the cell of `b_{S,T⊗Z}`. They are glued by
`IsModif.bicategoricalIsoComp`; the four junctions are equations between associators and unitors of `B` and the same whiskered squares
in the same order (`bicategory`). -/
theorem cyclicShiftXiSyllepsisLCore_isModif (S T : B) {Z₁ Z₂ : B} (f : Z₁ ⟶ Z₂) :
    IsModif
      (compNat (assocInvNat (𝟙 S) (𝟙 T) f) (compNat (braidNat (𝟙 S ⊗ₘ 𝟙 T) f) (compNat (assocInvNat f (𝟙 S) (𝟙 T))
        (compNat (braidNat (f ⊗ₘ 𝟙 S) (𝟙 T)) (assocInvNat (𝟙 T) f (𝟙 S))))))
      (braidNat (𝟙 S) (𝟙 T ⊗ₘ f))
      (cyclicShiftXiSyllepsisLCore S T Z₂).hom (cyclicShiftXiSyllepsisLCore S T Z₁).hom := by
  have hΞ : IsModif (threeBlockSrcNat (𝟙 S) (𝟙 T) f) (threeBlockTgtNat (𝟙 S) (𝟙 T) f)
      (threeBlockXiIso Z₂ S T).hom (threeBlockXiIso Z₁ S T).hom :=
    threeBlockXi_naturality (𝟙 S) (𝟙 T) f
  unfold cyclicShiftXiSyllepsisLCore
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    (hΞ.symm.whiskerRight (compNat (braidNat (f ⊗ₘ 𝟙 S) (𝟙 T)) (assocInvNat (𝟙 T) f (𝟙 S)))) ?_
    (IsModif.bicategoricalIsoComp
    (((syllepsis_isModif (𝟙 T) (f ⊗ₘ 𝟙 S)).whiskerRight (assocInvNat (𝟙 T) f (𝟙 S))).whiskerLeft
      (compNat (braidNat (𝟙 S) (𝟙 T ⊗ₘ f)) (assocNat (𝟙 T) f (𝟙 S)))) ?_
    (IsModif.bicategoricalIsoComp
    ((assocUnit_isModif (𝟙 T) f (𝟙 S)).symm.whiskerLeft (braidNat (𝟙 S) (𝟙 T ⊗ₘ f))) ?_
    (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, threeBlockSrcNat, threeBlockTgtNat, syllepsisSrcNat]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
