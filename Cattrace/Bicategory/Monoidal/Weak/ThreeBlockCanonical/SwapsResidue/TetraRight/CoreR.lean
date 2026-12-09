import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm
import Cattrace.Bicategory.Monoidal.ModificationAxioms

/-!
# The `Ξ`–`ν` core of brick G″ as a cell of its own, and its modification axiom

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), part `TetraRight/CoreR`: G2 hand t2, 2026-12-02. Source: Campbell–Ponto, proof of
Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal
symmetry map"); the modification axioms of `Ξ` (`lem_three_block_braiding_modification`), of the syllepsis (Stay,
`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1942–1954) and of the counit of `a`. The statements are the agent's.

In the rotation reading (`Weak.CyclicShiftBraidXiForm`): on the cyclic word `A C D` the rotation by `A ⊗ C` followed by the rotation by
`D ⊗ A` is a full turn followed by the rotation by `A`. The cell

  `cyclicShiftXiSyllepsisRCore A C D : b_{A⊗C,D} ⊙ a•_{D,A,C} ⊙ b_{D⊗A,C} ≅ a_{A,C,D} ⊙ b_{A,C⊗D} ⊙ a_{C,D,A}`

splits the second rotation by `Ξ⁻¹_{C,D,A}` into the rotations by `D` and by `A` and cancels the rotation by `A ⊗ C` against the rotation
by `D` with `ν_{A⊗C,D}`. It is the right side of the three-object core `cyclicShiftBraidR_core_eq_xi_syllepsis` of brick G″, so the right
half `Θ_R = cyclicShiftBraidR R R' S S'` is its own associativity steps R0, R1, this cell at `(S, R' ⊗ R, S')`, and its steps R3, R8
(`cyclicShiftBraidR_eq_core`). The cell depends on each of its three objects as a single object: it is carried along ANY triple of
1-cells (`cyclicShiftXiSyllepsisRCore_isModif`) — in the right tetrahedron T2 along `a_{Y,Z',Z}` in its first slot and along
`ψ = a•_{Z',Bz,X} ⊙ (a•_{Z',Z,X'} ⊗ U_X) ⊙ a_{Ez,X',X}` in its second, neither of which is a tensor product of 1-cells of the four slots of
`Θ_R` (so `cyclicShiftBraidR_isModif` does not apply).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Core

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The `Ξ`–`ν` core of the right half `Θ_R` of the cyclic-shift compatibility cell at three free objects (in `Θ_R`: `A = S`,
`C = R' ⊗ R`, `D = S'`): the inverse counit of `a` inserting `a•_{C,D,A} ⊙ a_{C,D,A}`, the inverse three-block cell
`Ξ⁻¹_{C,D,A} : a•_{D,A,C} ⊙ b_{D⊗A,C} ⊙ a•_{C,D,A} ≅ b_{D,A⊗C} ⊙ a_{A,C,D} ⊙ b_{A,C⊗D}`, and the syllepsis `ν_{A⊗C,D}` cancelling
`b_{A⊗C,D} ⊙ b_{D,A⊗C}`. -/
def cyclicShiftXiSyllepsisRCore (A C D : B) :
    braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C ≅ assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) (assocCounit C D A).symm ≪⊗≫
    whiskerLeftIso (braid (A ⊗ C) D) (whiskerRightIso (threeBlockXiIso C D A).symm (assoc C D A)) ≪⊗≫
    whiskerRightIso (syllepsis (A ⊗ C) D) (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) ≪⊗≫
    Iso.refl _

/-- REGION T2-transport (DAG node `lem_three_block_swaps_residue_tetra_right`; six free objects and three free 1-cells): the core
`cyclicShiftXiSyllepsisRCore A C D` satisfies the modification axiom at every `(f, g, h) : (A₁, C₁, D₁) ⟶ (A₂, C₂, D₂)`, between the
`compNat` pasting of the pseudonaturality cells of the three factors `b_{A⊗C,D}`, `a•_{D,A,C}`, `b_{D⊗A,C}` of its source word and that of
the three factors `a_{A,C,D}`, `b_{A,C⊗D}`, `a_{C,D,A}` of its target word.

Proof. The three factors of the core satisfy the axiom: the inverse counit of `a` by `assocCounit_isModif g h f` (inverted,
`IsModif.symm`), whiskered on the left by the cells of the source word; `Ξ⁻¹_{C,D,A}` by `threeBlockXi_naturality h f g` (inverted),
whiskered on the left by the cell of `b_{A⊗C,D}` and on the right by that of `a_{C,D,A}`; `ν_{A⊗C,D}` by `syllepsis_naturality` at
`(f ⊗ g, h)` (`syllepsis_isModif`), whiskered on the right by the cells of the target word. They are glued by
`IsModif.bicategoricalIsoComp`; the four junctions are equations between associators and unitors of `B` and the same whiskered squares
in the same order (`bicategory`). -/
theorem cyclicShiftXiSyllepsisRCore_isModif {A₁ A₂ C₁ C₂ D₁ D₂ : B} (f : A₁ ⟶ A₂) (g : C₁ ⟶ C₂) (h : D₁ ⟶ D₂) :
    IsModif
      (compNat (braidNat (f ⊗ₘ g) h) (compNat (assocInvNat h f g) (braidNat (h ⊗ₘ f) g)))
      (compNat (assocNat f g h) (compNat (braidNat f (g ⊗ₘ h)) (assocNat g h f)))
      (cyclicShiftXiSyllepsisRCore A₂ C₂ D₂).hom (cyclicShiftXiSyllepsisRCore A₁ C₁ D₁).hom := by
  have hΞ : IsModif (threeBlockSrcNat h f g) (threeBlockTgtNat h f g)
      (threeBlockXiIso C₂ D₂ A₂).hom (threeBlockXiIso C₁ D₁ A₁).hom :=
    threeBlockXi_naturality h f g
  unfold cyclicShiftXiSyllepsisRCore
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    ((assocCounit_isModif g h f).symm.whiskerLeft
      (compNat (braidNat (f ⊗ₘ g) h) (compNat (assocInvNat h f g) (braidNat (h ⊗ₘ f) g)))) ?_
    (IsModif.bicategoricalIsoComp
    ((hΞ.symm.whiskerRight (assocNat g h f)).whiskerLeft (braidNat (f ⊗ₘ g) h)) ?_
    (IsModif.bicategoricalIsoComp
    ((syllepsis_isModif (f ⊗ₘ g) h).whiskerRight
      (compNat (assocNat f g h) (compNat (braidNat f (g ⊗ₘ h)) (assocNat g h f)))) ?_
    (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [compNat_hom, idNat_hom, threeBlockSrcNat, threeBlockTgtNat, syllepsisSrcNat]
    bicategory

end Core

section Form

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- REGION T2-G″ (DAG node `lem_three_block_swaps_residue_tetra_right`): brick G″ with its `Ξ`–`ν` part named — the right half
`Θ_R = cyclicShiftBraidR R R' S S'` is R0 (`cyclicShiftPentR0⁻¹`), R1 (`b_{(a_{S,R',R},U_{S'})}⁻¹`), the core
`cyclicShiftXiSyllepsisRCore S (R' ⊗ R) S'` whiskered on the left by `a•_{S⊗R',R,S'} ⊙ (a_{S,R',R} ⊗ U_{S'})`, R3 (`cyclicShiftPentR3`) and R8
(`b_{(U_S,a•_{R',R,S'})}`).

Proof. `cyclicShiftBraidR_eq_xi_syllepsis R R' S S'` (brick G″); its third, fourth and fifth factors are the three factors of the core
with the same whiskerings up to the associators of `B` (unfolding, `bicategory`). -/
theorem cyclicShiftBraidR_eq_core (R R' S S' : B) :
    cyclicShiftBraidR R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ braid ((S ⊗ R') ⊗ R) S')
          (whiskerRightIso (cyclicShiftPentR0 R R' S S').symm (braid (S' ⊗ S) (R' ⊗ R))) ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ R') R S')
          (whiskerRightIso (braidNat (assoc S R' R) (𝟙 S')).symm
            (assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R))) ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S'))
          (cyclicShiftXiSyllepsisRCore S (R' ⊗ R) S') ≪⊗≫
        whiskerRightIso (cyclicShiftPentR3 R R' S S')
          (braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        whiskerLeftIso (assoc S R' (R ⊗ S'))
          (whiskerRightIso (braidNat (𝟙 S) (assocInv R' R S')) (assoc (R' ⊗ R) S' S)) ≪⊗≫
        Iso.refl _ := by
  rw [cyclicShiftBraidR_eq_xi_syllepsis]
  ext
  simp only [cyclicShiftXiSyllepsisRCore, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

end Form

end BraidedMonoidalBicategory

end Cattrace
