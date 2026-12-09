import Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The cell `Θ^m_R` split at its block cell `Ψ`

`psiCell X V Z` (`Ψ`) is the 2-isomorphism `b_{X,V⊗Z} ⊙ a_{V,Z,X} ⊙ b_{V,Z⊗X} ≅ a•_{X,V,Z} ⊙ b_{X⊗V,Z} ⊙ a•_{Z,X,V}` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.PsiUnitCore`, built from two hexagon modifications `R`, the inverse of a hexagon
modification `S`, the unit and the counit of the associator, the inverse of a pseudonaturality square of the braiding and one
syllepsis; this module shows that it is the block cell of the landed cell `Θ^m_R = cyclicShiftMirrorBraidR S S' R R'`
(`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`). One 2-isomorphism and two theorems, proved, no `sorry` (typed and proved
by SHEAF G4 hand UE, 2026-12-02). No event, no datum, no triangle 2-cell occurs.

## In words

`U_W` is the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse. The numbers R0–R8 are those of the
cells of the definition of `cyclicShiftMirrorBraidR`, in its order.

* `psiTail X V Z : (b_{X,V} ⊗ U_Z) ⊙ a_{V,X,Z} ⊙ (U_V ⊗ b_{X,Z}) ⊙ b_{V,Z⊗X} ≅ b_{X⊗V,Z} ⊙ a•_{Z,X,V}` — the six cells of `Ψ` after its first
  (R4, the three cells of R5, R6, R7): the part of `Ψ` behind `a•_{X,V,Z}`.
* `psiCell_eq_tail`: `psiCell X V Z` is its first cell (R2: `varSrcFirst (assocCounit X V Z) (hexR X V Z)` before `b_{V,Z⊗X}`)
  followed by `psiTail X V Z` behind `a•_{X,V,Z}` — the definition re-bracketed; coherence only.
* `cyclicShiftMirrorBraidR_eq_psi`: `cyclicShiftMirrorBraidR S S' R R'` is five cells, `Θ^m_R = R0 ; R1 ; Ψ ; R3 ; R8` — the two cells
  that see `S`, `S'` separately before the block cell, the inverse of `cyclicShiftMirrorPentR0 S S' R R'` (R0) and the inverse of the
  pseudonaturality square of `b` at `(U_{R'}, a•_{S,S',R})` (R1); the block cell `psiCell R' (S ⊗ S') R` behind
  `a_{R',S,S'⊗R} ⊙ (U_{R'} ⊗ a•_{S,S',R})`; and the two cells that see `S`, `S'` separately behind it, `cyclicShiftMirrorPentR3 S S' R R'` (R3)
  and the pseudonaturality square of `b` at `(a_{R',S,S'}, U_R)` (R8).

## The class and the proof

The cell is typed over `SyllepticMonoidalBicategoryStructWeak`, and the two theorems bind it; no axiom is used. The definition of
`cyclicShiftMirrorBraidR` applies R3 between R2 and R4; R3 acts on the letters in front of those of R4–R7, so it moves behind
`psiTail R' (S ⊗ S') R` by ONE interchange (`whisker_exchange`). The rest is the unfolding of the landed definitions
`cyclicShiftMirrorBraidR`, `cyclicShiftMirrorHexR4` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`) and of `psiTail`,
`psiCell_eq_tail`, and coherence of the bicategory.

## Where it stands

`Θ^m_R` is one half of the mirror cell `cyclicShiftMirrorBraid S S' R R'` of the junction (J′) of the bridge (U) of G4's direct route
for the weak big square; the proposition (J′-tail) of that junction holds it. With this split the cells of `Θ^m_R` that treat `S ⊗ S'` as
one 0-cell are collected in `Ψ`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The cells R4, R5 (three cells), R6, R7 of `Ψ(X, V, Z)`, behind `a•_{X,V,Z}`:
`(b_{X,V} ⊗ U_Z) ⊙ a_{V,X,Z} ⊙ (U_V ⊗ b_{X,Z}) ⊙ b_{V,Z⊗X} ≅ b_{X⊗V,Z} ⊙ a•_{Z,X,V}`. -/
def psiTail (X V Z : B) :
    (braid X V ⊗ₘ 𝟙 Z) ≫ assoc V X Z ≫ (𝟙 V ⊗ₘ braid X Z) ≫ braid V (Z ⊗ X) ≅ braid (X ⊗ V) Z ≫ assocInv Z X V :=
  Iso.refl _ ≪⊗≫
    -- R4
    whiskerLeftIso ((braid X V ⊗ₘ 𝟙 Z) ≫ assoc V X Z ≫ (𝟙 V ⊗ₘ braid X Z))
      (varSrcLast (assocUnit Z X V) (varSrcFirst (assocCounit V Z X) (hexR V Z X))) ≪⊗≫
    -- R5: `S⁻¹`
    whiskerLeftIso ((braid X V ⊗ₘ 𝟙 Z) ≫ assoc V X Z)
      (whiskerRightIso (hexS V X Z).symm
        (assoc Z V X ≫ (𝟙 Z ⊗ₘ braid V X) ≫ assocInv Z X V)) ≪⊗≫
    -- R5: the two cancellations
    whiskerLeftIso (braid X V ⊗ₘ 𝟙 Z)
      (whiskerRightIso (assocUnit V X Z).symm
        (braid (V ⊗ X) Z ≫ assocInv Z V X ≫ assoc Z V X ≫ (𝟙 Z ⊗ₘ braid V X) ≫ assocInv Z X V)) ≪⊗≫
    whiskerLeftIso ((braid X V ⊗ₘ 𝟙 Z) ≫ braid (V ⊗ X) Z)
      (whiskerRightIso (assocCounit Z V X) ((𝟙 Z ⊗ₘ braid V X) ≫ assocInv Z X V)) ≪⊗≫
    -- R6
    whiskerLeftIso (braid X V ⊗ₘ 𝟙 Z)
      (whiskerRightIso (braidNat (braid V X) (𝟙 Z)).symm (assocInv Z X V)) ≪⊗≫
    -- R7
    whiskerRightIso (whiskerRightEquivCounit (syllepsis X V) Z) (braid (X ⊗ V) Z ≫ assocInv Z X V) ≪⊗≫
    Iso.refl _

/-- `Ψ` is R2 followed by `psiTail` behind `a•_{X,V,Z}` (the definition of `psiCell` re-bracketed; coherence of `⊙`). -/
theorem psiCell_eq_tail (X V Z : B) :
    psiCell X V Z =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (varSrcFirst (assocCounit X V Z) (hexR X V Z)) (braid V (Z ⊗ X)) ≪⊗≫
        whiskerLeftIso (assocInv X V Z) (psiTail X V Z) ≪⊗≫ Iso.refl _ := by
  apply Iso.ext
  simp only [psiCell, psiTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- **`Θ^m_R = R0 ; R1 ; Ψ ; R3 ; R8`**: `cyclicShiftMirrorBraidR S S' R R'` with its block cell `psiCell R' (S ⊗ S') R` in place.
One interchange (R3 behind R4–R7), coherence of `⊙`. -/
theorem cyclicShiftMirrorBraidR_eq_psi (S S' R R' : B) :
    cyclicShiftMirrorBraidR S S' R R' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)))
          (whiskerRightIso (cyclicShiftMirrorPentR0 S S' R R').symm (braid (S ⊗ S') (R ⊗ R'))) ≪⊗≫
        whiskerLeftIso (assoc R' S (S' ⊗ R))
          (whiskerRightIso (braidNat (𝟙 R') (assocInv S S' R)).symm
            (assoc (S ⊗ S') R R' ≫ braid (S ⊗ S') (R ⊗ R'))) ≪⊗≫
        whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) (psiCell R' (S ⊗ S') R) ≪⊗≫
        whiskerRightIso (cyclicShiftMirrorPentR3 S S' R R') (braid (R' ⊗ (S ⊗ S')) R ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
        whiskerLeftIso (assocInv (R' ⊗ S) S' R)
          (whiskerRightIso (braidNat (assoc R' S S') (𝟙 R)) (assocInv R R' (S ⊗ S'))) ≪⊗≫
        Iso.refl _ := by
  apply Iso.ext
  rw [psiCell_eq_tail]
  obtain ⟨E, hE⟩ : ∃ E, E = (cyclicShiftMirrorPentR3 S S' R R').hom ▷ _ ≫ _ ◁ (psiTail R' (S ⊗ S') R).hom := ⟨_, rfl⟩
  calc (cyclicShiftMirrorBraidR S S' R R').hom
      = 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) ⊗≫
          (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R))) ◁
            ((cyclicShiftMirrorPentR0 S S' R R').inv ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫
          assoc R' S (S' ⊗ R) ◁ ((braidNat (𝟙 R') (assocInv S S' R)).inv ▷
            (assoc (S ⊗ S') R R' ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫
          (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁
            ((varSrcFirst (assocCounit R' (S ⊗ S') R) (hexR R' (S ⊗ S') R)).hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫
          E ⊗≫
          assocInv (R' ⊗ S) S' R ◁ ((braidNat (assoc R' S S') (𝟙 R)).hom ▷ assocInv R R' (S ⊗ S')) ⊗≫
          𝟙 (cyclicShiftMirrorMid S S' R R') := by
        rw [hE]
        simp only [cyclicShiftMirrorBraidR, cyclicShiftMirrorHexR4, psiTail, bicategoricalIsoComp, Iso.trans_hom,
          Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 (cyclicShiftMirror R R' S S' ≫ braid (S ⊗ S') (R ⊗ R')) ⊗≫
          (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R))) ◁
            ((cyclicShiftMirrorPentR0 S S' R R').inv ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫
          assoc R' S (S' ⊗ R) ◁ ((braidNat (𝟙 R') (assocInv S S' R)).inv ▷
            (assoc (S ⊗ S') R R' ≫ braid (S ⊗ S') (R ⊗ R'))) ⊗≫
          (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁
            ((varSrcFirst (assocCounit R' (S ⊗ S') R) (hexR R' (S ⊗ S') R)).hom ▷ braid (S ⊗ S') (R ⊗ R')) ⊗≫
          (_ ◁ (psiTail R' (S ⊗ S') R).hom ≫ (cyclicShiftMirrorPentR3 S S' R R').hom ▷ _) ⊗≫
          assocInv (R' ⊗ S) S' R ◁ ((braidNat (assoc R' S S') (𝟙 R)).hom ▷ assocInv R R' (S ⊗ S')) ⊗≫
          𝟙 (cyclicShiftMirrorMid S S' R R') := by
        rw [hE, ← whisker_exchange]
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory

end Cattrace.BraidedMonoidalBicategory
