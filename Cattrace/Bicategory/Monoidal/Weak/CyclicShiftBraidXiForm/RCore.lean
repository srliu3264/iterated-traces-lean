import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5t
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.RNuSplit
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.RBreenRoute

/-!
# The three-object core of the right half of the cyclic-shift compatibility cell in `Ξ`–`ν` form

Part module of `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm` (DAG node `lem_cyclic_shift_braid_halves_xi_form`, part R = brick G″ of the
residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`; G3 hand GR for G2 under the text protocol, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111); Stay's axioms (`literature/stay-compact-closed-bicategories/src/ccb.tex`: the sylleptic
axiom l. 1942-1954, the symmetry axiom l. 2088-2126, the Breen axiom l. 1793-1940). The statements are the agent's.

Between its associativity steps R1 and R3, the right half `Θ_R = cyclicShiftBraidR R R' S S'` of `cyclicShiftBraid` involves three objects only:
`A = S`, `C = R' ⊗ R`, `D = S'`. Its steps R2 (`S'_1(A,C,D) = hexSVarFirst A C D`) and R4–R7 turn `b_{A⊗C,D} ⊙ a•_{D,A,C} ⊙ b_{D⊗A,C}` into
`a_{A,C,D} ⊙ b_{A,C⊗D} ⊙ a_{C,D,A}`.

* `cyclicShiftBraidRCoreTail A C D : hexSTgt A C D ⊙ b_{D⊗A,C} ≅ b_{A,C⊗D} ⊙ a_{C,D,A}`: the steps R4–R7 of `Θ_R` at three free objects (the text of
  `cyclicShiftBraidR`, `Cattrace.Bicategory.Monoidal.CyclicShiftBraiding` l. 178-202, without its left whisker `a_{S,R',R⊗S'} ⊙ (S ⊗ a•_{R',R,S'})`):
  R4 `S_1(D,A,C)` opening `b_{D⊗A,C}`, R5 `R⁻¹_{A,D,C}` with the two cancellations, R6 the slide `b_{(U_A, b_{D,C})}⁻¹`, R7 the kill `A ⊗ ν_{C,D}`.
* `cyclicShiftBraidR_core_eq_xi_syllepsis A C D` (the core of brick G″): `R2 ; (a_{A,C,D} ◁ tail) = ε_{a,(C,D,A)}⁻¹ ; Ξ⁻¹_{C,D,A} ; ν_{A⊗C,D}`.

**Proof** (from the right side to the left; every cell below is a cell of the unfolded right side, of a cited lemma, or a zigzag).
(1) Unfold `Ξ⁻¹_{C,D,A}` (`threeBlockXiIso`): (x5)⁻¹ `(C ⊗ ν_{D,A})⁻¹`, (x4)⁻¹ `b_{(b_{D,A},U_C)}⁻¹`, `ε⁻¹_{a,(C,A,D)}`, `η_{a,(A,D,C)}`, (x3)⁻¹ `S_{A,D,C}`,
(x2)⁻¹ `R_1(A,C,D)⁻¹`, `ε⁻¹_{a,(A,C,D)}`, (x1)⁻¹ `R_1(D,A,C)⁻¹`. (2) The last two with `ν_{A⊗C,D}` are `S'_1(A,C,D)` followed by the strand syllepses
`ν_{A,D} ⊗ C`, `ε_{a,(A,D,C)}`, `A ⊗ ν_{C,D}`: the ν-split `syllepsis_hexS_counit_form_varFirst A C D` (Stay's sylleptic axiom). (3) `S'_1(A,C,D)` acts on
the first two letters and passes everything before it (`whisker_exchange`): it is R2. (4) The kill `ν_{A,D} ⊗ C` passes (x3)⁻¹, (x2)⁻¹ and their frame
cells (`whisker_exchange`) and meets (x5)⁻¹, (x4)⁻¹: insert–slide–kill is the single slide `b_{(b_{A,D},U_C)}` — the landed triangle slide
`triangleSlide_right_mirror C A D` (Stay's SYMMETRY axiom; the only use). (5) The kill `ε_{a,(A,D,C)}` passes (x3)⁻¹, (x2)⁻¹ (`whisker_exchange`) and meets
`η_{a,(A,D,C)}` in the right zigzag of `a ⊣ a•` (`assocUnit_assocCounit_right`); what remains of (x3)⁻¹ is `S''_1(A,D,C) = hexSVarLast A D C`. (6) Now the
cells between R2 and `A ⊗ ν_{C,D}` are `ε⁻¹_{a,(C,D,A)}`, `b_{(b_{A,D},U_C)}`, `S''_1(A,D,C)`, `R_1(A,C,D)⁻¹`: by Breen's axiom in the form
`breen_sndRoute_eq_fstSlide A D C` they are `S_1(D,A,C)`, `R_1(A,D,C)⁻¹`, `b_{(U_A,b_{D,C})}⁻¹` — R4, R5 with its cancellations, R6; and `A ⊗ ν_{C,D}` is R7.
The glue is `bicategory`. Binder of the theorem `[SymmetricMonoidalBicategoryWeak B]`: in the degree model (2-cells in `ℤ`, `ν_{A,M} = ⟨deg A, deg M⟩`)
the left side is `⟨C, D⟩` and the right side `−⟨D, A⟩ + ⟨A ⊗ C, D⟩`, equal iff `⟨D, A⟩ = ⟨A, D⟩`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Tail

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The steps R4–R7 of `Θ_R = cyclicShiftBraidR` at three free objects `A C D` (in `Θ_R`: `A = S`, `C = R' ⊗ R`, `D = S'`), a 2-isomorphism
`hexSTgt A C D ⊙ b_{D⊗A,C} ≅ b_{A,C⊗D} ⊙ a_{C,D,A}`: R4 the hexagon `S_{D,A,C}` varied along `a•_{D,A,C}` and `a•_{C,D,A}` (the cell of
`cyclicShiftHexR4`), R5 `R⁻¹_{A,D,C}` on `(b_{A,D} ⊗ C) ⊙ a_{D,A,C} ⊙ (D ⊗ b_{A,C})` with `a•_{A,D,C} ⊙ a_{A,D,C}` and `a_{D,C,A} ⊙ a•_{D,C,A}` cancelled, R6 the
inverse pseudonaturality 2-cell of `b` at `(U_A, b_{D,C})`, R7 the full twist `(A ⊗ b_{C,D}) ⊙ (A ⊗ b_{D,C})` cancelled by `ν_{C,D}`. The text of
`cyclicShiftBraidR` l. 178-202 with its left whisker removed. -/
def cyclicShiftBraidRCoreTail (A C D : B) :
    hexSTgt A C D ≫ braid (D ⊗ A) C ≅ braid A (C ⊗ D) ≫ assoc C D A :=
  Iso.refl _ ≪⊗≫
    -- R4
    whiskerLeftIso ((𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C))
      (varSrcLast (assocCounit C D A).symm (varSrcFirst (assocUnit D A C).symm (hexS D A C))) ≪⊗≫
    -- R5: `R⁻¹`
    whiskerLeftIso ((𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C)
      (whiskerRightIso (hexR A D C).symm (assocInv D C A ≫ (braid D C ⊗ₘ 𝟙 A) ≫ assoc C D A)) ≪⊗≫
    -- R5: the two cancellations
    whiskerLeftIso (𝟙 A ⊗ₘ braid C D)
      (whiskerRightIso (assocCounit A D C)
        (braid A (D ⊗ C) ≫ assoc D C A ≫ assocInv D C A ≫ (braid D C ⊗ₘ 𝟙 A) ≫ assoc C D A)) ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ braid C D) ≫ braid A (D ⊗ C))
      (whiskerRightIso (assocUnit D C A).symm ((braid D C ⊗ₘ 𝟙 A) ≫ assoc C D A)) ≪⊗≫
    -- R6
    whiskerLeftIso (𝟙 A ⊗ₘ braid C D)
      (whiskerRightIso (braidNat (𝟙 A) (braid D C)).symm (assoc C D A)) ≪⊗≫
    -- R7
    whiskerRightIso (whiskerLeftEquivCounit A (syllepsis C D)) (braid A (C ⊗ D) ≫ assoc C D A) ≪⊗≫
    Iso.refl _

end Tail

section Core

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The three-object core of brick G″**: on `b_{A⊗C,D} ⊙ a•_{D,A,C} ⊙ b_{D⊗A,C}`, the steps R2 (`hexSVarFirst A C D`) and R4–R7
(`cyclicShiftBraidRCoreTail A C D`) of `Θ_R` equal the inverse counit of `a` at `(C, D, A)`, the inverse three-block cell `Ξ⁻¹_{C,D,A}` and the
syllepsis `ν_{A⊗C,D}`; both end at `a_{A,C,D} ⊙ b_{A,C⊗D} ⊙ a_{C,D,A}`. Proof in the module docstring: the ν-split (Stay's sylleptic axiom), the triangle
slide (the symmetry axiom), one zigzag of `a`, Breen's axiom. -/
theorem cyclicShiftBraidR_core_eq_xi_syllepsis (A C D : B) :
    𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
      (hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ⊗≫
      assoc A C D ◁ (cyclicShiftBraidRCoreTail A C D).hom ⊗≫
      𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) =
    𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
      (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
      braid (A ⊗ C) D ◁ ((threeBlockXiIso C D A).inv ▷ assoc C D A) ⊗≫
      (syllepsis (A ⊗ C) D).hom ▷ (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) ⊗≫
      𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
  have nuS := syllepsis_hexS_counit_form_varFirst A C D
  have ts := triangleSlide_right_mirror C A D
  have br := breen_sndRoute_eq_fstSlide A D C
  have tri3 := assocUnit_assocCounit_right A D C
  have ex1 := whisker_exchange (hexSVarFirst A C D).hom
    (𝟙 (braid (D ⊗ A) C) ⊗≫
          braid (D ⊗ A) C ◁ (assocCounit C D A).inv ⊗≫
          braid (D ⊗ A) C ◁ ((whiskerLeftEquivCounit C (syllepsis D A)).inv ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (braidNat (braid D A) (𝟙 C)).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          ((braid D A ⊗ₘ 𝟙 C) ≫ braid (A ⊗ D) C) ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid D A ⊗ₘ 𝟙 C) ◁ ((assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          ((braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C) ◁ ((hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          ((braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C ≫ (𝟙 A ⊗ₘ braid D C)) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 ((braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A))
  have ex2 := whisker_exchange (whiskerRightEquivCounit (syllepsis A D) C).hom
    (𝟙 (braid (A ⊗ D) C ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          braid (A ⊗ D) C ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          assoc A D C ◁ ((hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C)) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A))
  have ex3 := whisker_exchange (assocCounit A D C).hom
    (𝟙 (assocInv A D C ≫ braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          (hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          (𝟙 A ⊗ₘ braid D C) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A))
  symm
  calc _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ◁ ((whiskerLeftEquivCounit C (syllepsis D A)).inv ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C) ◁ ((braidNat (braid D A) (𝟙 C)).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ (braid D A ⊗ₘ 𝟙 C) ≫ braid (A ⊗ D) C) ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ (braid D A ⊗ₘ 𝟙 C)) ◁ ((assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ (braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C) ◁ ((hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ (braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C ≫ (𝟙 A ⊗ₘ braid D C)) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          (𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ hexRTgt D A C) ⊗≫
      (braid (A ⊗ C) D ≫ assocInv D A C ≫ hexRTgt D A C) ◁ (assocCounit A C D).inv ⊗≫
      braid (A ⊗ C) D ◁ ((hexRVar₁ D A C).inv ▷ assoc A C D) ⊗≫
      (syllepsis (A ⊗ C) D).hom ▷ assoc A C D ⊗≫
      𝟙 (assoc A C D)) ▷ (braid A (C ⊗ D) ≫ assoc C D A) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          simp only [threeBlockXiIso, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv,
            whiskerRightIso_inv]
          bicategory
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ◁ ((whiskerLeftEquivCounit C (syllepsis D A)).inv ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C) ◁ ((braidNat (braid D A) (𝟙 C)).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ (braid D A ⊗ₘ 𝟙 C) ≫ braid (A ⊗ D) C) ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ (braid D A ⊗ₘ 𝟙 C)) ◁ ((assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ (braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C) ◁ ((hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid (A ⊗ C) D ≫ assocInv D A C ≫ (braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C ≫ (𝟙 A ⊗ₘ braid D C)) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          (𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ hexRTgt D A C) ⊗≫
      (hexSVarFirst A C D).hom ▷ hexRTgt D A C ⊗≫
      assoc A C D ◁ (syllepsisHexSStrands A C D).hom ⊗≫
      𝟙 (assoc A C D)) ▷ (braid A (C ⊗ D) ≫ assoc C D A) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          rw [nuS]
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          ((braid (A ⊗ C) D ≫ assocInv D A C) ◁ (𝟙 (braid (D ⊗ A) C) ⊗≫
          braid (D ⊗ A) C ◁ (assocCounit C D A).inv ⊗≫
          braid (D ⊗ A) C ◁ ((whiskerLeftEquivCounit C (syllepsis D A)).inv ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (braidNat (braid D A) (𝟙 C)).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          ((braid D A ⊗ₘ 𝟙 C) ≫ braid (A ⊗ D) C) ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid D A ⊗ₘ 𝟙 C) ◁ ((assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          ((braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C) ◁ ((hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          ((braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C ≫ (𝟙 A ⊗ₘ braid D C)) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 ((braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ≫
          (hexSVarFirst A C D).hom ▷ ((braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ ((whiskerRightEquivCounit (syllepsis A D) C).hom ▷ (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ ((assocCounit A D C).hom ▷ ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          simp only [syllepsisHexSStrands, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          ((hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C)) ◁ (𝟙 (braid (D ⊗ A) C) ⊗≫
          braid (D ⊗ A) C ◁ (assocCounit C D A).inv ⊗≫
          braid (D ⊗ A) C ◁ ((whiskerLeftEquivCounit C (syllepsis D A)).inv ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (braidNat (braid D A) (𝟙 C)).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          ((braid D A ⊗ₘ 𝟙 C) ≫ braid (A ⊗ D) C) ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (braid D A ⊗ₘ 𝟙 C) ◁ ((assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          ((braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C) ◁ ((hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          ((braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C ≫ (𝟙 A ⊗ₘ braid D C)) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 ((braid D A ⊗ₘ 𝟙 C) ≫ assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A))) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ ((whiskerRightEquivCounit (syllepsis A D) C).hom ▷ (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ ((assocCounit A D C).hom ▷ ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          rw [ex1]
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ ((whiskerLeftEquivCounit C (syllepsis D A)).inv ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C)) ◁ ((braidNat (braid D A) (𝟙 C)).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ (((braid A D ⊗ₘ 𝟙 C) ≫ (braid D A ⊗ₘ 𝟙 C)) ◁ (𝟙 (braid (A ⊗ D) C ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          braid (A ⊗ D) C ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          assoc A D C ◁ ((hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C)) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ≫
          (whiskerRightEquivCounit (syllepsis A D) C).hom ▷ (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ ((assocCounit A D C).hom ▷ ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          bicategory
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ ((whiskerLeftEquivCounit C (syllepsis D A)).inv ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C)) ◁ ((braidNat (braid D A) (𝟙 C)).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ ((whiskerRightEquivCounit (syllepsis A D) C).hom ▷ (braid (A ⊗ D) C ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ≫
          𝟙 ((A ⊗ D) ⊗ C) ◁ (𝟙 (braid (A ⊗ D) C ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          braid (A ⊗ D) C ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          assoc A D C ◁ ((hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C)) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A))) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ ((assocCounit A D C).hom ▷ ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          rw [ex2]
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ ((𝟙 ((braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ⊗≫
          ((braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ (whiskerLeftEquivCounit C (syllepsis D A)).inv ⊗≫
          (braid A D ⊗ₘ 𝟙 C) ◁ ((braidNat (braid D A) (𝟙 C)).inv ▷ (𝟙 C ⊗ₘ braid A D)) ⊗≫
          (whiskerRightEquivCounit (syllepsis A D) C).hom ▷ (braid (A ⊗ D) C ≫ (𝟙 C ⊗ₘ braid A D)) ⊗≫
          𝟙 (braid (A ⊗ D) C ≫ (𝟙 C ⊗ₘ braid A D))) ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ (𝟙 (braid (A ⊗ D) C ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          braid (A ⊗ D) C ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          assoc A D C ◁ ((hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C)) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ ((assocCounit A D C).hom ▷ ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          bicategory
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ ((braidNat (braid A D) (𝟙 C)).hom ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ (𝟙 (braid (A ⊗ D) C ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          braid (A ⊗ D) C ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          assoc A D C ◁ ((hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C)) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 (assoc A D C ≫ (𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ ((assocCounit A D C).hom ▷ ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          rw [ts]
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ ((braidNat (braid A D) (𝟙 C)).hom ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ braid (A ⊗ D) C) ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ ((assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ ((assocInv A D C ≫ assoc A D C) ◁ (𝟙 (assocInv A D C ≫ braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          (hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          (𝟙 A ⊗ₘ braid D C) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ≫
          (assocCounit A D C).hom ▷ ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          bicategory
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ ((braidNat (braid A D) (𝟙 C)).hom ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ braid (A ⊗ D) C) ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ ((assocUnit A D C).hom ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ ((assocCounit A D C).hom ▷ (assocInv A D C ≫ braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ≫
          𝟙 (A ⊗ (D ⊗ C)) ◁ (𝟙 (assocInv A D C ≫ braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          (hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          (𝟙 A ⊗ₘ braid D C) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A))) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          rw [ex3]
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C) ◁ ((braidNat (braid A D) (𝟙 C)).hom ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D) ≫ assocInv A D C ≫ braid (A ⊗ D) C) ◁ ((assocCounit C A D).inv ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ ((assocInv A D C ◁ (assocUnit A D C).hom ≫ (α_ (assocInv A D C) (assoc A D C) (assocInv A D C)).inv ≫ (assocCounit A D C).hom ▷ assocInv A D C) ▷ (braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A)) ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ (𝟙 (assocInv A D C ≫ braid (A ⊗ D) C ≫ assocInv C A D ≫ assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          (hexS A D C).hom ▷ (assoc C A D ≫ (𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
          (𝟙 A ⊗ₘ braid D C) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
          𝟙 ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          bicategory
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ (𝟙 (assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ⊗≫
      (assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ◁ (assocCounit C D A).inv ⊗≫
      assocInv A D C ◁ ((braidNat (braid A D) (𝟙 C)).hom ▷ (assocInv C D A ≫ assoc C D A)) ⊗≫
      (hexSVarLast A D C).hom ▷ ((𝟙 C ⊗ₘ braid A D) ≫ assocInv C D A ≫ assoc C D A) ⊗≫
      (𝟙 A ⊗ₘ braid D C) ◁ ((hexRVar₁ A C D).inv ▷ assoc C D A) ⊗≫
      𝟙 ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          rw [tri3]
          simp only [hexSVarLast, varSrcLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
    _ = 𝟙 (braid (A ⊗ C) D ≫ assocInv D A C ≫ braid (D ⊗ A) C) ⊗≫
          (hexSVarFirst A C D).hom ▷ braid (D ⊗ A) C ⊗≫
          (assoc A C D ≫ (𝟙 A ⊗ₘ braid C D)) ◁ (𝟙 (assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C) ≫ braid (D ⊗ A) C) ⊗≫
      (assocInv A D C ≫ (braid A D ⊗ₘ 𝟙 C)) ◁ (hexSVar₁ D A C).hom ⊗≫
      (hexRVar₁ A D C).inv ▷ ((braid D C ⊗ₘ 𝟙 A) ≫ assoc C D A) ⊗≫
      (braidNat (𝟙 A) (braid D C)).inv ▷ assoc C D A ⊗≫
      𝟙 ((𝟙 A ⊗ₘ braid D C) ≫ braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          assoc A C D ◁ ((whiskerLeftEquivCounit A (syllepsis C D)).hom ▷ (braid A (C ⊗ D) ≫ assoc C D A)) ⊗≫
          𝟙 (assoc A C D ≫ braid A (C ⊗ D) ≫ assoc C D A) := by
          rw [← br]
    _ = _ := by
          simp only [cyclicShiftBraidRCoreTail, hexSVar₁, hexSVarFirst, hexRVar₁, varSrcLast, varSrcFirst, bicategoricalIsoComp,
            Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
            whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
          bicategory

end Core

end BraidedMonoidalBicategory

end Cattrace
