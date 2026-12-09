import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.LCoreXi
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm.RCore

/-!
# The two halves of the cyclic-shift compatibility cell in `Ξ`–`ν` form (lower side)

DAG node `lem_cyclic_shift_braid_halves_xi_form` (bricks G, G″ of the residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`;
plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §2–§3, G2 hand sg, 2026-12-02). Source: Campbell–Ponto, proof of Proposition 6.11,
Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111, "commute by the naturality of the monoidal symmetry map");
Stay's hexagon modifications `R`, `S` and the syllepsis `ν` with its axioms (`literature/stay-compact-closed-bicategories/src/ccb.tex`
l. 1122–1180, 1942–1954) and the symmetry axiom (l. 2088–2126). The statements are the agent's.

**The rotation reading.** On a cyclic word of blocks every braiding `b_{A,M} : A ⊗ M → M ⊗ A` rotates the word by the block `A`. The
three-block cell `Ξ_{X,Y,Z} = threeBlockXiIso X Y Z : b_{Y,Z⊗X} ⊙ a ⊙ b_{Z,X⊗Y} ≅ a• ⊙ b_{Y⊗Z,X} ⊙ a•` composes two rotations (`Y`, then
`Z`) into one (`Y ⊗ Z`), and the syllepsis `ν_{A,M} : b_{A,M} ⊙ b_{M,A} ≅ 𝟙` cancels a full turn. The two halves `Θ_L`, `Θ_R` of
`cyclicShiftBraid` are rotations that pass the full turn:

* `Θ_L : b_{S⊗R',Zz} ⊙ P_{R,S} ≅ Mid` (`Zz = R ⊗ S'`): the rotation by `S ⊗ R'` followed by the rotation by `Zz ⊗ S` (the braiding
  `b_{Zz⊗S,R'}` of `P_{R,S}`) is the rotation by `S` alone. **G:** split the first rotation by `Ξ⁻¹_{Zz,S,R'}` into the rotations by `S` and
  by `R'`, and cancel the rotation by `R'` against the rotation by `Zz ⊗ S` with `ν_{R',Zz⊗S}`.
* `Θ_R : P_{S,R} ⊙ b_{S'⊗S,W} ≅ Mid` (`W = R' ⊗ R`): after the associativity steps R0, R1 of `cyclicShiftBraidR`, the rotation by `S ⊗ W`
  (the braiding `b_{S⊗W,S'}` of `P_{S,R}`) followed by the rotation by `S' ⊗ S` is the rotation by `S`. **G″:** split the second rotation
  by `Ξ⁻¹_{W,S',S}` into the rotations by `S'` and by `S`, cancel the rotation by `S ⊗ W` against the rotation by `S'` with `ν_{S⊗W,S'}`,
  and finish with the associativity steps R3, R8.

Both statements are equations between composites of constraint cells of a symmetric monoidal bicategory with the same source and
target. Twist count (the degree model: 2-cells in `ℤ`, `ν_{A,M} = ⟨deg A, deg M⟩` for a symmetric bilinear form, every other cell `0`):
G: `(R',Zz) = −(S,R') + (R',Zz) + (R',S)`; G″: `(W,S') = −(S',S) + (S,S') + (W,S')`. Each needs the SYMMETRY axiom once (`(S,R')` against
`(R',S)`; `(S',S)` against `(S,S')`), so the binder is `[SymmetricMonoidalBicategoryWeak B]`: over a merely sylleptic `B` the two sides
differ by that twist.

**Proofs.** Each brick is the whiskering of a CORE on three free objects, proved in the part modules `Weak.CyclicShiftBraidXiForm.*` (G3 hands
BN and GR under the text protocol, 2026-12-02): G from `cyclicShiftBraidL_core_eq_xi_syllepsis S R' (R ⊗ S')` (parts `LHexFrames`,
`LSlideZigzag`, `LCoreBreen`, `LCoreXi`), G″ from `cyclicShiftBraidR_core_eq_xi_syllepsis S (R' ⊗ R) S'` (parts `RNuSplit`, `RBreenRoute`,
`RCore`). Each core uses Stay's Breen axiom once, one sylleptic axiom in counit form once (against `R` for G, against `S` for G″) and the
symmetry axiom once; this module only whiskers the cores (unfolding, the interchange law, `bicategory`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Brick G** (DAG node `lem_cyclic_shift_braid_halves_xi_form`, part L): the left half `Θ_L = cyclicShiftBraidL R R' S S'` of the
cyclic-shift compatibility cell is the composite of: the unit of `a` inserting `a_{S,R',Zz} ⊙ a•_{S,R',Zz}` (`Zz = R ⊗ S'`); the inverse
three-block cell `Ξ⁻¹_{Zz,S,R'} : a•_{S,R',Zz} ⊙ b_{S⊗R',Zz} ⊙ a•_{Zz,S,R'} ≅ b_{S,R'⊗Zz} ⊙ a_{R',Zz,S} ⊙ b_{R',Zz⊗S}`; the syllepsis
`ν_{R',Zz⊗S} : b_{R',Zz⊗S} ⊙ b_{Zz⊗S,R'} ≅ 𝟙`; the inverse unit of `a` cancelling `a_{R',Zz,S} ⊙ a•_{R',Zz,S}`. The tail
`(a•_{R',R,S'} ⊗ S) ⊙ a_{R'⊗R,S',S}` of `P_{R,S}` and `Mid` is inert.

Proof. Write `T = R'`. The tail is whiskered on the right throughout and the outer unit `η^a_{S,T,Zz}` is common to both sides (L1 is that unit
followed by `a_{S,T,Zz} ◁ S_{S,T|Zz}`), so `Θ_L` is `a_{S,T,Zz} ◁ (core ▷ tail)` after the unit, for the composite `cyclicShiftBraidLCore S T Zz` of
the remaining steps of `Θ_L` (first `have`: unfolding and `bicategory`), and the right side is the same whiskering of
`cyclicShiftXiSyllepsisLCore S T Zz = Ξ⁻¹_{Zz,S,T} ; ν_{T,Zz⊗S} ; (η^a_{T,Zz,S})⁻¹` (last step: unfolding and `bicategory`). The two cores are
equal by `cyclicShiftBraidL_core_eq_xi_syllepsis S T Zz` (`Weak.CyclicShiftBraidXiForm.LCoreXi`), a statement on three free objects between
`a•_{S,T,Zz} ⊙ b_{S⊗T,Zz} ⊙ a•_{Zz,S,T} ⊙ b_{Zz⊗S,T} ⊙ a•_{T,Zz,S}` and `b_{S,T⊗Zz}`: both equal the middle form
`S_{Zz,S|T}` ; `b_{(b_{S,T},U_{Zz})}⁻¹` ; `S'_1(T,S,Zz)` ; `R_1(S,T,Zz)⁻¹` ; `ν_{T,Zz} ⊗ S`.
(a) The `Θ_L` side (`cyclicShiftBraidLCore_hom_eq_mid`, part `LCoreBreen`): L4, L5 are the forward slide `b_{(U_S,b_{T,Zz})}` followed by
`ν_{T,Zz} ⊗ S` (`braidNat_inv_whiskerLeft_syllepsis_eq`, part `LSlideZigzag`; the same syllepsis on both sides); the second-slot slide is Stay's
Breen axiom in the landed form `braidNat_snd_eq_viaBreen S T Zz` (`Weak.SyllepsisYangBaxterMirror`), whose `R_1(S,Zz,T)` cancels L3 and whose
`S''_1(S,T,Zz)⁻¹` cancels L1, L2 re-cut by `hexS_hexSVarFirst_eq_hexS_hexSVarLast S T Zz` (part `LHexFrames`).
(b) The `Ξ`–`ν` side (`cyclicShiftXiSyllepsisLCore_hom_eq_mid`, part `LCoreXi`): the sylleptic axiom in counit form
`syllepsis_hexR_counit_form T Zz S` (`Weak.SyllepsisCounitForms`) splits `ν_{T,Zz⊗S}` into `R_{T|Zz,S}`, `S_{Zz,S|T}` and the strands
`Zz ⊗ ν_{T,S}`, `(η^a_{Zz,T,S})⁻¹`, `ν_{T,Zz} ⊗ S`; the factor (x1)⁻¹ `= R_1(S,T,Zz)⁻¹` of `Ξ⁻¹` passes the opened ν-part by one interchange and
(x2)⁻¹ `= R_1(T,Zz,S)⁻¹` cancels the `R_{T|Zz,S}` (`hexRVar₁_hom_eq_counit_unit`); (x5)⁻¹ `= (Zz ⊗ ν_{S,T})⁻¹` and `(ε^a_{Zz,T,S})⁻¹` cancel
against the strands `Zz ⊗ ν_{T,S}`, `(η^a_{Zz,T,S})⁻¹` around `S_{Zz,S|T}` — Stay's symmetry axiom, its only use, in the form
`syllepsis_symmetry_assoc_zigzag_whisker Zz S T` (part `LSlideZigzag`: `syllepsis_symmetry_counit_form` and the triangle identity
`assocEquiv_right_triangle_inv` of `a`). -/
theorem cyclicShiftBraidL_eq_xi_syllepsis (R R' S S' : B) :
    cyclicShiftBraidL R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (assocUnit S R' (R ⊗ S'))
          (braid (S ⊗ R') (R ⊗ S') ≫ cyclicShift R R' S S') ≪⊗≫
        whiskerLeftIso (assoc S R' (R ⊗ S'))
          (whiskerRightIso (threeBlockXiIso (R ⊗ S') S R').symm
            (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
              assoc (R' ⊗ R) S' S)) ≪⊗≫
        whiskerLeftIso (assoc S R' (R ⊗ S') ≫ braid S (R' ⊗ (R ⊗ S')) ≫ assoc R' (R ⊗ S') S)
          (whiskerRightIso (syllepsis R' ((R ⊗ S') ⊗ S))
            (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
        whiskerLeftIso (assoc S R' (R ⊗ S') ≫ braid S (R' ⊗ (R ⊗ S')))
          (whiskerRightIso (assocUnit R' (R ⊗ S') S).symm
            ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
        Iso.refl _ := by
  have h1 : cyclicShiftBraidL R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (assocUnit S R' (R ⊗ S')) (braid (S ⊗ R') (R ⊗ S') ≫ cyclicShift R R' S S') ≪⊗≫
        whiskerLeftIso (assoc S R' (R ⊗ S'))
          (whiskerRightIso (cyclicShiftBraidLCore S R' (R ⊗ S')) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
        Iso.refl _ := by
    ext
    simp only [cyclicShiftBraidL, cyclicShiftBraidLCore, hexSVarFirst, hexRVar₁, varSrcFirst, varSrcLast, bicategoricalIsoComp,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  rw [h1, cyclicShiftBraidL_core_eq_xi_syllepsis]
  ext
  simp only [cyclicShiftXiSyllepsisLCore, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- **Brick G″** (DAG node `lem_cyclic_shift_braid_halves_xi_form`, part R): the right half `Θ_R = cyclicShiftBraidR R R' S S'` of the
cyclic-shift compatibility cell is the composite of: its own associativity steps R0 (`cyclicShiftPentR0⁻¹`) and R1
(`b_{(a_{S,R',R},U_{S'})}⁻¹`); the inverse counit of `a` inserting `a•_{W,S',S} ⊙ a_{W,S',S}` (`W = R' ⊗ R`); the inverse three-block cell
`Ξ⁻¹_{W,S',S} : a•_{S',S,W} ⊙ b_{S'⊗S,W} ⊙ a•_{W,S',S} ≅ b_{S',S⊗W} ⊙ a_{S,W,S'} ⊙ b_{S,W⊗S'}`; the syllepsis
`ν_{S⊗W,S'} : b_{S⊗W,S'} ⊙ b_{S',S⊗W} ≅ 𝟙`; its own associativity steps R3 (`cyclicShiftPentR3`) and R8 (`b_{(U_S,a•_{R',R,S'})}`).

Proof. Write `A = S`, `C = W = R' ⊗ R`, `D = S'`. R0, R1 begin both sides and R8 ends both; R3 acts on the letters in front of
`a_{A,C,D}` and passes the steps R4–R7 of `Θ_R` by one use of the interchange law (`whisker_exchange` with
`cyclicShiftBraidRCoreTail A C D`, the composite of R4–R7 at three free objects). What remains between R1 and R3 is the core
`cyclicShiftBraidR_core_eq_xi_syllepsis A C D` (`Weak.CyclicShiftBraidXiForm.RCore`), between `b_{A⊗C,D} ⊙ a•_{D,A,C} ⊙ b_{D⊗A,C}` and
`a_{A,C,D} ⊙ b_{A,C⊗D} ⊙ a_{C,D,A}`: `R2 ; (a_{A,C,D} ◁ (R4 ; R5 ; R6 ; R7)) = (ε^a_{C,D,A})⁻¹ ; Ξ⁻¹_{C,D,A} ; ν_{A⊗C,D}`, proved there from the
right side to the left. (i) ν-split: the last cells `(ε^a_{A,C,D})⁻¹`, (x1)⁻¹ `= R_1(D,A,C)⁻¹` of `Ξ⁻¹` and `ν_{A⊗C,D}` are `S'_1(A,C,D)` — which is
R2 — followed by the strands `ν_{A,D} ⊗ C`, `ε^a_{A,D,C}`, `A ⊗ ν_{C,D}`: `syllepsis_hexS_counit_form_varFirst A C D` (part `RNuSplit`; the
sylleptic axiom in counit form `syllepsis_hexS_counit_form A C D` of `Weak.SyllepsisCounitForms` with two zigzags of `a`). (ii) Symmetry: the kill
`ν_{A,D} ⊗ C` passes (x3)⁻¹, (x2)⁻¹ by the interchange law and meets (x5)⁻¹ `= (C ⊗ ν_{D,A})⁻¹` and (x4)⁻¹ `= b_{(b_{D,A},U_C)}⁻¹`: insert, slide,
kill is the single slide `b_{(b_{A,D},U_C)}` — the landed `triangleSlide_right_mirror C A D`
(`Weak.CyclicShiftMirrorSyllepsisMate.Region5t`), where Stay's symmetry axiom is used; its only use. (iii) Zigzag: `ε^a_{A,D,C}` passes (x3)⁻¹,
(x2)⁻¹ and cancels `η^a_{A,D,C}` of `Ξ⁻¹` by the right triangle identity of `a` (`assocUnit_assocCounit_right`), leaving `S''_1(A,D,C)` from
(x3)⁻¹. (iv) Breen: the cells now between R2 and `A ⊗ ν_{C,D}` — `(ε^a_{C,D,A})⁻¹`, `b_{(b_{A,D},U_C)}`, `S''_1(A,D,C)`, (x2)⁻¹ `= R_1(A,C,D)⁻¹` —
are `S_1(D,A,C)`, `R_1(A,D,C)⁻¹`, `b_{(U_A,b_{D,C})}⁻¹`, that is R4, R5 with its two cancellations and R6, by Stay's Breen axiom at `(A, D, C)` in
the form `breen_sndRoute_eq_fstSlide A D C` (part `RBreenRoute`: the field `breen A D C` with two inverse pairs cancelled); `A ⊗ ν_{C,D}` is R7.
In this module: the `calc` regroups `Θ_R` around the core (unfolding and `bicategory`), exchanges R3 with the core's tail, applies the core
and regroups the result into the stated chain. -/
theorem cyclicShiftBraidR_eq_xi_syllepsis (R R' S S' : B) :
    cyclicShiftBraidR R R' S S' =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ braid ((S ⊗ R') ⊗ R) S')
          (whiskerRightIso (cyclicShiftPentR0 R R' S S').symm (braid (S' ⊗ S) (R' ⊗ R))) ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ R') R S')
          (whiskerRightIso (braidNat (assoc S R' R) (𝟙 S')).symm
            (assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R))) ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ braid (S ⊗ (R' ⊗ R)) S' ≫
            assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R))
          (assocCounit (R' ⊗ R) S' S).symm ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ braid (S ⊗ (R' ⊗ R)) S')
          (whiskerRightIso (threeBlockXiIso (R' ⊗ R) S' S).symm (assoc (R' ⊗ R) S' S)) ≪⊗≫
        whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S'))
          (whiskerRightIso (syllepsis (S ⊗ (R' ⊗ R)) S')
            (assoc S (R' ⊗ R) S' ≫ braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
        whiskerRightIso (cyclicShiftPentR3 R R' S S')
          (braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        whiskerLeftIso (assoc S R' (R ⊗ S'))
          (whiskerRightIso (braidNat (𝟙 S) (assocInv R' R S')) (assoc (R' ⊗ R) S' S)) ≪⊗≫
        Iso.refl _ := by
  have core := cyclicShiftBraidR_core_eq_xi_syllepsis S (R' ⊗ R) S'
  have ex := whisker_exchange (cyclicShiftPentR3 R R' S S').hom (cyclicShiftBraidRCoreTail S (R' ⊗ R) S').hom
  ext
  calc _ = 𝟙 (cyclicShift S S' R R' ≫ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
          (assocInv (S ⊗ R') R S' ≫ braid ((S ⊗ R') ⊗ R) S') ◁ ((cyclicShiftPentR0 R R' S S').inv ▷ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
          assocInv (S ⊗ R') R S' ◁ ((braidNat (assoc S R' R) (𝟙 S')).inv ▷ (assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R))) ⊗≫
          (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S')) ◁ ((hexSVarFirst S (R' ⊗ R) S').hom ▷ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
          ((cyclicShiftPentR3 R R' S S').hom ▷ (hexSTgt S (R' ⊗ R) S' ≫ braid (S' ⊗ S) (R' ⊗ R)) ≫
          (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S')) ◁ (cyclicShiftBraidRCoreTail S (R' ⊗ R) S').hom) ⊗≫
          assoc S R' (R ⊗ S') ◁ ((braidNat (𝟙 S) (assocInv R' R S')).hom ▷ assoc (R' ⊗ R) S' S) ⊗≫
          𝟙 (cyclicShiftMid R R' S S') := by
          simp only [cyclicShiftBraidR, cyclicShiftBraidRCoreTail, cyclicShiftHexR4, hexSVarFirst, bicategoricalIsoComp, Iso.trans_hom,
            Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
    _ = 𝟙 (cyclicShift S S' R R' ≫ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
          (assocInv (S ⊗ R') R S' ≫ braid ((S ⊗ R') ⊗ R) S') ◁ ((cyclicShiftPentR0 R R' S S').inv ▷ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
          assocInv (S ⊗ R') R S' ◁ ((braidNat (assoc S R' R) (𝟙 S')).inv ▷ (assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R))) ⊗≫
          (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S')) ◁ ((hexSVarFirst S (R' ⊗ R) S').hom ▷ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
          ((assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S') ◁ (cyclicShiftBraidRCoreTail S (R' ⊗ R) S').hom ≫
          (cyclicShiftPentR3 R R' S S').hom ▷ (braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S)) ⊗≫
          assoc S R' (R ⊗ S') ◁ ((braidNat (𝟙 S) (assocInv R' R S')).hom ▷ assoc (R' ⊗ R) S' S) ⊗≫
          𝟙 (cyclicShiftMid R R' S S') := by
          rw [← ex]
    _ = 𝟙 (cyclicShift S S' R R' ≫ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
          (assocInv (S ⊗ R') R S' ≫ braid ((S ⊗ R') ⊗ R) S') ◁ ((cyclicShiftPentR0 R R' S S').inv ▷ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
          assocInv (S ⊗ R') R S' ◁ ((braidNat (assoc S R' R) (𝟙 S')).inv ▷ (assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R))) ⊗≫
          (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S')) ◁ (𝟙 (braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
      (hexSVarFirst S (R' ⊗ R) S').hom ▷ braid (S' ⊗ S) (R' ⊗ R) ⊗≫
      assoc S (R' ⊗ R) S' ◁ (cyclicShiftBraidRCoreTail S (R' ⊗ R) S').hom ⊗≫
      𝟙 (assoc S (R' ⊗ R) S' ≫ braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S)) ⊗≫
          (cyclicShiftPentR3 R R' S S').hom ▷ (braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S) ⊗≫
          assoc S R' (R ⊗ S') ◁ ((braidNat (𝟙 S) (assocInv R' R S')).hom ▷ assoc (R' ⊗ R) S' S) ⊗≫
          𝟙 (cyclicShiftMid R R' S S') := by
          bicategory
    _ = 𝟙 (cyclicShift S S' R R' ≫ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
          (assocInv (S ⊗ R') R S' ≫ braid ((S ⊗ R') ⊗ R) S') ◁ ((cyclicShiftPentR0 R R' S S').inv ▷ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
          assocInv (S ⊗ R') R S' ◁ ((braidNat (assoc S R' R) (𝟙 S')).inv ▷ (assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R))) ⊗≫
          (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S')) ◁ (𝟙 (braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R)) ⊗≫
      (braid (S ⊗ (R' ⊗ R)) S' ≫ assocInv S' S (R' ⊗ R) ≫ braid (S' ⊗ S) (R' ⊗ R)) ◁ (assocCounit (R' ⊗ R) S' S).inv ⊗≫
      braid (S ⊗ (R' ⊗ R)) S' ◁ ((threeBlockXiIso (R' ⊗ R) S' S).inv ▷ assoc (R' ⊗ R) S' S) ⊗≫
      (syllepsis (S ⊗ (R' ⊗ R)) S').hom ▷ (assoc S (R' ⊗ R) S' ≫ braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S) ⊗≫
      𝟙 (assoc S (R' ⊗ R) S' ≫ braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S)) ⊗≫
          (cyclicShiftPentR3 R R' S S').hom ▷ (braid S ((R' ⊗ R) ⊗ S') ≫ assoc (R' ⊗ R) S' S) ⊗≫
          assoc S R' (R ⊗ S') ◁ ((braidNat (𝟙 S) (assocInv R' R S')).hom ▷ assoc (R' ⊗ R) S' S) ⊗≫
          𝟙 (cyclicShiftMid R R' S S') := by
          rw [core]
    _ = _ := by
          simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory

end BraidedMonoidalBicategory

end Cattrace
