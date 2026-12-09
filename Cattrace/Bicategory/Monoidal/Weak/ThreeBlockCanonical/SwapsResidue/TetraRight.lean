import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.CoreTransport
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.Front
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.Back
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.SwapsResidue.TetraRight.XiCoreAssoc

/-!
# The residue (Σ): the right tetrahedron T2

DAG node `lem_three_block_swaps_residue_tetra_right` (region S4 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`; plan `lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3, §8, §9, G2 hand sg, 2026-12-02). Source:
Campbell–Ponto, proof of Proposition 6.11, Figure 6.14 (`literature/iterated_traces-src/iterated_traces.tex` l. 1111).
Letters and cells as in `SwapsResidue.Halves`, `SwapsResidue.Links`, `SwapsResidue.LinksRight`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section Glue

variable {C : Type u} [Category.{v} C]

/-- The gluing of the regions of a tetrahedron (isomorphisms in a category; here a hom-category of `B`): two composites
`F ≪≫ R ≪≫ Bk` through a core `R` agree as soon as the cores are carried into a frame (`hT`, `hB`), the fronts and the backs agree in the
frame (`hF`, `hBk`) and the framed routes agree (`hL`). -/
theorem tetra_core_glue {s vT vT' vB vB' m t fs fT fT' fB fB' ft : C} (F₁ : s ≅ vT) (R₁ : vT ≅ vT') (B₁ : vT' ≅ t) (F₂ : s ≅ vB)
    (R₂ : vB ≅ vB') (B₂ : vB' ≅ m) (K : m ≅ t) (Gs : vT ≅ fT) (Gt : vT' ≅ fT') (Hs : vB ≅ fB) (Ht : vB' ≅ fB') (a₁ : fs ≅ fT)
    (c₁ : fT ≅ fT') (b₁ : fT' ≅ ft) (a₂ : fs ≅ fB) (c₂ : fB ≅ fB') (b₂ : fB' ≅ ft) (hT : R₁ ≪≫ Gt = Gs ≪≫ c₁)
    (hB : R₂ ≪≫ Ht = Hs ≪≫ c₂) (hF : F₁ ≪≫ Gs ≪≫ a₁.symm = F₂ ≪≫ Hs ≪≫ a₂.symm)
    (hBk : b₁.symm ≪≫ Gt.symm ≪≫ B₁ = b₂.symm ≪≫ Ht.symm ≪≫ B₂ ≪≫ K) (hL : a₁ ≪≫ c₁ ≪≫ b₁ = a₂ ≪≫ c₂ ≪≫ b₂) :
    F₁ ≪≫ R₁ ≪≫ B₁ = (F₂ ≪≫ R₂ ≪≫ B₂) ≪≫ K := by
  have e1 := congrArg Iso.hom hT
  have e2 := congrArg Iso.hom hB
  have e3 := congrArg Iso.hom hF
  have e4 := congrArg Iso.hom hBk
  have e5 := congrArg Iso.hom hL
  simp only [Iso.trans_hom, Iso.symm_hom] at e1 e2 e3 e4 e5
  ext
  simp only [Iso.trans_hom]
  calc F₁.hom ≫ R₁.hom ≫ B₁.hom = F₁.hom ≫ (R₁.hom ≫ Gt.hom) ≫ Gt.inv ≫ B₁.hom := by simp
    _ = F₁.hom ≫ (Gs.hom ≫ c₁.hom) ≫ Gt.inv ≫ B₁.hom := by rw [e1]
    _ = (F₁.hom ≫ Gs.hom ≫ a₁.inv) ≫ (a₁.hom ≫ c₁.hom ≫ b₁.hom) ≫ (b₁.inv ≫ Gt.inv ≫ B₁.hom) := by simp
    _ = (F₂.hom ≫ Hs.hom ≫ a₂.inv) ≫ (a₂.hom ≫ c₂.hom ≫ b₂.hom) ≫ (b₂.inv ≫ Ht.inv ≫ B₂.hom ≫ K.hom) := by rw [e3, e5, e4]
    _ = F₂.hom ≫ (Hs.hom ≫ c₂.hom) ≫ Ht.inv ≫ B₂.hom ≫ K.hom := by simp
    _ = F₂.hom ≫ (R₂.hom ≫ Ht.hom) ≫ Ht.inv ≫ B₂.hom ≫ K.hom := by rw [e2]
    _ = (F₂.hom ≫ R₂.hom ≫ B₂.hom) ≫ K.hom := by simp

end Glue

variable (X X' Y Y' Z Z' : B)

/-- **T2, the right tetrahedron of (Σ)** (DAG node `lem_three_block_swaps_residue_tetra_right`): the two 2-cells
`P[3] ≫ threeBlockSrcA Ex Ey Ez ⇒ swapsResidueMidTop` agree — `Ξ_A(Ex,Ey,Ez)` followed by the right half of the top swap cell, and the
right half of the second bottom swap cell (whiskered by the swap word `b_{Ez,Ex⊗Ey} ⊙ a`) followed by the right link `K2`. In the rotation
reading (positions `0…5` of the word `Y Z' Z X' X Y'`): both are `ρ[0;5] ρ[5;2] ρ[1;2] ⇒ ρ[0;3]`.

Proof (in words; the plan — its cut into named regions is the first deliverable of the owner). (1) Rewrite the two `Θ_R` by brick G″
(`cyclicShiftBraidR_eq_xi_syllepsis`, at `(X, X', W, Y')` inside `swapTopBlockR` and at `(U, Z', Y, Y')`, `U = (Z ⊗ X') ⊗ X`, inside
`swapBotBlockR Z Z' X X' Y Y'`): each is R0, R1, the inverse counit of `a`, `Ξ⁻¹` at its triple (`Ξ⁻¹_{Ex,Y',W}`, resp. `Ξ⁻¹_{Z'⊗U,Y',Y}`), `ν` at
its pair (`ν_{W⊗Ex,Y'}`, resp. `ν_{Y⊗(Z'⊗U),Y'}`), R3, R8. (2) The two `ν`'s: carry them to one bracketing of the five strands
`Y Z' Z X' X` by `syllepsis_naturality` (the pseudonaturality cells of `b` at the rebracketings are the middle factor of
`cyclicShiftThreeFirstIso Y Y' Z Z' X X'`, `cyclicShiftThreeFirstIso_hom_factor`, and the two R1); they are then the same cell on the same two
braidings and, by `whisker_exchange`, leave the equation. (3) Slot transports: `Ξ_{Ex,Y',W}` to `Ξ_{Ex,Y',Y⊗Ez}` along `a_{Y,Z',Z}`,
`Ξ_{Z'⊗U,Y',Y}` to `Ξ_{Ez⊗Ex,Y',Y}` along `ψ` (the pseudonaturality cell of `b` at `(U_{Ey}, ψ)` is the first factor of
`swapBotBlockR Z Z' X X' Y Y'`), and the `Ξ_{X'⊗Bx,Y,Ez}` of `K2` to `Ξ_{Ex⊗Y',Y,Ez}` along `a•_{X',X,Y'}` (the pseudonaturality cell of `b` at
`(U_W, a•_{X',X,Y'})` is R8 of the top `Θ_R`): `threeBlockXi_naturality` with identities in the other slots. (4) What remains of the
`Ξ`'s is `threeBlockXi_assoc Y' Y Ez Ex` (brick TΞ, `(A, B, C, D) = (Y', Y, Ez, Ex)`), with `K2`'s cell in the place of `Ξ_{D⊗A,B,C}`.
(5) THE ASSOCIATOR RESIDUE. Unlike T1, the associator cells at hand do not cancel one for one: on the left the First-iso of `P[3]`
(`rebracketPre`, `rebracketPostA ≪≫ rebracketPostB` at `(Y', Y, Z', Z, X', X)`), R0 and R3 of the top `Θ_R`, the units and counits of
`swapTopBlock`; on the right R0, R3 of the second bottom `Θ_R` and the associator cells of `K2` (`rebracketPostA ≪≫ rebracketPostB` at
`(Z', Z, X', X, Y', Y)` and at `(X', X, Y', Y, Z', Z)`, `swapsResidueLinkRightMid`, `…Front`, `…TailShift`); against them the four pentagon
cells of the brick. After (1)–(4) the equation is an identity between composites of pentagon cells, naturality cells of `a` and
units/counits of `a` on the six strands — the three First-isos against each other (the First-form cocycle of
`lem_cyclic_shift_three_first_cocycle`). It is to be cut into associahedron faces (`associahedron`, `pentagonInvPair_associahedron`) with
the landed normal forms `rebracketPostA_hom_normal`, `rebracketPostB_hom_normal` and the face rows of
`lem_three_block_openings_residue_tail_pentagon`. The abstract form of steps (2)–(4) is `p1_T2` of
`lean/.sandbox/G2/swaps_residue_sg/probe/P1.lean`.

Proof as carried out (region split of G2 hand t2; parts under `SwapsResidue/TetraRight/`). Both sides are cut at the `Ξ`–`ν` core of
their `Θ_R` (`cyclicShiftBraidR_eq_core`: brick G″ with its core `cyclicShiftXiSyllepsisRCore` named): front, core, back
(`swapsResidue_tetra_right_top_core`, `swapsResidue_tetra_right_bot_core`). In ONE frame (`TetraRight/Frames`: the four-letter square
`xiCoreAssocTop = xiCoreAssocBot` at `(A, B, C, D) = (Y', Y, Ez, Ex)` whiskered by `ω₀`, `ω₁`): the two cores are the cores of the two
routes of the square (`tetraRight_top_core_transport`, `tetraRight_bot_core_transport`: the modification axiom of the core, steps (3)
for the two `Ξ⁻¹` and (2)); the two routes agree (`threeBlockXi_assoc_coreR`: brick TΞ, the modification axiom of `ν` and two triangle
identities of `a`, steps (2) and (4)); the fronts agree (`tetraRight_front`) and the backs with the link `K2` agree (`tetraRight_back`) —
the two halves of the associator residue of step (5), the transport of `K2`'s `Ξ` (step (3)) being part of the back. The regions are
glued by `tetra_core_glue` (isomorphism algebra). -/
theorem swapsResidue_tetra_right :
    whiskerLeftIso (cyclicShiftThree Y Y' Z Z' X X') (threeBlockXiIsoA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪≫ swapTopBlockR X X' Y Y' Z Z' =
      Iso.refl (cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerRightIso (swapBotBlockR Z Z' X X' Y Y') (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        swapsResidueLinkRight X X' Y Y' Z Z' := by
  have hR : (Iso.refl (cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerRightIso (swapBotBlockR Z Z' X X' Y Y') (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        swapsResidueLinkRight X X' Y Y' Z Z') =
      (Iso.refl (cyclicShiftThree Y Y' Z Z' X X' ≫ threeBlockSrcA (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)) ≪⊗≫
        whiskerRightIso (swapBotBlockR Z Z' X X' Y Y') (stbs_botWord (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪≫
        swapsResidueLinkRight X X' Y Y' Z Z' := by
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom]
    bicategory
  have hL : whiskerLeftIso (tetraRightFrameSrc X X' Y Y' Z Z') (whiskerRightIso (xiCoreAssocTopFront Y' Y (Z' ⊗ Z) (X' ⊗ X)) (tetraRightFrameTgt X X' Y Y' Z Z')) ≪≫
        whiskerLeftIso (tetraRightFrameSrc X X' Y Y' Z Z') (whiskerRightIso (whiskerRightIso (cyclicShiftXiSyllepsisRCore (Y ⊗ (Z' ⊗ Z)) (X' ⊗ X) Y') (xiCoreAssocTopTail Y' Y (Z' ⊗ Z) (X' ⊗ X))) (tetraRightFrameTgt X X' Y Y' Z Z')) ≪≫
        whiskerLeftIso (tetraRightFrameSrc X X' Y Y' Z Z') (whiskerRightIso (xiCoreAssocTopBack Y' Y (Z' ⊗ Z) (X' ⊗ X)) (tetraRightFrameTgt X X' Y Y' Z Z')) =
      whiskerLeftIso (tetraRightFrameSrc X X' Y Y' Z Z') (whiskerRightIso (xiCoreAssocBotFront Y' Y (Z' ⊗ Z) (X' ⊗ X)) (tetraRightFrameTgt X X' Y Y' Z Z')) ≪≫
        whiskerLeftIso (tetraRightFrameSrc X X' Y Y' Z Z') (whiskerRightIso (whiskerLeftIso (assoc Y (Z' ⊗ Z) (X' ⊗ X) ⊗ₘ 𝟙 Y') (whiskerRightIso (cyclicShiftXiSyllepsisRCore Y ((Z' ⊗ Z) ⊗ (X' ⊗ X)) Y') (xiCoreAssocBotTail Y' Y (Z' ⊗ Z) (X' ⊗ X)))) (tetraRightFrameTgt X X' Y Y' Z Z')) ≪≫
        whiskerLeftIso (tetraRightFrameSrc X X' Y Y' Z Z') (whiskerRightIso (xiCoreAssocBotBack Y' Y (Z' ⊗ Z) (X' ⊗ X)) (tetraRightFrameTgt X X' Y Y' Z Z')) := by
    have h := congrArg Iso.hom (congrArg (fun e => whiskerLeftIso (tetraRightFrameSrc X X' Y Y' Z Z') (whiskerRightIso (e) (tetraRightFrameTgt X X' Y Y' Z Z'))) (threeBlockXi_assoc_coreR Y' Y (Z' ⊗ Z) (X' ⊗ X)))
    ext
    simp only [xiCoreAssocTop, xiCoreAssocBot, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
      comp_whiskerRight] at h ⊢
    exact h
  rw [hR, swapsResidue_tetra_right_top_core, swapsResidue_tetra_right_bot_core]
  exact tetra_core_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tetraRight_top_core_transport X X' Y Y' Z Z')
    (tetraRight_bot_core_transport X X' Y Y' Z Z') (tetraRight_front X X' Y Y' Z Z') (tetraRight_back X X' Y Y' Z Z') hL

end Cattrace.BraidedMonoidalBicategory
