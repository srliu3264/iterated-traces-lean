import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells

/-!
# The swap `σ` and the intrinsic top swap `T^{top}` in `hom` form

Step S1 of the two transports `lem_three_block_swaps_transport_bot` / `lem_three_block_swaps_transport_top` (G4; design
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.4 §3; registry `BRICKS.md` "G4 (TT)"): the `≪⊗≫`-glued isos
`sigmaLower` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`, with its cells `s1`, `s2`, `s4`), `swapTopBlock`,
`unitSwapTopPre`, `unitSwapTopSuf` and `stbs_swapTopIntrinsic` (`Weak/ThreeBlockCanonical/CompatCells`) written as
`⊗≫`-chains of their whiskered cells (G2's recipe: `simp only [X, bicategoricalIsoComp, …]; bicategory`), so that the
sorting proofs can `rw` with them. The cells `s1`, `s2`, `cyclicShiftBraid`, `s4`, `stbs_tgtNat`, `swapTopBlock`,
`cyclicShiftThreeFirstIso`, `unitSwapTopPre/Suf` stay named. Source: the agent's bookkeeping for Campbell–Ponto, proof of
Proposition 6.11 (`iterated_traces.tex` l. 1111); no mathematics beyond the definitions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Sigma

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

/-- (s1) in `hom` form: `braidUnitLunitInvIso⁻¹` before `C'_S ⊗ C'_R`, then `b_{(C'_R,C'_S)}⁻¹` after `L•_I`. -/
theorem s1_hom :
    (s1 dR dS).hom =
      braidUnitLunitInvIso.inv ▷ (dS.coev ⊗ₘ dR.coev) ≫ (α_ _ _ _).hom ≫
        lunitInv (unitObj B) ◁ (braidNat dR.coev dS.coev).inv := by
  simp only [s1, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- (s2) in `hom` form: `b_{(M ⊗ 1, N ⊗ 1')}⁻¹`. -/
theorem s2_hom :
    (s2 dR dS M N).hom = (braidNat (M ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dS.dual)).inv :=
  rfl

/-- (s4) in `hom` form: `b_{(E'_S,E'_R)}⁻¹` before `L_I`, then `braidUnitLunitIso` after `E'_S ⊗ E'_R`. -/
theorem s4_hom :
    (s4 dR dS).hom =
      (α_ _ _ _).inv ≫ (braidNat dS.ev dR.ev).inv ▷ lunit (unitObj B) ≫ (α_ _ _ _).hom ≫
        (dS.ev ⊗ₘ dR.ev) ◁ braidUnitLunitIso.hom := by
  simp only [s4, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- `sigmaLower` in `hom` form: `s1`, `s2`, `Θ_{R,S} = cyclicShiftBraid R R' S S'`, `s4`, each whiskered into its place. -/
theorem sigmaLower_hom :
    (sigmaLower dR dS M N).hom =
      𝟙 _ ⊗≫
        (s1 dR dS).hom ▷
          (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫
            (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁
          ((s2 dR dS M N).hom ▷ (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁
          ((cyclicShiftBraid R dR.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))) ⊗≫
        lunitInv (unitObj B) ◁ (dR.coev ⊗ₘ dS.coev) ◁ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ◁
          cyclicShift S dS.dual R dR.dual ◁ (s4 dR dS).hom ⊗≫ 𝟙 _ := by
  simp only [sigmaLower, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Sigma

end Cattrace.ShadowDatum

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section SwapBlock

variable (X X' Y Y' Z Z' : B)

/-- `swapTopBlock` in `hom` form: the counit of `a` at the blocks, `braidNat⁻¹` at `a•_{Y⊗Z',Z,X'}`, `Θ_{X,(Y⊗Z')⊗Z}`,
`braidNat⁻¹` at the rebracketing `rebr`, the unit of `a` at the evaluation blocks, `cyclicShiftThreeFirstIso Y Y' Z Z' X X'`,
the counit of `a` inverted, each whiskered into its place. -/
theorem swapTopBlock_hom :
    (swapTopBlock X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫
        (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ braid ((Y ⊗ Z') ⊗ (Z ⊗ X')) (X ⊗ Y')) ◁
          ((assocCounit (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X')).hom ▷ cyclicShiftThree X X' Y Y' Z Z') ⊗≫
        assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ◁
          ((braidNat (assocInv (Y ⊗ Z') Z X') (𝟙 (X ⊗ Y'))).inv ▷
            (cyclicShift X X' ((Y ⊗ Z') ⊗ Z) Y' ≫
              (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)))) ⊗≫
        (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y'))) ◁
          ((cyclicShiftBraid X X' ((Y ⊗ Z') ⊗ Z) Y').hom ▷
            (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z))) ⊗≫
        (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫
            cyclicShift ((Y ⊗ Z') ⊗ Z) Y' X X') ◁
          (braidNat (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) (𝟙 (X' ⊗ X))).inv ⊗≫
        (assocInv (Y ⊗ Z') (Z ⊗ X') (X ⊗ Y') ≫ (assocInv (Y ⊗ Z') Z X' ⊗ₘ 𝟙 (X ⊗ Y')) ≫
            cyclicShift ((Y ⊗ Z') ⊗ Z) Y' X X' ≫
            ((assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ⊗ₘ 𝟙 (X' ⊗ X))) ◁
          ((assocUnit (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X)).hom ▷ braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X)) ⊗≫
        (cyclicShiftThreeFirstIso Y Y' Z Z' X X').hom ▷
          (assocInv (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X) ≫ braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X)) ⊗≫
        (cyclicShiftThree Y Y' Z Z' X X' ≫ assocInv (Y' ⊗ Y) (Z' ⊗ Z) (X' ⊗ X) ≫
            braid ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) (X' ⊗ X)) ◁
          (assocCounit (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)).inv ⊗≫ 𝟙 _ := by
  simp only [swapTopBlock, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

end SwapBlock

section UnitEnds

variable (B)

/-- `unitSwapTopPre` in `hom` form: `braidUnitLunitInvIso⁻¹`, `braidNat⁻¹` at `(L•_I, U_I)`, `lunitInvUnitSplit`, the counit
of `a` inverted. -/
theorem unitSwapTopPre_hom :
    (unitSwapTopPre B).hom =
      𝟙 _ ⊗≫
        braidUnitLunitInvIso.inv ▷ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ⊗≫
        lunitInv (unitObj B) ◁ (braidNat (lunitInv (unitObj B)) (𝟙 (unitObj B))).inv ⊗≫
        lunitInvUnitSplit.hom ▷ braid (unitObj B ⊗ unitObj B) (unitObj B) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
            assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B ⊗ unitObj B) (unitObj B)) ◁
          (assocCounit (unitObj B) (unitObj B) (unitObj B)).inv ⊗≫ 𝟙 _ := by
  simp only [unitSwapTopPre, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

/-- `unitSwapTopSuf` in `hom` form: the counit of `a`, `braidNat⁻¹` at `(L_I, U_I)`, `braidUnitLunitIso`, `lunitUnitMerge`, the
counit of `a`. -/
theorem unitSwapTopSuf_hom :
    (unitSwapTopSuf B).hom =
      𝟙 _ ⊗≫
        (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B ⊗ unitObj B) (unitObj B)) ◁
          ((assocCounit (unitObj B) (unitObj B) (unitObj B)).hom ▷
            ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        assocInv (unitObj B) (unitObj B) (unitObj B) ◁
          ((braidNat (lunit (unitObj B)) (𝟙 (unitObj B))).inv ▷ lunit (unitObj B)) ⊗≫
        (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁
          braidUnitLunitIso.hom ⊗≫
        assocInv (unitObj B) (unitObj B) (unitObj B) ◁ lunitUnitMerge.hom ⊗≫
        (assocCounit (unitObj B) (unitObj B) (unitObj B)).hom ▷
          ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫ 𝟙 _ := by
  simp only [unitSwapTopSuf, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  bicategory

end UnitEnds

section TgtNat

variable {X X' Y Y' Z Z' : B} (g : Y ⟶ Y') (h : Z ⟶ Z') (f : X ⟶ X')

/-- The tail `a• ⊙ a` of the `Ρ`-word: its naturality cells at `(f, g, h)` are the counit's, by the modification axiom of
`assocCounit` (`assocCounit_isModif`): `(compNat (assocInvNat f g h) (assocNat f g h)).hom = (f ⊗ (g ⊗ h)) ◁ ε'.hom ; ρ ; λ⁻¹ ;
ε.inv ▷ (f ⊗ (g ⊗ h))`. -/
theorem compNat_assocInvNat_assocNat_hom :
    (compNat (assocInvNat f g h) (assocNat f g h)).hom =
      (f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) := by
  have e := (assocCounit_isModif f g h).eq
  rw [idNat_hom] at e
  rw [← cancel_mono ((assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h))), ← e]
  simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]

/-- The unit's twin: the naturality cells of `a ⊙ a•` at `(f, g, h)` are the unit's, by `assocUnit_isModif`:
`(compNat (assocNat f g h) (assocInvNat f g h)).hom = ((f ⊗ g) ⊗ h) ◁ η'.inv ; ρ ; λ⁻¹ ; η.hom ▷ ((f ⊗ g) ⊗ h)` (the `a ⊙ a•`
that `swapTopBlock`'s `assocUnit` inserts at the evaluation blocks). -/
theorem compNat_assocNat_assocInvNat_hom :
    (compNat (assocNat f g h) (assocInvNat f g h)).hom =
      ((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (assocUnit X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) := by
  have e := (assocUnit_isModif f g h).eq
  rw [idNat_hom] at e
  rw [← cancel_epi (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom), e]
  simp only [whiskerLeft_hom_inv_assoc, Category.assoc]

/-- **The `Ρ`-word's cell with its tail reduced to the counit** (S4 of `lem_three_block_swaps_transport_top`): the naturality cell
`stbs_tgtNat g h f` of `threeBlockTgtA = (a• ⊙ b ⊙ a•) ⊙ a` at `(g, h, f)` is the cell of the two-letter core `a•_{Y,Z,X} ⊙ b_{Y⊗Z,X}`
(`compNat (assocInvNat g h f) (braidNat (g ⊗ h) f)`) under the tail `a• ⊙ a`, followed by the counit cells
`(f ⊗ (g ⊗ h)) ◁ ε' ; ρ ; λ⁻¹ ; ε⁻¹ ▷ (f ⊗ (g ⊗ h))` on the core's target. So the tail's cells at the three letter levels of `T^{top}`
telescope against the `assocCounit` cells of `unitSwapTopPre`, `swapTopBlock` and `unitSwapTopSuf`. -/
theorem stbs_tgtNat_hom_counit :
    (stbs_tgtNat g h f).hom =
      (𝟙 _ ⊗≫
        (compNat (assocInvNat g h f) (braidNat (g ⊗ₘ h) f)).hom ▷ (assocInv X' Y' Z' ≫ assoc X' Y' Z') ⊗≫
        (assocInv Y Z X ≫ braid (Y ⊗ Z) X) ◁
          ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
            (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫ 𝟙 _ :
        (g ⊗ₘ (h ⊗ₘ f)) ≫ threeBlockTgtA X' Y' Z' ⟶ threeBlockTgtA X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) := by
  rw [← compNat_assocInvNat_assocNat_hom g h f]
  simp only [stbs_tgtNat, threeBlockTgtNat, compNat_hom]
  bicategory

end TgtNat

end Cattrace.BraidedMonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `stbs_swapTopIntrinsic` in `hom` form: `unitSwapTopPre`, `(stbs_tgtNat C'_S C'_R C'_P)⁻¹`, `(stbs_tgtNat (N ⊗ 1) (M ⊗ 1)
(Q ⊗ 1))⁻¹`, `swapTopBlock R R' P P' S S'`, `(stbs_tgtNat E'_P E'_S E'_R)⁻¹`, `unitSwapTopSuf`, each whiskered into its place. -/
theorem stbs_swapTopIntrinsic_hom :
    (stbs_swapTopIntrinsic dR dS dP M N Q).hom =
      𝟙 _ ⊗≫
        (unitSwapTopPre B).hom ▷
          ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
            cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
            (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ◁
          ((stbs_tgtNat dS.coev dR.coev dP.coev).inv ▷
            (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
              cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
              (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev))) ◁
          ((stbs_tgtNat (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)).inv ▷
            (cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
              (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)) ≫
            ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)))) ◁
          ((swapTopBlock R dR.dual P dP.dual S dS.dual).hom ▷
            ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)) ≫
            ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual))) ≫
            cyclicShiftThree P dP.dual S dS.dual R dR.dual) ◁
          ((stbs_tgtNat dP.ev dS.ev dR.ev).inv ▷ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ (dR.coev ⊗ₘ dP.coev)) ≫
            ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual))) ≫
            cyclicShiftThree P dP.dual S dS.dual R dR.dual ≫ (dP.ev ⊗ₘ (dS.ev ⊗ₘ dR.ev))) ◁
          (unitSwapTopSuf B).hom ⊗≫ 𝟙 _ := by
  simp only [stbs_swapTopIntrinsic, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  bicategory

end Cattrace.ShadowDatum
