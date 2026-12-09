import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningHeart
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.EquivalenceConjugation

/-!
# `lem_left_opening_c5_move`

The `C_5`-move and the assembly: G1's `(k2c) ; unitBlockMerge ; u` against the generator's `srcEmptyPast C_1 C_5 ; pairAssembly C*_2 C_5 C_1`;
its cells are in `OpeningHeart`. One of the three pieces of the heart `openingPref_eq` of `lem_left_composite_opening_bridge`
(`OpeningBridge`), which is proved from the three.

## Proof

Both sides begin with `(k2c) = lunitInvNaturality C_1` and `unitBlockMerge C_5 C_1` (G1's `g1C`; the generator's
`lunitInvNaturality` and the first half of `blockInterchange C_5 C_1`). The generator then has `blockUnitMerge⁻¹`, `υ^•_I`
(`Swallowtail.lunitInvIsoRunitInv`), `runitInvNaturality⁻¹ C_5`, `topInsertUnnest⁻¹` (`srcEmptyPast`) and `topInsertUnnest`,
`runitInvNaturality (C*_2 ⊙ C_5)`, `blockUnitMerge` (`pairAssembly`); G1 has `υ^•_I` (`lunitInvIsoRunitInv`), `runitInvNaturality C*_2`,
`χ⁻¹` and `1 ⊗ l°_{C_1}` (`uPref`). The proof, on the `hom`s: (1) `topInsertUnnest⁻¹ ; topInsertUnnest` cancels; (2) the composition
axiom of the pseudonatural transformation `R^•` at `C*_2 ⊙ C_5` (`runitInvNaturality_comp`: `runitInvNaturality (C*_2 ⊙ C_5)` is the
pasting of the two naturalities followed by the tensorator `tensorRightComp C*_2 C_5 U_I`) cancels `runitInvNaturality⁻¹ C_5`;
(3) the two `υ^•_I` agree (`Swallowtail.lunitInvIsoRunitInv_eq`, coherence); (4) `blockUnitMerge⁻¹ C_5 C_1` acts on the factor
`C_5 ⊗ C_1` and commutes with `υ^•_I` (on `L^•_I`) and with `runitInvNaturality C*_2` (on `C*_2 ⊙ R^•_I`) by the interchange law;
(5) the tensorator identity `blockUnitMerge_inv_tensorRightComp_blockUnitMerge` (the pseudofunctor axioms of `⊗`: `χ` natural,
`map₂_associator`, and the unit coherence of `B` in each component) turns `blockUnitMerge⁻¹ ; tensorRightComp ; blockUnitMerge`
into `χ⁻¹ ; (1 ⊗ l°_{C_1})`; (6) the rest is coherence of `B` (the `bicategory` tactic). No `M`, no braiding, no triangle 2-cell.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

set_option backward.isDefEq.respectTransparency false in
/-- The two transports of `υ_I : L_I ≅ R_I` to the adjoint inverses agree: `Swallowtail.lunitInvIsoRunitInv` (`r°⁻¹ ;
L^• ◁ (η^R ; υ⁻¹ ▷ R^•) ; a⁻¹ ; ε^L ▷ R^• ; l°`) is `lunitInvIsoRunitInv` (the full mate `fullMate ε^L η^R υ`): the same cells
`η^R_I`, `υ_I⁻¹`, `ε^L_I` in the same order, up to the naturality of the associator. -/
theorem swallowtail_lunitInvIsoRunitInv_eq :
    (Swallowtail.lunitInvIsoRunitInv (B := B)) = lunitInvIsoRunitInv := by
  ext
  simp only [Swallowtail.lunitInvIsoRunitInv, lunitInvIsoRunitInv, fullMate, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The tensorator identity behind the assembly: splitting `g ⊗ h` into `(g ⊗ U) ⊙ (U ⊗ h)` (`blockUnitMerge⁻¹`), merging
`(f ⊗ U) ⊙ (g ⊗ U)` into `(f ⊙ g) ⊗ U` (`tensorRightComp`) and merging `((f ⊙ g) ⊗ U) ⊙ (U ⊗ h)` (`blockUnitMerge`) is the
tensorator `χ⁻¹_{(f,U),(g,h)}` followed by `1 ⊗ l°_h`. By the naturality of `χ` in each argument
(`Pseudofunctor.map₂_whiskerRight_comp_mapComp_inv`, `whiskerLeft_map₂_comp_mapComp_inv`), the hexagon axiom of `⊗`
(`Pseudofunctor.mapComp_inv_associativity`), and the unit coherence of `B` in each component of `B × B`. -/
theorem blockUnitMerge_inv_tensorRightComp_blockUnitMerge {X Y Z W V : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : W ⟶ V) :
    (f ⊗ₘ 𝟙 W) ◁ (blockUnitMerge g h).inv ≫ (α_ (f ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W) (𝟙 Z ⊗ₘ h)).inv ≫
        (tensorRightComp f g W).hom ▷ (𝟙 Z ⊗ₘ h) ≫ (blockUnitMerge (f ≫ g) h).hom =
      ((tensorFun B).mapComp (f ×ₘ 𝟙 W) (g ×ₘ h)).inv ≫
        (tensorFun B).map₂ (𝟙 (f ≫ g) ×ₘ (λ_ h).hom) := by
  have key := (tensorFun B).mapComp_inv_associativity (f ×ₘ 𝟙 W) (g ×ₘ 𝟙 W) (𝟙 Z ×ₘ h)
  have key' : ((tensorFun B).mapComp (f ×ₘ 𝟙 W) (g ×ₘ 𝟙 W)).inv ▷ (tensorFun B).map (𝟙 Z ×ₘ h) ≫
      ((tensorFun B).mapComp ((f ×ₘ 𝟙 W) ≫ (g ×ₘ 𝟙 W)) (𝟙 Z ×ₘ h)).inv =
      (α_ _ _ _).hom ≫ (tensorFun B).map (f ×ₘ 𝟙 W) ◁ ((tensorFun B).mapComp (g ×ₘ 𝟙 W) (𝟙 Z ×ₘ h)).inv ≫
        ((tensorFun B).mapComp (f ×ₘ 𝟙 W) ((g ×ₘ 𝟙 W) ≫ (𝟙 Z ×ₘ h))).inv ≫
        (tensorFun B).map₂ (α_ (f ×ₘ 𝟙 W) (g ×ₘ 𝟙 W) (𝟙 Z ×ₘ h)).inv := by
    rw [← cancel_mono ((tensorFun B).map₂ (α_ (f ×ₘ 𝟙 W) (g ×ₘ 𝟙 W) (𝟙 Z ×ₘ h)).hom)]
    simp only [Category.assoc, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id,
      Category.comp_id]
    exact key
  simp only [blockUnitMerge, tensorRightComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, reassoc_of% key']
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
  erw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  apply Prod.ext
  · simp
  · simp

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M : A ⟶ A)

/-- `(k2c)` typed on `d` is the naturality of `L^•` at `C_1`, as the same term. -/
theorem kA5_eq : kA5 d = lunitInvNaturality d.coev := rfl

/-- The naturality of `R^•` at `C*_2` of `uPref` is `runitInvNaturality C*_2`, as the same term. -/
theorem runitInvNatIso_coevDual_eq : runitInvNatIso d.coevDual = runitInvNaturality d.coevDual := rfl

/-- (heart, piece C) **`lem_left_opening_c5_move`**: G1's `(k2c) ; unitBlockMerge ; u` against the generator's
`srcEmptyPast C_1 C_5 ; pairAssembly C*_2 C_5 C_1`, on `C*_2 ⊙ C_1 ⊙ L•_R ⊙ (C_5 ⊗ U_R) ⊙ a_{A,A*,R}`: the composition axiom of
the pseudonatural transformation `R•` at `C*_2 ⊙ C_5`, the pseudofunctor axioms of `⊗` (the tensorator against `blockUnitMerge`,
`unitBlockMerge`, `tensorIdLeft`), Stay's `ρ` for `R•` (`runitInvTensor`) and `υ_I` (`lunitInvIsoRunitInv`). -/
theorem c5Move_eq :
    whiskerRightIso (whiskerLeftIso d.coevDual (g1C d) ≪⊗≫ uPref d) (assoc A d.dual (A ⊗ d.dual)) ≪⊗≫
        Iso.refl (runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual)) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso d.coevDual (srcEmptyPast d.coev d.coev) ≪⊗≫
        pairAssembly d.coevDual d.coev d.coev := by
  ext
  simp only [g1C, uPref, srcEmptyPast, pairAssembly, blockInterchange, bicategoricalIsoComp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Category.id_comp, Category.comp_id, kA5_eq, runitInvNatIso_coevDual_eq]
  rw [swallowtail_lunitInvIsoRunitInv_eq]
  -- the generator's side, in normal form
  symm
  calc
    _ = 𝟙 _ ⊗≫ d.coevDual ◁ ((lunitInvNaturality d.coev).hom ▷ ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInv (unitObj B) ◁ ((unitBlockMerge d.coev d.coev).hom ▷ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInv (unitObj B) ◁ ((blockUnitMerge d.coev d.coev).inv ▷ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInvIsoRunitInv.hom ▷
            (((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ ((runitInvNaturality d.coev).inv ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (d.coev ◁ ((topInsertUnnest A d.dual d.coev).inv ≫ (topInsertUnnest A d.dual d.coev).hom)) ⊗≫
          (runitInvNaturality (d.coevDual ≫ d.coev)).hom ▷ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗≫
          runitInv (A ⊗ d.dual) ◁ ((blockUnitMerge (d.coevDual ≫ d.coev) d.coev).hom ▷ assoc A d.dual (A ⊗ d.dual)) ⊗≫
          𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ d.coevDual ◁ ((lunitInvNaturality d.coev).hom ▷ ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInv (unitObj B) ◁ ((unitBlockMerge d.coev d.coev).hom ▷ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInv (unitObj B) ◁ ((blockUnitMerge d.coev d.coev).inv ▷ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInvIsoRunitInv.hom ▷
            (((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (((runitInvNaturality d.coev).inv ≫ (runitInvNaturality d.coev).hom) ▷
            ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          (runitInvNaturality d.coevDual).hom ▷
            (((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗≫
          runitInv (A ⊗ d.dual) ◁ ((tensorRightComp d.coevDual d.coev (unitObj B)).hom ▷
            ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          runitInv (A ⊗ d.dual) ◁ ((blockUnitMerge (d.coevDual ≫ d.coev) d.coev).hom ▷ assoc A d.dual (A ⊗ d.dual)) ⊗≫
          𝟙 _ := by
      rw [Iso.inv_hom_id, whiskerLeft_id, runitInvNaturality_comp, Iso.trans_hom, whiskerLeftIso_hom,
        squarePaste_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ d.coevDual ◁ ((lunitInvNaturality d.coev).hom ▷ ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInv (unitObj B) ◁ ((unitBlockMerge d.coev d.coev).hom ▷ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInv (unitObj B) ◁ ((blockUnitMerge d.coev d.coev).inv ▷ assoc A d.dual (A ⊗ d.dual)) ≫
            lunitInvIsoRunitInv.hom ▷
              (((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          (runitInvNaturality d.coevDual).hom ▷
            (((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗≫
          runitInv (A ⊗ d.dual) ◁ ((tensorRightComp d.coevDual d.coev (unitObj B)).hom ▷
            ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          runitInv (A ⊗ d.dual) ◁ ((blockUnitMerge (d.coevDual ≫ d.coev) d.coev).hom ▷ assoc A d.dual (A ⊗ d.dual)) ⊗≫
          𝟙 _ := by
      rw [Iso.inv_hom_id, id_whiskerRight]
      bicategory
    _ = 𝟙 _ ⊗≫ d.coevDual ◁ ((lunitInvNaturality d.coev).hom ▷ ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInv (unitObj B) ◁ ((unitBlockMerge d.coev d.coev).hom ▷ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInvIsoRunitInv.hom ▷ ((d.coev ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          ((d.coevDual ≫ runitInv (unitObj B)) ◁ ((blockUnitMerge d.coev d.coev).inv ▷ assoc A d.dual (A ⊗ d.dual)) ≫
            (runitInvNaturality d.coevDual).hom ▷
              (((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          runitInv (A ⊗ d.dual) ◁ ((tensorRightComp d.coevDual d.coev (unitObj B)).hom ▷
            ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          runitInv (A ⊗ d.dual) ◁ ((blockUnitMerge (d.coevDual ≫ d.coev) d.coev).hom ▷ assoc A d.dual (A ⊗ d.dual)) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ d.coevDual ◁ ((lunitInvNaturality d.coev).hom ▷ ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInv (unitObj B) ◁ ((unitBlockMerge d.coev d.coev).hom ▷ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          d.coevDual ◁ (lunitInvIsoRunitInv.hom ▷ ((d.coev ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual))) ⊗≫
          (runitInvNaturality d.coevDual).hom ▷ ((d.coev ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗≫
          runitInv (A ⊗ d.dual) ◁ (((d.coevDual ⊗ₘ 𝟙 (unitObj B)) ◁ (blockUnitMerge d.coev d.coev).inv ≫
            (α_ (d.coevDual ⊗ₘ 𝟙 (unitObj B)) (d.coev ⊗ₘ 𝟙 (unitObj B)) (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev)).inv ≫
            (tensorRightComp d.coevDual d.coev (unitObj B)).hom ▷ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫
            (blockUnitMerge (d.coevDual ≫ d.coev) d.coev).hom) ▷ assoc A d.dual (A ⊗ d.dual)) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [blockUnitMerge_inv_tensorRightComp_blockUnitMerge]
      bicategory

end TwoDualizableData

end Cattrace
