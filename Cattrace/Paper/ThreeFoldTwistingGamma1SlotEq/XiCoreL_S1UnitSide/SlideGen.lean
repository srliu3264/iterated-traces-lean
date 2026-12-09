import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandEraseRebr
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStretchT
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkWalk
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxOverTNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.AcrossSq
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiAssembly
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Tools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.HoleFree

/-! # `XiCoreL_S1UnitSide.SlideGen`: the slide `slideUnder₂T` letter by letter, generic

G1 worker aa36163 (2026-10-27), for (U) `xcLS1_unitSide`. G4's move 46 `slideUnder₂T F z₁ z₂ T` against the squares
`squarePaste (Word.transport F ℓ) (Word.eraseNat ℓ …)` of the five letters of the hole word `s1 = ⟦(z₁ z₂) ▷ u⟧` in the
G4-shaped bracketing `a•_{z₁,z₂,u⊗R} ⊙ a•_{z₁⊗z₂,u,R} ⊙ (b_{z₁⊗z₂,u} ▷ R) ⊙ a_{u,z₁⊗z₂,R} ⊙ (u ◁ a_{z₁,z₂,R})`, generic in the
sink `F : y₁ ⊗ y₂ → I`, the idle strands `z₁ z₂` and the hole-free rest `R` with its identity-like `e : T → T`, `ι : e ≅ U_T`
(a450e's shape for the letters `s2 … s7`, `XiCoreL_S1Transport.HoleFree`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

/-! ### Square calculus: isomorphisms of the lower vertical side move out of a pasting -/

/-- An isomorphism of the lower vertical sides `b ≅ b₀`, `b' ≅ b₀'` moves out of `squarePaste σ τ` as whiskerings
(one `whisker_exchange` of `u₂` with `σ`). -/
theorem xcLS1_u_squarePaste_conj_lower {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b b₀ : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' b₀' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (u₁ : b ≅ b₀)
    (τ : b₀ ≫ w'' ≅ w' ≫ b₀') (u₂ : b₀' ≅ b') :
    squarePaste σ (whiskerRightIso u₁ w'' ≪≫ τ ≪≫ whiskerLeftIso w' u₂) =
      whiskerRightIso (whiskerLeftIso a u₁) w'' ≪≫ squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerLeftIso a' u₂) := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    whiskerLeft_comp]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right,
    associator_naturality_middle_assoc]

/-- An isomorphism of the upper vertical sides `a ≅ a₀`, `a' ≅ a₀'` moves out of `squarePaste σ τ` as whiskerings. -/
theorem xcLS1_u_squarePaste_conj_upper {X X' X'' Y Y' Y'' : B} {a a₀ : X ⟶ X'} {b : X' ⟶ X''} {a' a₀' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (v₁ : a ≅ a₀) (σ : a₀ ≫ w' ≅ w ≫ a₀') (v₂ : a₀' ≅ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerRightIso v₁ w' ≪≫ σ ≪≫ whiskerLeftIso w v₂) τ =
      whiskerRightIso (whiskerRightIso v₁ b) w'' ≪≫ squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerRightIso v₂ b') := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    comp_whiskerRight]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    associator_naturality_middle]

/-- An isomorphism of the upper-right vertical side alone moves out of `squarePaste σ τ`. -/
theorem xcLS1_u_squarePaste_conj_upper' {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' a₀' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a₀') (v₂ : a₀' ≅ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (σ ≪≫ whiskerLeftIso w v₂) τ = squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerRightIso v₂ b') := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight]
  rw [associator_naturality_middle]

/-- An isomorphism of the lower-right vertical side alone moves out of `squarePaste σ τ`. -/
theorem xcLS1_u_squarePaste_conj_lower' {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' b₀' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b₀')
    (u₂ : b₀' ≅ b') :
    squarePaste σ (τ ≪≫ whiskerLeftIso w' u₂) = squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerLeftIso a' u₂) := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-! ### The unit constraints of the identity strand -/

variable {Z : B} {eZ : Z ⟶ Z} (ιZ : eZ ≅ 𝟙 Z)

/-- `(e_Z ⊗ U_I) ⊙ R_Z ≅ R_Z` for an identity-like `e_Z`: the removal, the unit constraint of `⊗`, the left unitor. -/
def xcLS1_u_unitR : (eZ ⊗ₘ 𝟙 (unitObj B)) ≫ runit Z ≅ runit Z :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ιZ (Iso.refl _)) ≪≫ (tensorFun B).mapId (Z, unitObj B)) _ ≪≫ λ_ _

/-- `(U_I ⊗ e_Z) ⊙ L_Z ≅ L_Z`. -/
def xcLS1_u_unitL : (𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z ≅ lunit Z :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl _) ιZ) ≪≫ (tensorFun B).mapId (unitObj B, Z)) _ ≪≫ λ_ _

/-! ### Letter 3: the braiding `b_{Z,u}` -/

/-- The erase square of `b_{Z,u}` (hole second, `Word.braidENat false true` at `e_Z`, `U_I`) is `ζ_Z⁻¹` between the unit
constraints: the unit swap `braidNat e_Z U_I` is the two constraints (`braidNat_box`) and the constraint on the first
strand passes `ζ⁻¹` (`whisker_exchange`). -/
theorem xcLS1_u_braidE_eq :
    (ρ_ _ ≪≫ whiskerLeftIso _ (braidUnitZetaIso Z).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (braidNat eZ (𝟙 (unitObj B))) _ ≪≫ α_ _ _ _ :
        ((eZ ⊗ₘ 𝟙 (unitObj B)) ≫ runit Z) ≫ 𝟙 Z ≅ braid Z (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z)) =
      whiskerRightIso (xcLS1_u_unitR ιZ) _ ≪≫ (ρ_ _ ≪≫ (braidUnitZetaIso Z).symm) ≪≫
        whiskerLeftIso _ (xcLS1_u_unitL ιZ).symm := by
  ext
  simp only [xcLS1_u_unitR, xcLS1_u_unitL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    braidNat_box ιZ (Iso.refl (𝟙 (unitObj B))), unitSwapIso_hom, Iso.trans_inv, whiskerRightIso_inv, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc]
  bicategory

/-- The pasting of `braidNat U_Z F` with `ζ⁻¹` is the sink slide `sinkSlideDown F Z` (coherence). -/
theorem xcLS1_u_core3 {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) :
    squarePaste (braidNat (𝟙 Z) F) (ρ_ _ ≪≫ (braidUnitZetaIso Z).symm) = ρ_ _ ≪≫ sinkSlideDown F Z := by
  ext
  simp only [squarePaste_hom, sinkSlideDown, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The square of the braid letter at `U_Z`: `sinkSlideDown F Z` between the unit constraints. -/
theorem xcLS1_u_sq3 {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) :
    squarePaste (braidNat (𝟙 Z) F)
        (ρ_ _ ≪≫ whiskerLeftIso _ (braidUnitZetaIso Z).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (braidNat (𝟙 Z) (𝟙 (unitObj B))) _ ≪≫ α_ _ _ _) =
      whiskerRightIso (whiskerLeftIso (𝟙 Z ⊗ₘ F) (xcLS1_u_unitR (Iso.refl (𝟙 Z)))) _ ≪≫ (ρ_ _ ≪≫ sinkSlideDown F Z) ≪≫
        whiskerLeftIso _ (whiskerLeftIso (F ⊗ₘ 𝟙 Z) (xcLS1_u_unitL (Iso.refl (𝟙 Z))).symm) := by
  rw [xcLS1_u_braidE_eq (Iso.refl (𝟙 Z)), xcLS1_u_squarePaste_conj_lower, xcLS1_u_core3]

/-- `whiskerNatRight_squarePaste` solved for the pasting of the whiskered squares. -/
theorem xcLS1_u_squarePaste_whiskerNatRight {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b')
    (T : B) :
    squarePaste (whiskerNatRight σ (𝟙 T)) (whiskerNatRight τ (𝟙 T)) =
      whiskerRightIso (tensorRightComp a b T) (w'' ⊗ₘ 𝟙 T) ≪≫ whiskerNatRight (squarePaste σ τ) (𝟙 T) ≪≫
        whiskerLeftIso (w ⊗ₘ 𝟙 T) (tensorRightComp a' b' T).symm := by
  rw [whiskerNatRight_squarePaste]
  ext
  simp

/-- `whiskerNatRight n U_W` as the tensorators around `⊗` applied to `(n, U)` (the `hom` form of `whiskerNatRight_id_inv`). -/
theorem xcLS1_u_whiskerNatRight_id {X X' Z Z' : B} {x : X ⟶ X'} {s' : X' ⟶ Z'} {s : X ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) (W : B) :
    whiskerNatRight n (𝟙 W) = tensorRightComp x s' W ≪≫ trWhisk n W ≪≫ (tensorRightComp s y W).symm := by
  have h : (whiskerNatRight n (𝟙 W)).symm = tensorRightComp s y W ≪≫ (trWhisk n W).symm ≪≫ (tensorRightComp x s' W).symm := by
    ext
    simp only [Iso.symm_hom, whiskerNatRight_id_inv, Iso.trans_hom, trWhisk, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.refl_inv, Category.assoc]
  simpa using congrArg Iso.symm h

/-- `− ⊗ U_T` on the sink slide (as the square `(U_Z ⊗ F) ⊙ R_Z ⊙ U ≅ b ⊙ ((F ⊗ U_Z) ⊙ L_Z)`) is `trComp₂₃` of it between the
tensorators of the ends. -/
theorem xcLS1_u_whiskerNatRight_ssd {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) :
    whiskerNatRight (ρ_ _ ≪≫ sinkSlideDown F Z) (𝟙 T) =
      (tensorRightComp _ _ T ≪≫ trWhisk (ρ_ ((𝟙 Z ⊗ₘ F) ≫ runit Z)) T ≪≫ (tensorRightComp (𝟙 Z ⊗ₘ F) (runit Z) T).symm) ≪≫
        trComp₂₃ (sinkSlideDown F Z) T ≪≫
        whiskerLeftIso (braid Z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) (tensorRightComp (F ⊗ₘ 𝟙 Z) (lunit Z) T) := by
  rw [xcLS1_u_whiskerNatRight_id]
  ext
  simp only [trComp₂₃, tensorRightComp₃, trWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [show ((ρ_ ((𝟙 Z ⊗ₘ F) ≫ runit Z)).hom ≫ (sinkSlideDown F Z).hom) ×ₘ 𝟙 (𝟙 T) =
      ((ρ_ ((𝟙 Z ⊗ₘ F) ≫ runit Z)).hom ×ₘ 𝟙 (𝟙 T)) ≫ ((sinkSlideDown F Z).hom ×ₘ 𝟙 (𝟙 T)) by
    rw [prod_comp, Category.comp_id], PrelaxFunctor.map₂_comp]
  simp

/-- `tensorRightComp` is natural in its second 1-cell (iso form of `tensorRightComp_natural_right`), with a left whisker. -/
theorem xcLS1_u_tRC_conj_right {P X Y Z T : B} (p : P ⟶ X ⊗ T) (a : X ⟶ Y) {c c' : Y ⟶ Z} (u : c ≅ c') :
    whiskerLeftIso p (tensorRightComp a c' T) ≪≫ whiskerLeftIso p (trWhisk (whiskerLeftIso a u.symm) T) ≪≫
        whiskerLeftIso p (tensorRightComp a c T).symm =
      whiskerLeftIso p (whiskerLeftIso (a ⊗ₘ 𝟙 T) (trWhisk u T)).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, trWhisk, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, ← whiskerLeft_comp]
  congr 1
  rw [← Category.assoc, ← tensorRightComp_natural_right, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The tensorator at the identity second 1-cell and the right unitor: the unit constraint of `⊗` and `ρ`
(iso form of `tensorRightComp_inv_unit_right`). -/
theorem xcLS1_u_tRC_unit_right {Y Z : B} (s : Y ⟶ Z) (W : B) :
    tensorRightComp s (𝟙 Z) W ≪≫ trWhisk (ρ_ s) W = whiskerLeftIso (s ⊗ₘ 𝟙 W) ((tensorFun B).mapId (Z, W)) ≪≫ ρ_ _ := by
  rw [← Iso.symm_eq_iff]
  ext
  simp only [Iso.trans_symm, Iso.symm_hom, Iso.trans_hom, whiskerLeftIso_inv, trWhisk, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv]
  exact tensorRightComp_inv_unit_right s W

/-- The left bridge of the braid letter (its `tensorRightComp`s, the unit constraint moved out) is the identity
strand's unit constraint, the right unitor and the station bridge. -/
theorem xcLS1_u_bridge₂ {P X Y : B} (a : P ⟶ X) {c c' : X ⟶ Y} (u : c ≅ c') (T : B) {q : P ⊗ T ⟶ Y ⊗ T}
    (r : (a ⊗ₘ 𝟙 T) ≫ (c' ⊗ₘ 𝟙 T) ≅ q) :
    whiskerRightIso (tensorRightComp a c T) (𝟙 Y ⊗ₘ 𝟙 T) ≪≫ whiskerRightIso (trWhisk (whiskerLeftIso a u) T) (𝟙 Y ⊗ₘ 𝟙 T) ≪≫
        tensorRightComp (a ≫ c') (𝟙 Y) T ≪≫ trWhisk (ρ_ (a ≫ c')) T ≪≫ (tensorRightComp a c' T).symm ≪≫ r =
      whiskerLeftIso ((a ⊗ₘ 𝟙 T) ≫ (c ⊗ₘ 𝟙 T)) ((tensorFun B).mapId (Y, T)) ≪≫ ρ_ _ ≪≫
        whiskerLeftIso (a ⊗ₘ 𝟙 T) (trWhisk u T) ≪≫ r := by
  rw [← Iso.trans_assoc (tensorRightComp (a ≫ c') (𝟙 Y) T), xcLS1_u_tRC_unit_right]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, trWhisk, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← tensorRightComp_natural_right, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc, ← whisker_exchange_assoc, rightUnitor_naturality_assoc]

/-- The unit constraints of the station after the braid letter, as `H ≅ V` bridges at the literal data. -/
abbrev xcLS1_u_δ₂ {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) :
    ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T) ≫ (((𝟙 Z ⊗ₘ 𝟙 (unitObj B)) ≫ runit Z) ⊗ₘ 𝟙 T) ≅ ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T) ≫ (runit Z ⊗ₘ 𝟙 T) :=
  whiskerLeftIso _ (trWhisk (xcLS1_u_unitR (Iso.refl (𝟙 Z))) T)

abbrev xcLS1_u_δ₃ {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) :
    ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ≫ (((𝟙 (unitObj B) ⊗ₘ 𝟙 Z) ≫ lunit Z) ⊗ₘ 𝟙 T) ≅ ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ≫ (lunit Z ⊗ₘ 𝟙 T) :=
  whiskerLeftIso _ (trWhisk (xcLS1_u_unitL (Iso.refl (𝟙 Z))) T)

/-- **Letter 3 at the literal data**: the square of `b_{Z,u} ▷ T` (transport pasted with the unit removal) is G4's
`trComp₂₃ (sinkSlideDown F Z) T` between the station bridges. -/
theorem xcLS1_u_K3 {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) :
    squarePaste (whiskerNatRight (braidNat (𝟙 Z) F) (𝟙 T))
        (whiskerNatRight (ρ_ _ ≪≫ whiskerLeftIso _ (braidUnitZetaIso Z).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (braidNat (𝟙 Z) (𝟙 (unitObj B))) _ ≪≫ α_ _ _ _) (𝟙 T)) =
      whiskerLeftIso _ ((tensorFun B).mapId (Z, T)) ≪≫ ρ_ _ ≪≫ xcLS1_u_δ₂ F Z T ≪≫ trComp₂₃ (sinkSlideDown F Z) T ≪≫
        whiskerLeftIso _ (xcLS1_u_δ₃ F Z T).symm := by
  rw [xcLS1_u_squarePaste_whiskerNatRight, xcLS1_u_sq3, whiskerNatRight_conj_edges', xcLS1_u_whiskerNatRight_ssd]
  simp only [Iso.trans_assoc]
  rw [xcLS1_u_tRC_conj_right, xcLS1_u_bridge₂]


/-! ### Letters 2 and 4: the associators `a•_{Z,u,T}`, `a_{u,Z,T}` -/

/-- The unit swap of an identity-like box pasted on top of a square: the constraints of the box move out. -/
theorem xcLS1_u_squarePaste_unitSwap {X X' Y Y' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X')
    (g : X ⟶ X') {b : X ⟶ Y} {w'' : Y ⟶ Y'} {b' : X' ⟶ Y'} (τ : b ≫ w'' ≅ g ≫ b') :
    squarePaste (unitSwapIso ι ι' g) τ =
      whiskerRightIso (whiskerRightIso ι b ≪≫ λ_ b) w'' ≪≫ τ ≪≫ whiskerLeftIso g ((λ_ b').symm ≪≫ whiskerRightIso ι'.symm b') := by
  ext
  simp only [squarePaste_hom, unitSwapIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, ← associator_naturality_left_assoc]
  bicategory

/-- The shape of an erase square whose erased letter is the identity: the tensorators and the square of the unit swap. -/
theorem xcLS1_u_eraseE_shape {P Q R S T : B} {x : P ⟶ R} {p : P ⟶ Q} {y : Q ⟶ R} {w : Q ⟶ S} {q : S ⟶ R} {w₀ : P ⟶ T}
    {p' : T ⟶ S} {r : T ⟶ R} (L : x ≅ p ≫ y) (E : y ≅ w ≫ q) (U : p ≫ w ≅ w₀ ≫ p') (R' : r ≅ p' ≫ q) :
    ρ_ x ≪≫ L ≪≫ whiskerLeftIso p E ≪≫ (α_ p w q).symm ≪≫ whiskerRightIso U q ≪≫ α_ w₀ p' q ≪≫ whiskerLeftIso w₀ R'.symm =
      whiskerRightIso L (𝟙 R) ≪≫ squarePaste U (ρ_ y ≪≫ E) ≪≫ whiskerLeftIso w₀ R'.symm := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

/-- `(c ⊙ g) ⊗ e` split by the tensorator, the identity-like `c ⊗ e` removed: the removal of `c` whiskered on `g`, and of `e`. -/
theorem xcLS1_u_tensR_unit {C D T : B} {c : C ⟶ C} (κ : c ≅ 𝟙 C) (g : C ⟶ D) {e : T ⟶ T} (ι : e ≅ 𝟙 T) :
    Word.eraseTensR c g e ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod κ ι) ≪≫ (tensorFun B).mapId (C, T)) (g ⊗ₘ 𝟙 T) ≪≫ λ_ _ =
      (tensorFun B).map₂Iso (Iso.prod (whiskerRightIso κ g ≪≫ λ_ g) ι) := by
  ext
  simp only [Word.eraseTensR, Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom,
    Iso.refl_hom, Category.assoc, comp_whiskerRight]
  rw [Pseudofunctor.whiskerRight_mapId_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [show (κ.hom ▷ g ≫ (λ_ g).hom) ×ₘ ι.hom =
      (𝟙 (c ≫ g) ×ₘ (ρ_ e).inv) ≫
        (show (c ×ₘ e) ≫ (g ×ₘ 𝟙 T) ⟶ (𝟙 C ×ₘ 𝟙 T) ≫ (g ×ₘ 𝟙 T) from (κ.hom ×ₘ ι.hom) ▷ (g ×ₘ 𝟙 T)) ≫
        (λ_ (g ×ₘ 𝟙 T)).hom from
      Prod.ext (by simp) (by simp), PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right]
  simp only [Category.assoc]
  rfl

/-- `c ⊗ (e ⊙ g)` split by the tensorator, the identity-like `c ⊗ e` removed. -/
theorem xcLS1_u_tensL_unit {C D T : B} {c : C ⟶ C} (κ : c ≅ 𝟙 C) {e : T ⟶ T} (ι : e ≅ 𝟙 T) (g : T ⟶ D) :
    Word.eraseTensL c e g ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod κ ι) ≪≫ (tensorFun B).mapId (C, T)) (𝟙 C ⊗ₘ g) ≪≫ λ_ _ =
      (tensorFun B).map₂Iso (Iso.prod κ (whiskerRightIso ι g ≪≫ λ_ g)) := by
  ext
  simp only [Word.eraseTensL, Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom,
    Iso.refl_hom, Category.assoc, comp_whiskerRight]
  rw [Pseudofunctor.whiskerRight_mapId_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [show κ.hom ×ₘ (ι.hom ▷ g ≫ (λ_ g).hom) =
      ((ρ_ c).inv ×ₘ 𝟙 (e ≫ g)) ≫
        (show (c ×ₘ e) ≫ (𝟙 C ×ₘ g) ⟶ (𝟙 C ×ₘ 𝟙 T) ≫ (𝟙 C ×ₘ g) from (κ.hom ×ₘ ι.hom) ▷ (𝟙 C ×ₘ g)) ≫
        (λ_ (𝟙 C ×ₘ g)).hom from
      Prod.ext (by simp) (by simp), PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right]
  simp only [Category.assoc]
  rfl


/-- `xcLS1_u_eraseE_shape` without the last tensorator. -/
theorem xcLS1_u_eraseE_shape' {P Q R S T : B} {x : P ⟶ R} {p : P ⟶ Q} {y : Q ⟶ R} {w : Q ⟶ S} {q : S ⟶ R} {w₀ : P ⟶ T}
    {p' : T ⟶ S} (L : x ≅ p ≫ y) (E : y ≅ w ≫ q) (U : p ≫ w ≅ w₀ ≫ p') :
    ρ_ x ≪≫ L ≪≫ whiskerLeftIso p E ≪≫ (α_ p w q).symm ≪≫ whiskerRightIso U q ≪≫ α_ w₀ p' q =
      whiskerRightIso L (𝟙 R) ≪≫ squarePaste U (ρ_ y ≪≫ E) := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    whiskerLeft_comp]
  bicategory

theorem xcLS1_u_tensR_unit_symm {C D T : B} {c : C ⟶ C} (κ : c ≅ 𝟙 C) (g : C ⟶ D) {e : T ⟶ T} (ι : e ≅ 𝟙 T) :
    (λ_ (g ⊗ₘ 𝟙 T)).symm ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod κ ι) ≪≫ (tensorFun B).mapId (C, T)).symm (g ⊗ₘ 𝟙 T) ≪≫
        (Word.eraseTensR c g e).symm =
      ((tensorFun B).map₂Iso (Iso.prod (whiskerRightIso κ g ≪≫ λ_ g) ι)).symm := by
  rw [← xcLS1_u_tensR_unit κ g ι]
  ext
  simp

/-- The erase square of `a•_{Z,u,T}` (hole second, `Word.assocInvENat false true false` at `e_Z`, `U_I`, `e_T`) is the
middle 2-unitor read at `a•` (`Word.eraseTriM`) between the unit constraints of the two stations. -/
theorem xcLS1_u_assocInvE_eq {T : B} {e : T ⟶ T} (ι : e ≅ 𝟙 T) :
    (ρ_ _ ≪≫ Word.eraseTensL eZ _ _ ≪≫ whiskerLeftIso _ (Word.eraseTriM Z T) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat eZ (𝟙 (unitObj B)) e) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (Word.eraseTensR _ _ e).symm :
        (eZ ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T)) ≫ 𝟙 (Z ⊗ T) ≅
          assocInv Z (unitObj B) T ≫ (((eZ ⊗ₘ 𝟙 (unitObj B)) ≫ runit Z) ⊗ₘ e)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ιZ (xcLS1_u_unitL ι))) _ ≪≫ (ρ_ _ ≪≫ Word.eraseTriM Z T) ≪≫
        whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (xcLS1_u_unitR ιZ) ι)).symm := by
  rw [xcLS1_u_eraseE_shape, assocInvNat_box ιZ (Iso.refl _) ι, xcLS1_u_squarePaste_unitSwap]
  simp only [Iso.trans_assoc]
  rw [whiskerRightIso_trans_assoc, xcLS1_u_tensL_unit, ← whiskerLeftIso_trans']
  simp only [Iso.trans_assoc]
  rw [xcLS1_u_tensR_unit_symm]
  rfl

/-- The erase square of `a_{u,Z,T}` (hole first, `Word.assocENat true false false` at `U_I`, `e_Z`, `e_T`) is the left
2-unitor between the unit constraints. -/
theorem xcLS1_u_assocE_eq {T : B} {e : T ⟶ T} (ι : e ≅ 𝟙 T) :
    (ρ_ _ ≪≫ Word.eraseTensR _ _ e ≪≫ whiskerLeftIso _ (leftTwoUnitor Z T) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocNat (𝟙 (unitObj B)) eZ e) _ ≪≫ α_ _ _ _ :
        (((𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z) ⊗ₘ e) ≫ 𝟙 (Z ⊗ T) ≅
          assoc (unitObj B) Z T ≫ ((𝟙 (unitObj B) ⊗ₘ (eZ ⊗ₘ e)) ≫ lunit (Z ⊗ T))) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (xcLS1_u_unitL ιZ) ι)) _ ≪≫ (ρ_ _ ≪≫ leftTwoUnitor Z T) ≪≫
        whiskerLeftIso _ (xcLS1_u_unitL ((tensorFun B).map₂Iso (Iso.prod ιZ ι) ≪≫ (tensorFun B).mapId (Z, T))).symm := by
  rw [xcLS1_u_eraseE_shape', assocNat_box (Iso.refl (𝟙 (unitObj B))) ιZ ι, xcLS1_u_squarePaste_unitSwap]
  simp only [Iso.trans_assoc]
  rw [whiskerRightIso_trans_assoc, xcLS1_u_tensR_unit]
  rfl


/-! ### The cores of letters 2 and 4 (coherence) and the generic letter lemmas -/

variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {T : B} {e : T ⟶ T} (ι : e ≅ 𝟙 T)

/-- G4's piece for `a•_{Z,u,T}` in `sinkSlideDownT`: the naturality of `a•` at `(U_Z, F, U_T)` solved along `ε_a` and `μ⁻¹`. -/
abbrev xcLS1_u_K₂ : (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ lunit T) ≅
    assocInv Z (y₁ ⊗ y₂) T ≫ (((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T) ≫ (runit Z ⊗ₘ 𝟙 T)) :=
  whiskerRightIso (varSrcLast (assocCounit Z (unitObj B) T).symm (assocInvNat (𝟙 Z) F (𝟙 T))) (𝟙 Z ⊗ₘ lunit T) ≪≫
    α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (middleTwoUnitor Z T).symm)

/-- G4's piece for `a_{u,Z,T}` in `sinkSlideDownT`: `λ` and the naturality of `a` at `(F, U_Z, U_T)` (without the unit
constraint `tensorIdRight`, which is the station's bridge). -/
abbrev xcLS1_u_K₄ : ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ≫ (lunit Z ⊗ₘ 𝟙 T) ≅
    assoc (y₁ ⊗ y₂) Z T ≫ ((F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ lunit (Z ⊗ T)) :=
  whiskerLeftIso _ (leftTwoUnitor Z T) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat F (𝟙 Z) (𝟙 T)) _ ≪≫ α_ _ _ _

theorem xcLS1_u_C2 : squarePaste (assocInvNat (𝟙 Z) F (𝟙 T)) (ρ_ _ ≪≫ Word.eraseTriM Z T) = ρ_ _ ≪≫ xcLS1_u_K₂ F := by
  ext
  simp only [squarePaste_hom, xcLS1_u_K₂, varSrcLast, Word.eraseTriM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  bicategory

theorem xcLS1_u_C4 : squarePaste (assocNat F (𝟙 Z) (𝟙 T)) (ρ_ _ ≪≫ leftTwoUnitor Z T) = ρ_ _ ≪≫ xcLS1_u_K₄ F := by
  ext
  simp only [squarePaste_hom, xcLS1_u_K₄, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory


/-- The naturality square of `a•` at `(e_Z, F, e_T)` is that at `(U_Z, F, U_T)` conjugated by the removals. -/
theorem xcLS1_u_assocInvNat_conj :
    assocInvNat eZ F e =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ιZ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ι)))) _ ≪≫
        assocInvNat (𝟙 Z) F (𝟙 T) ≪≫
        whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod ιZ (Iso.refl F))) ι)).symm := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [reassoc_of% (assocInvNat_natural ιZ.hom (𝟙 F) ι.hom), ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, prod_comp,
    ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Iso.hom_inv_id, Category.comp_id, ← prod_id,
    PrelaxFunctor.map₂_id, ← prod_id, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-- The naturality square of `a` at `(F, e_Z, e_T)` is that at `(F, U_Z, U_T)` conjugated by the removals. -/
theorem xcLS1_u_assocNat_conj :
    assocNat F eZ e =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ιZ)) ι)) _ ≪≫
        assocNat F (𝟙 Z) (𝟙 T) ≪≫
        whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ((tensorFun B).map₂Iso (Iso.prod ιZ ι)))).symm := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [reassoc_of% (assocNat_natural (𝟙 F) ιZ.hom ι.hom), ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, prod_comp,
    ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Iso.hom_inv_id, Category.comp_id, ← prod_id,
    PrelaxFunctor.map₂_id, ← prod_id, PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-! The station bridges `H_k ≅ V_k` from the sink forms of the hole word (identity-like `e_Z`, `e_T`) to G4's (`U_Z`, `U_T`):
the second factor first, then the first. -/

abbrev xcLS1_u_β₁ : (eZ ⊗ₘ (F ⊗ₘ e)) ≫ (eZ ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T)) ≅ (𝟙 Z ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 Z ⊗ₘ lunit T) :=
  whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod ιZ (xcLS1_u_unitL ι))) ≪≫
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ιZ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ι)))) _

abbrev xcLS1_u_β₂ : ((eZ ⊗ₘ F) ⊗ₘ e) ≫ (((eZ ⊗ₘ 𝟙 (unitObj B)) ≫ runit Z) ⊗ₘ e) ≅ ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T) ≫ (runit Z ⊗ₘ 𝟙 T) :=
  whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (xcLS1_u_unitR ιZ) ι)) ≪≫
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod ιZ (Iso.refl F))) ι)) _

abbrev xcLS1_u_β₃ : ((F ⊗ₘ eZ) ⊗ₘ e) ≫ (((𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z) ⊗ₘ e) ≅ ((F ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 T) ≫ (lunit Z ⊗ₘ 𝟙 T) :=
  whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (xcLS1_u_unitL ιZ) ι)) ≪≫
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ιZ)) ι)) _

abbrev xcLS1_u_β₄ : (F ⊗ₘ (eZ ⊗ₘ e)) ≫ ((𝟙 (unitObj B) ⊗ₘ (eZ ⊗ₘ e)) ≫ lunit (Z ⊗ T)) ≅
    (F ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ lunit (Z ⊗ T) :=
  whiskerLeftIso _ (xcLS1_u_unitL ((tensorFun B).map₂Iso (Iso.prod ιZ ι) ≪≫ (tensorFun B).mapId (Z, T))) ≪≫
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ((tensorFun B).map₂Iso (Iso.prod ιZ ι)))) _

/-- **Letter 2**: the square of `a•_{Z,u,T}` (transport pasted with the unit removal) is G4's `xcLS1_u_K₂` between the
station bridges. -/
theorem xcLS1_u_K2 :
    squarePaste (assocInvNat eZ F e)
        (ρ_ _ ≪≫ Word.eraseTensL eZ _ _ ≪≫ whiskerLeftIso _ (Word.eraseTriM Z T) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (assocInvNat eZ (𝟙 (unitObj B)) e) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (Word.eraseTensR _ _ e).symm) =
      whiskerRightIso (xcLS1_u_β₁ ιZ F ι) _ ≪≫ ρ_ _ ≪≫ xcLS1_u_K₂ F ≪≫ whiskerLeftIso _ (xcLS1_u_β₂ ιZ F ι).symm := by
  rw [xcLS1_u_assocInvE_eq ιZ ι, xcLS1_u_assocInvNat_conj ιZ F ι, xcLS1_u_squarePaste_conj_lower,
    xcLS1_u_squarePaste_conj_upper, xcLS1_u_C2]
  ext
  simp only [xcLS1_u_β₁, xcLS1_u_β₂, xcLS1_u_β₃, xcLS1_u_β₄, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]

/-- **Letter 4**: the square of `a_{u,Z,T}` is G4's `xcLS1_u_K₄` between the station bridges. -/
theorem xcLS1_u_K4 :
    squarePaste (assocNat F eZ e)
        (ρ_ _ ≪≫ Word.eraseTensR _ _ e ≪≫ whiskerLeftIso _ (leftTwoUnitor Z T) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (assocNat (𝟙 (unitObj B)) eZ e) _ ≪≫ α_ _ _ _) =
      whiskerRightIso (xcLS1_u_β₃ ιZ F ι) _ ≪≫ ρ_ _ ≪≫ xcLS1_u_K₄ F ≪≫ whiskerLeftIso _ (xcLS1_u_β₄ ιZ F ι).symm := by
  rw [xcLS1_u_assocE_eq ιZ ι, xcLS1_u_assocNat_conj ιZ F ι, xcLS1_u_squarePaste_conj_lower,
    xcLS1_u_squarePaste_conj_upper, xcLS1_u_C4]
  ext
  simp only [xcLS1_u_β₁, xcLS1_u_β₂, xcLS1_u_β₃, xcLS1_u_β₄, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, comp_whiskerRight, whiskerLeft_comp]


/-! ### Letter 3, generic: the idle strands `e_Z`, `e_T` -/

/-- `whiskerNatRight n e` for an identity-like `e` is `whiskerNatRight n U_T` between the removals (`whiskerNatRight_conj_strand`). -/
theorem xcLS1_u_whiskerNatRight_strand {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) :
    whiskerNatRight n e =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl x) ι)) _ ≪≫ whiskerNatRight n (𝟙 T) ≪≫
        whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl y) ι)).symm := by
  rw [← Iso.trans_assoc, whiskerNatRight_conj_strand n ι]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id,
    PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-- `braidNat e_Z F` is `braidNat U_Z F` between the removals (`braidNat_conj₁`). -/
theorem xcLS1_u_braidNat_conj :
    braidNat eZ F =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ιZ (Iso.refl F))) _ ≪≫ braidNat (𝟙 Z) F ≪≫
        whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ιZ)).symm := by
  rw [← Iso.trans_assoc, braidNat_conj₁ ιZ F]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.hom_inv_id, Category.comp_id, ← prod_id,
    PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id]

/-- The pair of tensorators around `(a ⊙ c) ⊗ U_T` composed with the identity letter: the unit constraint of the identity
strand and the right unitor. -/
theorem xcLS1_u_bridge₂' {P X Y : B} (a : P ⟶ X) (c : X ⟶ Y) (T : B) {q : P ⊗ T ⟶ Y ⊗ T}
    (r : (a ⊗ₘ 𝟙 T) ≫ (c ⊗ₘ 𝟙 T) ≅ q) :
    whiskerRightIso (tensorRightComp a c T) (𝟙 Y ⊗ₘ 𝟙 T) ≪≫ tensorRightComp (a ≫ c) (𝟙 Y) T ≪≫ trWhisk (ρ_ (a ≫ c)) T ≪≫
        (tensorRightComp a c T).symm ≪≫ r =
      whiskerLeftIso ((a ⊗ₘ 𝟙 T) ≫ (c ⊗ₘ 𝟙 T)) ((tensorFun B).mapId (Y, T)) ≪≫ ρ_ _ ≪≫ r := by
  rw [← Iso.trans_assoc (tensorRightComp (a ≫ c) (𝟙 Y) T), xcLS1_u_tRC_unit_right]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc]

/-- The whiskerings of two factors commute (`whisker_exchange`, iso form). -/
theorem xcLS1_u_wLwR {X Y Z' : B} {a a' : X ⟶ Y} {b b' : Y ⟶ Z'} (v : a ≅ a') (u : b ≅ b') :
    whiskerLeftIso a u ≪≫ whiskerRightIso v b' = whiskerRightIso v b ≪≫ whiskerLeftIso a' u := by
  ext
  simp [whisker_exchange]

/-- The station-2 bridge as it arises from the braid letter (the removal of `e_T` first, then the constraints of the braid's
strands) is `xcLS1_u_β₂`. -/
theorem xcLS1_u_β₂_eq :
    ((whiskerLeftIso ((eZ ⊗ₘ F) ⊗ₘ e) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl ((eZ ⊗ₘ 𝟙 (unitObj B)) ≫ runit Z)) ι)) ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (eZ ⊗ₘ F)) ι)) _) ≪≫
        whiskerLeftIso ((eZ ⊗ₘ F) ⊗ₘ 𝟙 T) (trWhisk (xcLS1_u_unitR ιZ) T)) ≪≫
        whiskerRightIso (trWhisk ((tensorFun B).map₂Iso (Iso.prod ιZ (Iso.refl F))) T) (runit Z ⊗ₘ 𝟙 T) =
      xcLS1_u_β₂ ιZ F ι := by
  ext
  simp only [xcLS1_u_β₂, trWhisk, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp,
    ← PrelaxFunctor.map₂_comp, prod_comp, prod_comp]
  simp

/-- The station-3 bridge as it arises from the braid letter is `xcLS1_u_β₃⁻¹`. -/
theorem xcLS1_u_β₃_eq :
    ((whiskerRightIso (trWhisk ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ιZ)).symm T) (lunit Z ⊗ₘ 𝟙 T) ≪≫
        whiskerLeftIso ((F ⊗ₘ eZ) ⊗ₘ 𝟙 T) (trWhisk (xcLS1_u_unitL ιZ).symm T)) ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (F ⊗ₘ eZ)) ι)).symm _) ≪≫
        whiskerLeftIso ((F ⊗ₘ eZ) ⊗ₘ e)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl ((𝟙 (unitObj B) ⊗ₘ eZ) ≫ lunit Z)) ι)).symm =
      (xcLS1_u_β₃ ιZ F ι).symm := by
  ext
  simp only [xcLS1_u_β₃, trWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp,
    ← PrelaxFunctor.map₂_comp, prod_comp, prod_comp]
  simp

/-- **Letter 3**: the square of `b_{Z,u} ▷ T` is G4's `trComp₂₃ (sinkSlideDown F Z) T` between the station bridges. -/
theorem xcLS1_u_K3' :
    squarePaste (whiskerNatRight (braidNat eZ F) e)
        (whiskerNatRight (ρ_ _ ≪≫ whiskerLeftIso _ (braidUnitZetaIso Z).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (braidNat eZ (𝟙 (unitObj B))) _ ≪≫ α_ _ _ _) e) =
      whiskerRightIso (xcLS1_u_β₂ ιZ F ι) _ ≪≫ whiskerLeftIso _ ((tensorFun B).mapId (Z, T)) ≪≫ ρ_ _ ≪≫
        trComp₂₃ (sinkSlideDown F Z) T ≪≫ whiskerLeftIso _ (xcLS1_u_β₃ ιZ F ι).symm := by
  rw [xcLS1_u_whiskerNatRight_strand ι, xcLS1_u_whiskerNatRight_strand ι, xcLS1_u_squarePaste_conj_lower,
    xcLS1_u_squarePaste_conj_upper, xcLS1_u_braidE_eq ιZ, xcLS1_u_braidNat_conj ιZ F, whiskerNatRight_conj_edges',
    whiskerNatRight_conj_edges', xcLS1_u_squarePaste_conj_lower, xcLS1_u_squarePaste_conj_upper,
    xcLS1_u_squarePaste_whiskerNatRight, xcLS1_u_core3, xcLS1_u_whiskerNatRight_ssd]
  simp only [Iso.trans_assoc]
  rw [xcLS1_u_bridge₂', whiskerRightIso_trans_assoc, whiskerRightIso_trans_assoc, whiskerRightIso_trans_assoc,
    xcLS1_u_β₂_eq, whiskerLeftIso_trans_assoc, Iso.self_symm_id, whiskerLeftIso_refl', Iso.refl_trans,
    whiskerLeftIso_trans_assoc, whiskerLeftIso_trans_assoc, ← whiskerLeftIso_trans', xcLS1_u_β₃_eq]
  rfl


/-! ### Letter 1: the associator `a•_{z₁,z₂,u⊗R}` -/

section Letter1
variable (z₁ z₂ : B)

/-- The head bridge: `tlComp₂₁` of the tensorator and the sink's form is `xcLS1_tSinkD2`. -/
theorem xcLS1_u_head_eq :
    tlComp₂₁ z₁ (tensorLeftComp z₂ (F ⊗ₘ e) ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T)) ≪≫
        tlWhisk z₁ (tlWhisk z₂ (TwoDualizableData.xcLS1_tSinkBr F e ι)) =
      TwoDualizableData.xcLS1_tSinkD2 z₁ z₂ F e ι := by
  simp only [tlComp₂₁, TwoDualizableData.xcLS1_tSinkD2, TwoDualizableData.xcLS1_tSinkD1, Iso.trans_assoc]
  congr 1
  ext
  simp only [Iso.trans_hom, tlWhisk, tlIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp, prod_comp, Category.comp_id]

/-- A whiskered `⊗`-image of a 2-cell passes the inverse tensorator into `⊗` of the whiskered 2-cell (`map₂_whisker_right`,
`map₂_whisker_left`; `hom` level, with a continuation). -/
theorem xcLS1_u_map₂_wR_mapComp {P Q R : B × B} {f f' : P ⟶ Q} (η : f ⟶ f') (g : Q ⟶ R)
    {Y : (tensorFun B).obj P ⟶ (tensorFun B).obj R} (k : (tensorFun B).map (f' ≫ g) ⟶ Y) :
    (tensorFun B).map₂ η ▷ (tensorFun B).map g ≫ ((tensorFun B).mapComp f' g).inv ≫ k =
      ((tensorFun B).mapComp f g).inv ≫ (tensorFun B).map₂ (η ▷ g) ≫ k := by
  rw [Pseudofunctor.map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem xcLS1_u_map₂_wL_mapComp {P Q R : B × B} (f : P ⟶ Q) {g g' : Q ⟶ R} (η : g ⟶ g')
    {Y : (tensorFun B).obj P ⟶ (tensorFun B).obj R} (k : (tensorFun B).map (f ≫ g') ⟶ Y) :
    (tensorFun B).map f ◁ (tensorFun B).map₂ η ≫ ((tensorFun B).mapComp f g').inv ≫ k =
      ((tensorFun B).mapComp f g).inv ≫ (tensorFun B).map₂ (f ◁ η) ≫ k := by
  rw [Pseudofunctor.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The station-1 bridge of letter 1 (the unit constraints of `U_{z₁} ⊗ U_{z₂}`, the tensorator of `U_Z ⊗ −` and the sink's
form) is `xcLS1_u_β₁` with the tensorator of the sink. -/
theorem xcLS1_u_β₁_eq :
    whiskerRightIso (tensorIdLeft z₁ z₂ (F ⊗ₘ e)) _ ≪≫
        whiskerLeftIso _ (tensorIdLeft z₁ z₂ ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T)) ≪≫
        tensorLeftComp (z₁ ⊗ z₂) (F ⊗ₘ e) ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T) ≪≫
        tlWhisk (z₁ ⊗ z₂) (TwoDualizableData.xcLS1_tSinkBr F e ι) =
      xcLS1_u_β₁ ((tensorFun B).mapId (z₁, z₂)) F ι ≪≫ tensorLeftComp (z₁ ⊗ z₂) (F ⊗ₘ 𝟙 T) (lunit T) := by
  ext
  simp only [xcLS1_u_β₁, tensorIdLeft, tensorLeftComp, tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [xcLS1_u_map₂_wL_mapComp, xcLS1_u_map₂_wR_mapComp, xcLS1_u_map₂_wR_mapComp, xcLS1_u_map₂_wL_mapComp]
  simp only [← PrelaxFunctor.map₂_comp, Category.assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · simp
    have h := whisker_exchange ((tensorFun B).mapId (z₁, z₂)).hom ((tensorFun B).mapId (z₁, z₂)).hom
    rw [whiskerRight_id, id_whiskerLeft, congrArg Iso.inv (Iso.ext (unitors_equal (a := z₁ ⊗ z₂)))] at h
    rw [← cancel_mono (((tensorFun B).mapId (z₁, z₂)).hom ≫ (ρ_ (𝟙 (z₁ ⊗ z₂))).inv)]
    simp only [Category.assoc] at h ⊢
    exact h.symm
  · simp [TwoDualizableData.xcLS1_tSinkBr, xcLS1_u_unitL]
    simp only [whisker_exchange_assoc, whisker_exchange, Category.assoc]
    rw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc]

/-- `xcLS1_u_β₁_eq` for the inverses. -/
theorem xcLS1_u_β₁_eq' :
    (tensorLeftComp (z₁ ⊗ z₂) (F ⊗ₘ 𝟙 T) (lunit T)).symm ≪≫ (xcLS1_u_β₁ ((tensorFun B).mapId (z₁, z₂)) F ι).symm =
      (tlWhisk (z₁ ⊗ z₂) (TwoDualizableData.xcLS1_tSinkBr F e ι)).symm ≪≫
        (tensorLeftComp (z₁ ⊗ z₂) (F ⊗ₘ e) ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T)).symm ≪≫
        (whiskerLeftIso _ (tensorIdLeft z₁ z₂ ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T))).symm ≪≫
        (whiskerRightIso (tensorIdLeft z₁ z₂ (F ⊗ₘ e)) _).symm := by
  rw [← Iso.trans_symm, ← xcLS1_u_β₁_eq F ι z₁ z₂]
  simp only [Iso.trans_symm, Iso.trans_assoc]

/-- **Letter 1, hole side**: the pasted square of `a•_{z₁,z₂,u⊗R}` (transport and unit removal) is `slotKappaInv` at the
sink form between the head bridge `xcLS1_tSinkD2` and the station-1 bridge (`slotKappaInv_comp`, `slotKappaInv_conj`). -/
theorem xcLS1_u_K1 :
    squarePaste (assocInvNat (𝟙 z₁) (𝟙 z₂) (F ⊗ₘ e)) (assocInvNat (𝟙 z₁) (𝟙 z₂) ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T)) =
      whiskerRightIso (TwoDualizableData.xcLS1_tSinkD2 z₁ z₂ F e ι) _ ≪≫ slotKappaInv z₁ z₂ ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫
        whiskerLeftIso _ (tensorLeftComp (z₁ ⊗ z₂) (F ⊗ₘ 𝟙 T) (lunit T)).symm ≪≫
        whiskerLeftIso _ (xcLS1_u_β₁ ((tensorFun B).mapId (z₁, z₂)) F ι).symm := by
  rw [← xcLS1_u_head_eq, ← whiskerLeftIso_trans', xcLS1_u_β₁_eq',
    slotKappaInv_conj z₁ z₂ (TwoDualizableData.xcLS1_tSinkBr F e ι), slotKappaInv_comp,
    show slotKappaInv z₁ z₂ (F ⊗ₘ e) = assocInvNat (𝟙 z₁) (𝟙 z₂) (F ⊗ₘ e) ≪≫
      whiskerLeftIso _ (tensorIdLeft z₁ z₂ (F ⊗ₘ e)) from rfl,
    show slotKappaInv z₁ z₂ ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T) = assocInvNat (𝟙 z₁) (𝟙 z₂) ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit T) ≪≫
      whiskerLeftIso _ (tensorIdLeft z₁ z₂ _) from rfl,
    xcLS1_u_squarePaste_conj_lower', xcLS1_u_squarePaste_conj_upper']
  ext
  simp only [tlComp₂₁, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.trans_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc,
    inv_hom_whiskerRight_assoc]
  simp only [← whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight, whiskerLeft_id,
    Category.comp_id]

end Letter1


/-- **Letter 1, G4 side**: the first piece of `slideUnder₂T` (the counit of `a` inserted, the naturality of `a` at
`(U_{z₁}, U_{z₂}, G)` and the unit constraint) is the naturality of `a•` (`slotKappaInv z₁ z₂ G`) with the counit on the
other side (`assocCounit_carry`). -/
theorem xcLS1_u_G1 (z₁ z₂ : B) {R R' : B} (G : R ⟶ R') :
    (λ_ _).symm ≪≫ whiskerRightIso (assocCounit z₁ z₂ R).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv z₁ z₂ R)
          ((assocNat (𝟙 z₁) (𝟙 z₂) G).symm ≪≫ whiskerRightIso (tensorIdLeft z₁ z₂ G) (assoc z₁ z₂ R')) =
      (ρ_ _).symm ≪≫ whiskerLeftIso _ (assocCounit z₁ z₂ R').symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (slotKappaInv z₁ z₂ G) (assoc z₁ z₂ R') ≪≫ α_ _ _ _ := by
  ext
  simp only [slotKappaInv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  rw [← reassoc_of% (assocCounit_carry (𝟙 z₁) (𝟙 z₂) G)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  rw [← associator_inv_naturality_middle_assoc, Iso.inv_hom_id, Category.comp_id]


/-! ### Letter 5: `u ◁ a_{z₁,z₂,R}`, a450e's hole-free shape -/

/-- The removal of the idle pair's identity box `U_{z₁} ⊗ U_{z₂}` in the shape of `Obj.homIdIso` (the trivial constraints of
the two atoms, then the unit constraint of `⊗`). -/
abbrev xcLS1_u_ιZ₀ (z₁ z₂ : B) : (𝟙 z₁ ⊗ₘ 𝟙 z₂) ≅ 𝟙 (z₁ ⊗ z₂) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 z₁)) (Iso.refl (𝟙 z₂))) ≪≫ (tensorFun B).mapId (z₁, z₂)

theorem xcLS1_u_ιZ₀_eq (z₁ z₂ : B) : xcLS1_u_ιZ₀ z₁ z₂ = (tensorFun B).mapId (z₁, z₂) := by
  ext
  simp only [xcLS1_u_ιZ₀, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [show (𝟙 (𝟙 z₁) ×ₘ 𝟙 (𝟙 z₂) : (𝟙 z₁, 𝟙 z₂) ⟶ (𝟙 z₁, 𝟙 z₂)) = 𝟙 _ from rfl, PrelaxFunctor.map₂_id, Category.id_comp]

/-- The removals of the stations around letter 5 (`Obj.homIdIso` of `(z₁ ⊗ z₂) ⊗ R` and of `z₁ ⊗ (z₂ ⊗ R)`). -/
abbrev xcLS1_u_ι₄ (z₁ z₂ : B) : (𝟙 z₁ ⊗ₘ 𝟙 z₂) ⊗ₘ e ≅ 𝟙 ((z₁ ⊗ z₂) ⊗ T) :=
  (tensorFun B).map₂Iso (Iso.prod (xcLS1_u_ιZ₀ z₁ z₂) ι) ≪≫ (tensorFun B).mapId (z₁ ⊗ z₂, T)

abbrev xcLS1_u_ι₅ (z₁ z₂ : B) : 𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ e) ≅ 𝟙 (z₁ ⊗ (z₂ ⊗ T)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 z₁))
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 z₂)) ι) ≪≫ (tensorFun B).mapId (z₂, T))) ≪≫
    (tensorFun B).mapId (z₁, z₂ ⊗ T)

/-- **Letter 5**: the square of `u ◁ a_{z₁,z₂,R}` is a450e's hole-free shape at `g = a_{z₁,z₂,T}` (the naturality of `a` at the
identity-like strands is the unit swap, `assocNat_box`). -/
theorem xcLS1_u_K5 (z₁ z₂ : B) :
    squarePaste (whiskerNatLeft F (assocNat (𝟙 z₁) (𝟙 z₂) e))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (assoc z₁ z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (assocNat (𝟙 z₁) (𝟙 z₂) e)) _ ≪≫ α_ _ _ _) =
      squarePaste (whiskerNatLeft F (unitSwapIso (xcLS1_u_ι₄ ι z₁ z₂) (xcLS1_u_ι₅ ι z₁ z₂) (assoc z₁ z₂ T)))
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (assoc z₁ z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_u_ι₄ ι z₁ z₂) (xcLS1_u_ι₅ ι z₁ z₂) (assoc z₁ z₂ T))) _ ≪≫
          α_ _ _ _) := by
  rw [assocNat_box (Iso.refl (𝟙 z₁)) (Iso.refl (𝟙 z₂)) ι]


/-! ### G4's slide as a square chain -/

section Assembly
variable (z₁ z₂ : B)

/-- G4's piece for letter 1 as a square at the sink's form: `slotKappaInv` and the tensorator of `U_Z ⊗ −`. -/
abbrev xcLS1_u_K₁' : (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((F ⊗ₘ 𝟙 T) ≫ lunit T))) ≫ assocInv z₁ z₂ T ≅
    assocInv z₁ z₂ ((y₁ ⊗ y₂) ⊗ T) ≫ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ lunit T)) :=
  slotKappaInv z₁ z₂ ((F ⊗ₘ 𝟙 T) ≫ lunit T) ≪≫ whiskerLeftIso _ (tensorLeftComp (z₁ ⊗ z₂) (F ⊗ₘ 𝟙 T) (lunit T)).symm

abbrev xcLS1_u_K₂' : ((𝟙 (z₁ ⊗ z₂) ⊗ₘ (F ⊗ₘ 𝟙 T)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ lunit T)) ≫ 𝟙 ((z₁ ⊗ z₂) ⊗ T) ≅
    assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T ≫ (((𝟙 (z₁ ⊗ z₂) ⊗ₘ F) ⊗ₘ 𝟙 T) ≫ (runit (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) :=
  ρ_ _ ≪≫ xcLS1_u_K₂ F

abbrev xcLS1_u_K₃' : (((𝟙 (z₁ ⊗ z₂) ⊗ₘ F) ⊗ₘ 𝟙 T) ≫ (runit (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≅
    (braid (z₁ ⊗ z₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ (((F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T) ≫ (lunit (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) :=
  whiskerLeftIso _ ((tensorFun B).mapId (z₁ ⊗ z₂, T)) ≪≫ ρ_ _ ≪≫ trComp₂₃ (sinkSlideDown F (z₁ ⊗ z₂)) T

abbrev xcLS1_u_K₄' : (((F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T) ≫ (lunit (z₁ ⊗ z₂) ⊗ₘ 𝟙 T)) ≫ 𝟙 ((z₁ ⊗ z₂) ⊗ T) ≅
    assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T ≫ ((F ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ T)) ≫ lunit ((z₁ ⊗ z₂) ⊗ T)) :=
  ρ_ _ ≪≫ xcLS1_u_K₄ F ≪≫ whiskerLeftIso _ (whiskerRightIso (tensorIdRight F (z₁ ⊗ z₂) T) _)

/-- a450e's hole-free square of letter 5 at the removals `xcLS1_u_ι₄`, `xcLS1_u_ι₅`. -/
abbrev xcLS1_u_SQ₅ :=
  squarePaste (whiskerNatLeft F (unitSwapIso (xcLS1_u_ι₄ ι z₁ z₂) (xcLS1_u_ι₅ ι z₁ z₂) (assoc z₁ z₂ T)))
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (assoc z₁ z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (unitSwapIso (xcLS1_u_ι₄ ι z₁ z₂) (xcLS1_u_ι₅ ι z₁ z₂) (assoc z₁ z₂ T))) _ ≪≫
      α_ _ _ _)

abbrev xcLS1_u_K₅' : ((F ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ T)) ≫ lunit ((z₁ ⊗ z₂) ⊗ T)) ≫ assoc z₁ z₂ T ≅
    (𝟙 (y₁ ⊗ y₂) ⊗ₘ assoc z₁ z₂ T) ≫ ((F ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ T))) ≫ lunit (z₁ ⊗ (z₂ ⊗ T))) :=
  whiskerRightIso (TwoDualizableData.xcLS1_tSinkBr F _ (xcLS1_u_ι₄ ι z₁ z₂)).symm _ ≪≫ xcLS1_u_SQ₅ F ι z₁ z₂ ≪≫
    whiskerLeftIso _ (TwoDualizableData.xcLS1_tSinkBr F _ (xcLS1_u_ι₅ ι z₁ z₂))

/-! The words of the slide (the pair `y₁ y₂` of the sink and the idle pair `z₁ z₂` as atoms, the rest `T` as one atom, as in
`slideUnder₂TRebr`): the hole word's letters in G4's shape filled by the pair, G4's `s1^Z`, the erased chain. -/

/-- `(y₁ ⊗ y₂)` and `(z₁ ⊗ z₂)` as tensor words. -/
abbrev xcLS1_u_wY (y₁ y₂ : B) : Obj B := (Obj.atom y₁).tensor (Obj.atom y₂)
abbrev xcLS1_u_wZ (z₁ z₂ : B) : Obj B := (Obj.atom z₁).tensor (Obj.atom z₂)

/-- The sink's associator under the idle pair, `U_{z₁} ⊗ (U_{z₂} ⊗ a•_{y₁,y₂,T})` (`xcLS1_tAIn`'s shape). -/
abbrev xcLS1_u_wP (y₁ y₂ z₁ z₂ T : B) := Word.whiskerL (Obj.atom z₁) (Word.whiskerL (Obj.atom z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T)))

/-- The five letters of the slide's hole word in G4's shape, filled by the pair (right-nested). -/
abbrev xcLS1_u_wM (y₁ y₂ z₁ z₂ T : B) :=
  Word.comp (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((xcLS1_u_wY y₁ y₂).tensor (Obj.atom T)))
    (Word.comp (Word.assocInv (xcLS1_u_wZ z₁ z₂) (xcLS1_u_wY y₁ y₂) (Obj.atom T))
      (Word.comp (Word.whiskerR (Word.braid (xcLS1_u_wZ z₁ z₂) (xcLS1_u_wY y₁ y₂)) (Obj.atom T))
        (Word.comp (Word.assoc (xcLS1_u_wY y₁ y₂) (xcLS1_u_wZ z₁ z₂) (Obj.atom T))
          (Word.whiskerL (xcLS1_u_wY y₁ y₂) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T))))))

/-- G4's `s1^Z` (the target word of `slideUnder₂TRebr`). -/
abbrev xcLS1_u_wS1Z (y₁ y₂ z₁ z₂ T : B) :=
  Word.comp (Word.comp (Word.comp (Word.comp (xcLS1_u_wP y₁ y₂ z₁ z₂ T)
    (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((xcLS1_u_wY y₁ y₂).tensor (Obj.atom T))))
    (Word.assocInv (xcLS1_u_wZ z₁ z₂) (xcLS1_u_wY y₁ y₂) (Obj.atom T)))
    (Word.whiskerR (Word.braid (xcLS1_u_wZ z₁ z₂) (xcLS1_u_wY y₁ y₂)) (Obj.atom T)))
    (Word.comp (Word.assoc (xcLS1_u_wY y₁ y₂) (xcLS1_u_wZ z₁ z₂) (Obj.atom T))
      (Word.comp (Word.assoc (Obj.atom y₁) (Obj.atom y₂) ((xcLS1_u_wZ z₁ z₂).tensor (Obj.atom T)))
        (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T))))))

/-- The erased chain of the slide's letters: `a•_{z₁,z₂,T} ⊙ U ⊙ (U ▷ T) ⊙ U ⊙ a_{z₁,z₂,T}`. -/
abbrev xcLS1_u_wE (z₁ z₂ T : B) :=
  Word.comp (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T))
    (Word.comp (Word.id ((xcLS1_u_wZ z₁ z₂).tensor (Obj.atom T)))
      (Word.comp (Word.whiskerR (Word.id (xcLS1_u_wZ z₁ z₂)) (Obj.atom T))
        (Word.comp (Word.id ((xcLS1_u_wZ z₁ z₂).tensor (Obj.atom T))) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T)))))

/-- The bookkeeping of the erased chain, `U ≅ a• ⊙ U ⊙ (U ▷ T) ⊙ U ⊙ a`. -/
abbrev xcLS1_u_E₀ (z₁ z₂ T : B) : 𝟙 (z₁ ⊗ (z₂ ⊗ T)) ≅ (xcLS1_u_wE z₁ z₂ T).eval :=
  rebr (Word.id ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (Obj.atom T)))) (xcLS1_u_wE z₁ z₂ T)

/-- The bookkeeping of the filled chain under the sink's associator against G4's `s1^Z` and the sink's associator at the end. -/
abbrev xcLS1_u_Rfin (y₁ y₂ z₁ z₂ T : B) : (Word.comp (xcLS1_u_wP y₁ y₂ z₁ z₂ T) (xcLS1_u_wM y₁ y₂ z₁ z₂ T)).eval ≅
    (Word.comp (xcLS1_u_wS1Z y₁ y₂ z₁ z₂ T)
      (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (Obj.atom T))))).eval :=
  rebr _ _

/-- The source word of `slideUnder₂TRebr` (the slide's chain as `sinkSlideDownT` produces it). -/
abbrev xcLS1_u_wSrc (y₁ y₂ z₁ z₂ T : B) :=
  Word.comp (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom T))))
    (Word.comp (Word.comp (Word.whiskerL (xcLS1_u_wZ z₁ z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T)))
      (Word.comp (Word.assocInv (xcLS1_u_wZ z₁ z₂) (xcLS1_u_wY y₁ y₂) (Obj.atom T))
        (Word.comp (Word.whiskerR (Word.braid (xcLS1_u_wZ z₁ z₂) (xcLS1_u_wY y₁ y₂)) (Obj.atom T))
          (Word.assoc (xcLS1_u_wY y₁ y₂) (xcLS1_u_wZ z₁ z₂) (Obj.atom T)))))
      (Word.comp (Word.assoc (Obj.atom y₁) (Obj.atom y₂) ((xcLS1_u_wZ z₁ z₂).tensor (Obj.atom T)))
        (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T))))))

/-- The formal cell of the erased chain: the counit of `a`, the unitors and the unit constraint of the identity strand. -/
def xcLS1_u_cellE (z₁ z₂ T : B) :
    Cell (Word.id ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (Obj.atom T)))) (xcLS1_u_wE z₁ z₂ T) :=
  Cell.trans (Cell.symm (Cell.assocCounit (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T)))
    (Cell.compL (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T))
      (Cell.trans (Cell.symm (Cell.idComp _))
        (Cell.compL (Word.id _)
          (Cell.trans (Cell.symm (Cell.idComp _))
            (Cell.trans (Cell.compR (Cell.symm (Cell.whiskerRId (xcLS1_u_wZ z₁ z₂) (Obj.atom T))) _)
              (Cell.compL (Word.whiskerR (Word.id (xcLS1_u_wZ z₁ z₂)) (Obj.atom T)) (Cell.symm (Cell.idComp _))))))))

/-- The formal cell of the tail of the filled chain: the bookkeeping of the last letter (unit of `a` at
`(y₁, y₂, (z₁ ⊗ z₂) ⊗ T)`, `κ` of `a_{z₁,z₂,T}` past `a•_{y₁,y₂,−}`) under the first four letters, then the reassociation to
the source of `slideUnder₂TRebr` with the sink's associator. -/
def xcLS1_u_cellC (y₁ y₂ z₁ z₂ T : B) :
    Cell (Word.comp (Word.whiskerL (xcLS1_u_wZ z₁ z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T)))
        (Word.comp (Word.assocInv (xcLS1_u_wZ z₁ z₂) (xcLS1_u_wY y₁ y₂) (Obj.atom T))
          (Word.comp (Word.whiskerR (Word.braid (xcLS1_u_wZ z₁ z₂) (xcLS1_u_wY y₁ y₂)) (Obj.atom T))
            (Word.comp (Word.assoc (xcLS1_u_wY y₁ y₂) (xcLS1_u_wZ z₁ z₂) (Obj.atom T))
              (Word.whiskerL (xcLS1_u_wY y₁ y₂) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T)))))))
      (Word.comp (Word.comp (Word.comp (Word.whiskerL (xcLS1_u_wZ z₁ z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T)))
          (Word.comp (Word.assocInv (xcLS1_u_wZ z₁ z₂) (xcLS1_u_wY y₁ y₂) (Obj.atom T))
            (Word.comp (Word.whiskerR (Word.braid (xcLS1_u_wZ z₁ z₂) (xcLS1_u_wY y₁ y₂)) (Obj.atom T))
              (Word.assoc (xcLS1_u_wY y₁ y₂) (xcLS1_u_wZ z₁ z₂) (Obj.atom T)))))
        (Word.comp (Word.assoc (Obj.atom y₁) (Obj.atom y₂) ((xcLS1_u_wZ z₁ z₂).tensor (Obj.atom T)))
          (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T))))))
        (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (Obj.atom T))))) :=
  let a₁ := Obj.atom (B := B) y₁; let a₂ := Obj.atom (B := B) y₂; let c₁ := Obj.atom (B := B) z₁
  let c₂ := Obj.atom (B := B) z₂; let t := Obj.atom (B := B) T
  let Y := xcLS1_u_wY y₁ y₂; let Zw := xcLS1_u_wZ z₁ z₂
  let m₂ := Word.assocInv Zw Y t; let m₃ := Word.whiskerR (Word.braid Zw Y) t; let m₄ := Word.assoc Y Zw t
  let m₅ := Word.whiskerL Y (Word.assoc c₁ c₂ t)
  let n₆ := Word.assoc a₁ a₂ (Zw.tensor t); let n₇ := Word.whiskerL a₁ (Word.whiskerL a₂ (Word.assoc c₁ c₂ t))
  let aR := Word.assocInv a₁ a₂ (c₁.tensor (c₂.tensor t))
  let wZa := Word.whiskerL Zw (Word.assocInv a₁ a₂ t)
  -- D : m₅ ≅ (n₆ ⊙ n₇) ⊙ aR
  let D : Cell m₅ ((n₆.comp n₇).comp aR) :=
    Cell.trans (Cell.symm (Cell.idComp m₅))
      (Cell.trans (Cell.compR (Cell.assocUnit a₁ a₂ (Zw.tensor t)) m₅)
        (Cell.trans (Cell.compAssoc n₆ (Word.assocInv a₁ a₂ (Zw.tensor t)) m₅)
          (Cell.trans (Cell.compL n₆ (Cell.symm (Cell.assocInvNatR a₁ a₂ (Word.assoc c₁ c₂ t))))
            (Cell.symm (Cell.compAssoc n₆ n₇ aR)))))
  Cell.trans (Cell.compL wZa (Cell.compL m₂ (Cell.compL m₃ (Cell.compL m₄ D))))
    (Cell.trans (Cell.compL wZa (Cell.compL m₂ (Cell.compL m₃ (Cell.symm (Cell.compAssoc m₄ (n₆.comp n₇) aR)))))
      (Cell.trans (Cell.compL wZa (Cell.compL m₂ (Cell.symm (Cell.compAssoc m₃ (m₄.comp (n₆.comp n₇)) aR))))
        (Cell.trans (Cell.compL wZa (Cell.compL m₂ (Cell.compR (Cell.symm (Cell.compAssoc m₃ m₄ (n₆.comp n₇))) aR)))
          (Cell.trans (Cell.compL wZa (Cell.symm (Cell.compAssoc m₂ ((m₃.comp m₄).comp (n₆.comp n₇)) aR)))
            (Cell.trans (Cell.compL wZa (Cell.compR (Cell.symm (Cell.compAssoc m₂ (m₃.comp m₄) (n₆.comp n₇))) aR))
              (Cell.trans (Cell.symm (Cell.compAssoc wZa ((m₂.comp (m₃.comp m₄)).comp (n₆.comp n₇)) aR))
                (Cell.compR (Cell.symm (Cell.compAssoc wZa (m₂.comp (m₃.comp m₄)) (n₆.comp n₇))) aR)))))))

/-- The formal cell of `xcLS1_u_Rfin`: `κ` of the sink's associator past `a•_{z₁,z₂,−}`, the tail `xcLS1_u_cellC`, then
`slideUnder₂TRebr` whiskered by the sink's associator (the bookkeeping cell chosen by `rebr`). -/
noncomputable def xcLS1_u_cellR (y₁ y₂ z₁ z₂ T : B) :
    Cell (Word.comp (xcLS1_u_wP y₁ y₂ z₁ z₂ T) (xcLS1_u_wM y₁ y₂ z₁ z₂ T))
      (Word.comp (xcLS1_u_wS1Z y₁ y₂ z₁ z₂ T)
        (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (Obj.atom T))))) :=
  Cell.trans (Cell.symm (Cell.compAssoc _ _ _))
    (Cell.trans (Cell.compR (Cell.assocInvNatR (Obj.atom z₁) (Obj.atom z₂)
        (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T))) _)
      (Cell.trans (Cell.compAssoc _ _ _)
        (Cell.trans (Cell.compL _ (xcLS1_u_cellC y₁ y₂ z₁ z₂ T))
          (Cell.trans (Cell.symm (Cell.compAssoc _ _ _))
            (Cell.compR (threeFoldBraid_quasistrictBookkeeping (xcLS1_u_wSrc y₁ y₂ z₁ z₂ T) (xcLS1_u_wS1Z y₁ y₂ z₁ z₂ T)
              rfl).some (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor (Obj.atom T)))))))))

theorem xcLS1_u_E₀_eq (z₁ z₂ T : B) : xcLS1_u_E₀ z₁ z₂ T = (xcLS1_u_cellE z₁ z₂ T).eval :=
  rebr_eq_cell _ _

/-- `xcLS1_u_E₀` with its type written out (the same isomorphism). -/
abbrev xcLS1_u_E₀' (z₁ z₂ T : B) : 𝟙 (z₁ ⊗ (z₂ ⊗ T)) ≅
    assocInv z₁ z₂ T ≫ (𝟙 ((z₁ ⊗ z₂) ⊗ T) ≫ ((𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ (𝟙 ((z₁ ⊗ z₂) ⊗ T) ≫ assoc z₁ z₂ T))) :=
  xcLS1_u_E₀ z₁ z₂ T

/-- `xcLS1_u_E₀` evaluated: the counit of `a`, the unitors, the unit constraint of the identity strand. -/
theorem xcLS1_u_E₀_eq' (z₁ z₂ T : B) :
    xcLS1_u_E₀' z₁ z₂ T =
      (assocCounit z₁ z₂ T).symm ≪≫ whiskerLeftIso (assocInv z₁ z₂ T) ((λ_ (assoc z₁ z₂ T)).symm ≪≫
        whiskerLeftIso (𝟙 ((z₁ ⊗ z₂) ⊗ T)) ((λ_ (assoc z₁ z₂ T)).symm ≪≫
          whiskerRightIso ((tensorFun B).mapId (z₁ ⊗ z₂, T)).symm (assoc z₁ z₂ T) ≪≫
          whiskerLeftIso (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) (λ_ (assoc z₁ z₂ T)).symm)) :=
  xcLS1_u_E₀_eq z₁ z₂ T

/-- `xcLS1_u_Rfin` with its type written out (the same isomorphism). -/
abbrev xcLS1_u_Rfin' (y₁ y₂ z₁ z₂ T : B) :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv y₁ y₂ T)) ≫ (assocInv z₁ z₂ ((y₁ ⊗ y₂) ⊗ T) ≫ (assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T ≫
      ((braid (z₁ ⊗ z₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫ (assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ assoc z₁ z₂ T))))) ≅
    (((((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv y₁ y₂ T)) ≫ assocInv z₁ z₂ ((y₁ ⊗ y₂) ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T) ≫
      (braid (z₁ ⊗ z₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫ (assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T ≫ (assoc y₁ y₂ ((z₁ ⊗ z₂) ⊗ T) ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc z₁ z₂ T))))) ≫ assocInv y₁ y₂ (z₁ ⊗ (z₂ ⊗ T)) :=
  xcLS1_u_Rfin y₁ y₂ z₁ z₂ T


/-- **Sequentialization**: a chain of five pasted squares whose middle erased letters are identities (up to the unit
constraint `u`) with the bookkeeping of the erased chain in front is the sequence of the squares, each whiskered by the
filled letters before it. -/
theorem xcLS1_u_seq {C : Type*} [Bicategory C] {P₀ P₁ P₂ P₃ P₄ P₅ Q₀ Q₁ : C} {x₀ : P₀ ⟶ Q₀} {e₁ : Q₀ ⟶ Q₁}
    {t₁ : P₀ ⟶ P₁} {x₁ : P₁ ⟶ Q₁} (K₁ : x₀ ≫ e₁ ≅ t₁ ≫ x₁) {t₂ : P₁ ⟶ P₂} {x₂ : P₂ ⟶ Q₁} (K₂ : x₁ ≅ t₂ ≫ x₂)
    {e₃ : Q₁ ⟶ Q₁} (u : e₃ ≅ 𝟙 Q₁) {t₃ : P₂ ⟶ P₃} {x₃ : P₃ ⟶ Q₁} (K₃ : x₂ ≅ t₃ ≫ x₃) {t₄ : P₃ ⟶ P₄} {x₄ : P₄ ⟶ Q₁}
    (K₄ : x₃ ≅ t₄ ≫ x₄) {e₅ : Q₁ ⟶ Q₀} {t₅ : P₄ ⟶ P₅} {x₅ : P₅ ⟶ Q₀} (K₅ : x₄ ≫ e₅ ≅ t₅ ≫ x₅) (ε : e₁ ≫ e₅ ≅ 𝟙 Q₀) :
    (ρ_ x₀).symm ≪≫
      whiskerLeftIso x₀ (ε.symm ≪≫ whiskerLeftIso e₁ ((λ_ e₅).symm ≪≫ whiskerLeftIso (𝟙 Q₁)
        ((λ_ e₅).symm ≪≫ whiskerRightIso u.symm e₅ ≪≫ whiskerLeftIso e₃ (λ_ e₅).symm))) ≪≫
      compNat K₁ (compNat (ρ_ x₁ ≪≫ K₂) (compNat (whiskerLeftIso x₂ u ≪≫ ρ_ x₂ ≪≫ K₃) (compNat (ρ_ x₃ ≪≫ K₄) K₅))) =
    (ρ_ x₀).symm ≪≫ whiskerLeftIso x₀ ε.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso K₁ e₅ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso t₁ (whiskerRightIso K₂ e₅ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso t₂ (whiskerRightIso K₃ e₅ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso t₃ (whiskerRightIso K₄ e₅ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso t₄ K₅ ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm := by
  have hu : ∀ {Y : P₀ ⟶ Q₀} (k : x₀ ≫ (e₁ ≫ (𝟙 Q₁ ≫ (𝟙 Q₁ ≫ (𝟙 Q₁ ≫ e₅)))) ⟶ Y),
      x₀ ◁ e₁ ◁ 𝟙 Q₁ ◁ u.inv ▷ e₅ ≫ x₀ ◁ e₁ ◁ 𝟙 Q₁ ◁ e₃ ◁ (λ_ e₅).inv ≫ x₀ ◁ e₁ ◁ 𝟙 Q₁ ◁ u.hom ▷ (𝟙 Q₁ ≫ e₅) ≫ k =
        x₀ ◁ e₁ ◁ 𝟙 Q₁ ◁ 𝟙 Q₁ ◁ (λ_ e₅).inv ≫ k := by
    intro Y k
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp,
      ← whiskerLeft_comp, Category.assoc, whisker_exchange, inv_hom_whiskerRight_assoc]
  rw [compNat_conj_upper, compNat_conj_upper₂, compNat_conj_upper₂]
  ext
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  rw [hu]
  bicategory

/-- The core of `xcLS1_u_moveκ`: the bookkeeping `η` of the first filled letters exchanged with the square `θ` of the later
letters (`whisker_exchange`). -/
@[reassoc]
theorem xcLS1_u_moveκ_core {C : Type*} [Bicategory C] {A₀ P₀ P₁ P₅ Q₀ Q₁ : C} {p : A₀ ⟶ P₀} {t₁ : P₀ ⟶ P₁}
    {x₁ : P₁ ⟶ Q₁} {a : Q₁ ⟶ Q₀} {r : P₁ ⟶ P₅} {v : P₅ ⟶ Q₀} (θ : x₁ ≫ a ⟶ r ≫ v) {q : A₀ ⟶ P₁} (η : p ≫ t₁ ⟶ q) :
    p ◁ (α_ t₁ x₁ a).hom ≫ p ◁ (t₁ ◁ θ) ≫ p ◁ (α_ t₁ r v).inv ≫ (α_ p (t₁ ≫ r) v).inv ≫ (α_ p t₁ r).inv ▷ v ≫
        (η ▷ r) ▷ v =
      (α_ p (t₁ ≫ x₁) a).inv ≫ (α_ p t₁ x₁).inv ▷ a ≫ (η ▷ x₁) ▷ a ≫ (α_ q x₁ a).hom ≫ q ◁ θ ≫ (α_ q r v).inv := by
  calc _ = (α_ p (t₁ ≫ x₁) a).inv ≫ (α_ p t₁ x₁).inv ▷ a ≫ (α_ (p ≫ t₁) x₁ a).hom ≫
        ((p ≫ t₁) ◁ θ ≫ η ▷ (r ≫ v)) ≫ (α_ q r v).inv := by bicategory
    _ = (α_ p (t₁ ≫ x₁) a).inv ≫ (α_ p t₁ x₁).inv ▷ a ≫ (α_ (p ≫ t₁) x₁ a).hom ≫
        (η ▷ (x₁ ≫ a) ≫ q ◁ θ) ≫ (α_ q r v).inv := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- **Moving the bookkeeping of the first filled letter**: in the sequential form, an isomorphism `κ : p ⊙ t₁ ≅ q` of the
first two filled letters applied at the end (whiskered by the rest) is the same as applied right after the first square
(`whisker_exchange` with the remaining squares). -/
theorem xcLS1_u_moveκ {C : Type*} [Bicategory C] {A₀ P₀ P₁ P₅ Q₀ Q₁ : C} {p : A₀ ⟶ P₀} {x₀ : P₀ ⟶ Q₀} {e : Q₀ ⟶ Q₁}
    {t₁ : P₀ ⟶ P₁} {x₁ : P₁ ⟶ Q₁} (K₁ : x₀ ≫ e ≅ t₁ ≫ x₁) {a : Q₁ ⟶ Q₀} {r : P₁ ⟶ P₅} {v : P₅ ⟶ Q₀}
    (S : x₁ ≫ a ≅ r ≫ v) {q : A₀ ⟶ P₁} (κ : p ≫ t₁ ≅ q) {w : A₀ ⟶ P₅} (Y : q ≫ r ≅ w) (ε : e ≫ a ≅ 𝟙 Q₀)
    {Z' : A₀ ⟶ Q₀} (Q : w ≫ v ≅ Z') :
    whiskerLeftIso p ((ρ_ x₀).symm ≪≫ whiskerLeftIso x₀ ε.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso K₁ a ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso t₁ S ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso κ r ≪≫ Y) v ≪≫ Q =
    whiskerLeftIso p ((ρ_ x₀).symm ≪≫ whiskerLeftIso x₀ ε.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso K₁ a) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso κ x₁) a ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso q S ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso Y v ≪≫ Q := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  rw [xcLS1_u_moveκ_core_assoc]

/-- Splitting the first square `K ≪≫ wL t₁ u` of the sequential form: `u` joins the later squares. -/
theorem xcLS1_u_splitK₁ {C : Type*} [Bicategory C] {P₀ P₁ Q₀ Q₁ Q₂ : C} {x₀ : P₀ ⟶ Q₀} {e : Q₀ ⟶ Q₁} {t₁ : P₀ ⟶ P₁}
    {x₁' x₁ : P₁ ⟶ Q₁} (K : x₀ ≫ e ≅ t₁ ≫ x₁') (u : x₁' ≅ x₁) (a : Q₁ ⟶ Q₂) {r : P₁ ⟶ Q₂} (S : x₁ ≫ a ≅ r)
    {w : P₀ ⟶ Q₂} (Q : t₁ ≫ r ≅ w) :
    whiskerRightIso (K ≪≫ whiskerLeftIso t₁ u) a ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso t₁ S ≪≫ Q =
      whiskerRightIso K a ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso t₁ (whiskerRightIso u a ≪≫ S) ≪≫ Q := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The core of `xcLS1_u_headSwap`: the merge `τ` of the sink's associator exchanged with the counit `ε` of `a`. -/
@[reassoc]
theorem xcLS1_u_headSwap_core {C : Type*} [Bicategory C] {A₀ P₀ Q₀ Q₁ : C} {P : A₀ ⟶ P₀} {x₀ : P₀ ⟶ Q₀} {x : A₀ ⟶ Q₀}
    (τ : P ≫ x₀ ≅ x) {e : Q₀ ⟶ Q₁} {a : Q₁ ⟶ Q₀} (ε : e ≫ a ≅ 𝟙 Q₀) :
    τ.inv ≫ P ◁ (ρ_ x₀).inv ≫ P ◁ (x₀ ◁ ε.inv) ≫ P ◁ (α_ x₀ e a).inv =
      (ρ_ x).inv ≫ x ◁ ε.inv ≫ (α_ x e a).inv ≫ (τ.inv ▷ e) ▷ a ≫ (α_ P x₀ e).hom ▷ a ≫ (α_ P (x₀ ≫ e) a).hom := by
  calc _ = (ρ_ x).inv ≫ (τ.inv ▷ 𝟙 Q₀ ≫ (P ≫ x₀) ◁ ε.inv) ≫ (α_ (P ≫ x₀) e a).inv ≫ (α_ P x₀ e).hom ▷ a ≫
        (α_ P (x₀ ≫ e) a).hom := by bicategory
    _ = (ρ_ x).inv ≫ (x ◁ ε.inv ≫ τ.inv ▷ (e ≫ a)) ≫ (α_ (P ≫ x₀) e a).inv ≫ (α_ P x₀ e).hom ▷ a ≫
        (α_ P (x₀ ≫ e) a).hom := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- **The head of the slide**: the merge `τ` of the sink's associator in front, then the counit `ε` under it, equals the
counit first and the merge whiskered, with the two squares `κ`, `K` pasted (`whisker_exchange`). -/
theorem xcLS1_u_headSwap {C : Type*} [Bicategory C] {A₀ P₀ P₁ P₁' Q₀ Q₁ : C} {P : A₀ ⟶ P₀} {x₀ : P₀ ⟶ Q₀}
    {x : A₀ ⟶ Q₀} (τ : P ≫ x₀ ≅ x) {e : Q₀ ⟶ Q₁} {a : Q₁ ⟶ Q₀} (ε : e ≫ a ≅ 𝟙 Q₀) {t₁ : P₀ ⟶ P₁} {x₁ : P₁ ⟶ Q₁}
    (K : x₀ ≫ e ≅ t₁ ≫ x₁) {q₁ : A₀ ⟶ P₁'} {q₂ : P₁' ⟶ P₁} (κ : P ≫ t₁ ≅ q₁ ≫ q₂) {Z' : A₀ ⟶ Q₀}
    (Q : (q₁ ≫ q₂) ≫ (x₁ ≫ a) ≅ Z') :
    τ.symm ≪≫ whiskerLeftIso P ((ρ_ x₀).symm ≪≫ whiskerLeftIso x₀ ε.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso K a) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso κ x₁) a ≪≫ α_ _ _ _ ≪≫ Q =
      (ρ_ x).symm ≪≫ whiskerLeftIso x ε.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso τ.symm e ≪≫ squarePaste κ K ≪≫ (α_ _ _ _).symm) a ≪≫ α_ _ _ _ ≪≫ Q := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  rw [xcLS1_u_headSwap_core_assoc]
  bicategory

/-- **The tail of the slide** (coherence): the bookkeeping `D` of the last filled letter, applied at the end under the
other letters, moved next to the last square `K₅`; the squares `K₂`–`K₄` regrouped under the first filled letters. -/
theorem xcLS1_u_tail {C : Type*} [Bicategory C] {A₀ P₁' P₁ P₂ P₃ P₄ P₅ Q₁ Q₀ H : C} {q₁ : A₀ ⟶ P₁'}
    {q₂ : P₁' ⟶ P₁} {x₁' x₁ : P₁ ⟶ Q₁} (t' : x₁' ≅ x₁) {a : Q₁ ⟶ Q₀} {t₂ : P₁ ⟶ P₂} {x₂ : P₂ ⟶ Q₁} (K₂ : x₁ ≅ t₂ ≫ x₂)
    {t₃ : P₂ ⟶ P₃} {x₃ : P₃ ⟶ Q₁} (K₃ : x₂ ≅ t₃ ≫ x₃) {t₄ : P₃ ⟶ P₄} {x₄ : P₄ ⟶ Q₁} (K₄ : x₃ ≅ t₄ ≫ x₄)
    {m m' : P₄ ⟶ P₅} {v : P₅ ⟶ Q₀} (K₅ : x₄ ≫ a ≅ m ≫ v) (D : m ≅ m') {X : P₁' ⟶ H} {h : H ⟶ P₅}
    (R : q₂ ≫ (t₂ ≫ (t₃ ≫ (t₄ ≫ m'))) ≅ X ≫ h) {W' : A₀ ⟶ P₅} (Rb : (q₁ ≫ X) ≫ h ≅ W') {Z' : A₀ ⟶ Q₀}
    (Q : W' ≫ v ≅ Z') :
    whiskerLeftIso (q₁ ≫ q₂) (whiskerRightIso t' a ≪≫ whiskerRightIso K₂ a ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso t₂ (whiskerRightIso K₃ a ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso t₃ (whiskerRightIso K₄ a ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso t₄ K₅ ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (α_ _ _ _ ≪≫
        whiskerLeftIso q₁ (whiskerLeftIso q₂ (whiskerLeftIso t₂ (whiskerLeftIso t₃ (whiskerLeftIso t₄ D))) ≪≫ R) ≪≫
        (α_ _ _ _).symm ≪≫ Rb) v ≪≫ Q =
    (α_ _ _ _).symm ≪≫
      whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso q₁ (whiskerLeftIso q₂ t' ≪≫ whiskerLeftIso q₂ (K₂ ≪≫
        whiskerLeftIso t₂ (K₃ ≪≫ whiskerLeftIso t₃ K₄ ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm)) a ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso q₁ (α_ _ _ _ ≪≫ whiskerLeftIso (q₂ ≫ (t₂ ≫ (t₃ ≫ t₄))) (K₅ ≪≫ whiskerRightIso D v) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso q₂ (α_ _ _ _ ≪≫ whiskerLeftIso t₂ (α_ _ _ _)) ≪≫ R) v) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ Rb) v ≪≫ Q := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- The core of `xcLS1_u_unitPast`: the unit `u` inserted before the last letter exchanged with the square `K`. -/
@[reassoc]
theorem xcLS1_u_unitPast_core {C : Type*} [Bicategory C] {P₄ P₅ Q₁ Q₀ G₀ N₀ : C} {x : P₄ ⟶ Q₁} {a : Q₁ ⟶ Q₀}
    {m : P₄ ⟶ P₅} {v : P₅ ⟶ Q₀} (K : x ≫ a ⟶ m ≫ v) {g : P₄ ⟶ G₀} {g' : G₀ ⟶ P₄} (u : 𝟙 P₄ ⟶ g ≫ g') {n : G₀ ⟶ N₀}
    {h : N₀ ⟶ P₅} (N : g' ≫ m ⟶ n ≫ h) :
    K ≫ (λ_ m).inv ▷ v ≫ (u ▷ m) ▷ v ≫ (α_ g g' m).hom ▷ v ≫ (g ◁ N) ▷ v ≫ (α_ g n h).inv ▷ v =
      (λ_ (x ≫ a)).inv ≫ u ▷ (x ≫ a) ≫ (α_ g g' (x ≫ a)).hom ≫ g ◁ (g' ◁ K) ≫ g ◁ (α_ g' m v).inv ≫ g ◁ (N ▷ v) ≫
        g ◁ (α_ n h v).hom ≫ (α_ g n (h ≫ v)).inv ≫ (α_ (g ≫ n) h v).inv := by
  calc _ = (λ_ (x ≫ a)).inv ≫ (𝟙 P₄ ◁ K ≫ u ▷ (m ≫ v)) ≫ (α_ g g' (m ≫ v)).hom ≫ g ◁ (α_ g' m v).inv ≫
        g ◁ (N ▷ v) ≫ g ◁ (α_ n h v).hom ≫ (α_ g n (h ≫ v)).inv ≫ (α_ (g ≫ n) h v).inv := by bicategory
    _ = (λ_ (x ≫ a)).inv ≫ (u ▷ (x ≫ a) ≫ (g ≫ g') ◁ K) ≫ (α_ g g' (m ≫ v)).hom ≫ g ◁ (α_ g' m v).inv ≫
        g ◁ (N ▷ v) ≫ g ◁ (α_ n h v).hom ≫ (α_ g n (h ≫ v)).inv ≫ (α_ (g ≫ n) h v).inv := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- **The unit before the last letter**: the square `K` followed by the bookkeeping of its filled letter (the unit `u` of
`a` inserted, the naturality `N`) is the unit inserted before the square, which then sits under the inserted letters. -/
theorem xcLS1_u_unitPast {C : Type*} [Bicategory C] {P₄ P₅ Q₁ Q₀ G₀ N₀ : C} {x : P₄ ⟶ Q₁} {a : Q₁ ⟶ Q₀} {m : P₄ ⟶ P₅}
    {v : P₅ ⟶ Q₀} (K : x ≫ a ≅ m ≫ v) {g : P₄ ⟶ G₀} {g' : G₀ ⟶ P₄} (u : 𝟙 P₄ ≅ g ≫ g') {n : G₀ ⟶ N₀} {h : N₀ ⟶ P₅}
    (N : g' ≫ m ≅ n ≫ h) :
    K ≪≫ whiskerRightIso ((λ_ m).symm ≪≫ whiskerRightIso u m ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso g N ≪≫ (α_ _ _ _).symm) v =
      (λ_ (x ≫ a)).symm ≪≫ whiskerRightIso u (x ≫ a) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso g (whiskerLeftIso g' K ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso N v ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  exact xcLS1_u_unitPast_core K.hom u.hom N.hom

/-- `sinkSlideDownT` at the 0-cell `z₁ ⊗ z₂` as the sequence of G4's pieces of letters 2–4 after the tensorator
(coherence). -/
theorem xcLS1_u_ssdT_seq :
    sinkSlideDownT F (z₁ ⊗ z₂) T =
      (tensorLeftComp₃ (z₁ ⊗ z₂) (assocInv y₁ y₂ T) (F ⊗ₘ 𝟙 T) (lunit T)).symm ≪≫
        whiskerLeftIso (𝟙 (z₁ ⊗ z₂) ⊗ₘ assocInv y₁ y₂ T) (xcLS1_u_K₂ F ≪≫
          whiskerLeftIso (assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T) (trComp₂₃ (sinkSlideDown F (z₁ ⊗ z₂)) T ≪≫
            whiskerLeftIso (braid (z₁ ⊗ z₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)
              (xcLS1_u_K₄ F ≪≫ whiskerLeftIso _ (whiskerRightIso (tensorIdRight F (z₁ ⊗ z₂) T) _)) ≪≫
            (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm := by
  ext
  simp only [sinkSlideDownT, xcLS1_u_K₂, xcLS1_u_K₄, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The reassociation at the end of the bookkeeping `xcLS1_u_Rfin` (the structural part of `xcLS1_u_cellR`). -/
abbrev xcLS1_u_Rreassoc (y₁ y₂ z₁ z₂ T : B) :
    (𝟙 (z₁ ⊗ z₂) ⊗ₘ assocInv y₁ y₂ T) ≫ (assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T ≫ ((braid (z₁ ⊗ z₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫
      (assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T ≫ ((assoc y₁ y₂ ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc z₁ z₂ T))) ≫
        assocInv y₁ y₂ (z₁ ⊗ (z₂ ⊗ T)))))) ≅
    (((𝟙 (z₁ ⊗ z₂) ⊗ₘ assocInv y₁ y₂ T) ≫ (assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T ≫ ((braid (z₁ ⊗ z₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) ≫
      assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T))) ≫ (assoc y₁ y₂ ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ assoc z₁ z₂ T)))) ≫
      assocInv y₁ y₂ (z₁ ⊗ (z₂ ⊗ T)) :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (α_ _ _ _).symm _)) ≪≫
    whiskerLeftIso _ (α_ _ _ _).symm ≪≫ whiskerLeftIso _ (whiskerRightIso (α_ _ _ _).symm _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _).symm _

/-- `xcLS1_u_Rfin` written out: `κ⁻` of the sink's associator past `a•_{z₁,z₂,−}`, the bookkeeping of the last letter
(unit of `a`, `κ⁻` of `a_{z₁,z₂,T}`) under the other letters, the reassociation, `slideUnder₂TRebr`. -/
theorem xcLS1_u_Rfin_eq' (y₁ y₂ z₁ z₂ T : B) :
    xcLS1_u_Rfin' y₁ y₂ z₁ z₂ T =
      (α_ _ _ _).symm ≪≫ whiskerRightIso (slotKappaInv z₁ z₂ (assocInv y₁ y₂ T)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv z₁ z₂ (y₁ ⊗ (y₂ ⊗ T)))
          (whiskerLeftIso (𝟙 (z₁ ⊗ z₂) ⊗ₘ assocInv y₁ y₂ T) (whiskerLeftIso (assocInv (z₁ ⊗ z₂) (y₁ ⊗ y₂) T)
            (whiskerLeftIso (braid (z₁ ⊗ z₂) (y₁ ⊗ y₂) ⊗ₘ 𝟙 T) (whiskerLeftIso (assoc (y₁ ⊗ y₂) (z₁ ⊗ z₂) T)
              ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ ((z₁ ⊗ z₂) ⊗ T)) _ ≪≫ α_ _ _ _ ≪≫
                whiskerLeftIso (assoc y₁ y₂ ((z₁ ⊗ z₂) ⊗ T)) (slotKappaInv y₁ y₂ (assoc z₁ z₂ T)).symm ≪≫
                (α_ _ _ _).symm)))) ≪≫
            xcLS1_u_Rreassoc y₁ y₂ z₁ z₂ T) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (slideUnder₂TRebr y₁ y₂ z₁ z₂ T) (assocInv y₁ y₂ (z₁ ⊗ (z₂ ⊗ T))) :=
  rebr_eq_cell (xcLS1_u_cellR y₁ y₂ z₁ z₂ T) rfl

/-- **G4's slide as the square chain of its five letters** (generic): `slideUnder₂T` is the sink's associator merged
(`tlComp₂₁`), the erased chain (bookkeeping), the five squares pasted, the sink's form at the end, and the bookkeeping of
the filled chain against `s1^Z`. -/
theorem xcLS1_u_slide_chain :
    slideUnder₂T F z₁ z₂ T =
      (tlComp₂₁ z₁ (tensorLeftComp z₂ (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T))).symm ≪≫
      whiskerLeftIso (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv y₁ y₂ T))
        ((ρ_ _).symm ≪≫ whiskerLeftIso _ (xcLS1_u_E₀' z₁ z₂ T) ≪≫
          compNat (xcLS1_u_K₁' F z₁ z₂) (compNat (xcLS1_u_K₂' F z₁ z₂) (compNat (xcLS1_u_K₃' F z₁ z₂)
            (compNat (xcLS1_u_K₄' F z₁ z₂) (xcLS1_u_K₅' F ι z₁ z₂))))) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_u_Rfin' y₁ y₂ z₁ z₂ T) _ ≪≫ α_ _ _ _ := by
  rw [xcLS1_u_E₀_eq', xcLS1_u_Rfin_eq',
    xcLS1_u_seq (e₃ := 𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) (xcLS1_u_K₁' F z₁ z₂) (xcLS1_u_K₂ F) ((tensorFun B).mapId (z₁ ⊗ z₂, T))
      (trComp₂₃ (sinkSlideDown F (z₁ ⊗ z₂)) T)
      (xcLS1_u_K₄ F ≪≫ whiskerLeftIso _ (whiskerRightIso (tensorIdRight F (z₁ ⊗ z₂) T) _)) (xcLS1_u_K₅' F ι z₁ z₂)
      (assocCounit z₁ z₂ T),
    xcLS1_u_splitK₁ (slotKappaInv z₁ z₂ ((F ⊗ₘ 𝟙 T) ≫ lunit T)) (tensorLeftComp (z₁ ⊗ z₂) (F ⊗ₘ 𝟙 T) (lunit T)).symm,
    xcLS1_u_moveκ, xcLS1_u_headSwap, xcLS1_u_tail, xcLS1_u_unitPast]
  rw [slideUnder₂T, xcLS1_u_G1, slotKappaInv_comp z₁ z₂ (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T), xcLS1_u_ssdT_seq,
    TwoDualizableData.xcLS1_t_holeFree_sq F (assoc z₁ z₂ T) (xcLS1_u_ι₄ ι z₁ z₂) (xcLS1_u_ι₅ ι z₁ z₂)]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, Category.id_comp, Category.comp_id,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, tensorLeftComp₃, xcLS1_u_Rreassoc, xcLS1_u_K₅', xcLS1_u_SQ₅,
    id_whiskerRight]
  rw [associator_naturality_middle_assoc (assocInv z₁ z₂ (y₁ ⊗ (y₂ ⊗ T)))
    (tensorLeftComp (z₁ ⊗ z₂) (assocInv y₁ y₂ T) ((F ⊗ₘ 𝟙 T) ≫ lunit T)).hom (assoc z₁ z₂ T),
    ← whiskerLeft_comp_assoc, hom_inv_whiskerRight, whiskerLeft_id, Category.id_comp]
  bicategory


end Assembly


end

end BraidedMonoidalBicategory

end Cattrace
