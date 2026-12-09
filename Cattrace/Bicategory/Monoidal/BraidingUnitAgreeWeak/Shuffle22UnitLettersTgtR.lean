import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22UnitLettersSrc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift

/-!
# The unit letter `n̂_{R,tgt}` decomposed into stock loops — region B3c, evaluation of (H)'s right side, part 5

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit` (the lead's split of 2026-11-18 00:50Z). `nRTgt β b₂a σ₁L` (`Shuffle22Identify`) is
the class of `hexRTgtNat (L_I,U,U) = compNat (whiskerNatRight (braidNat L_I U) U) (compNat (assocNat (U,L_I,U)) (whiskerNatLeft U (braidNat L_I U)))`
at the stock (`refRTgt β` and BU's `σ₁L` on the source word, `refR₂Tgt b₂a` on the target word). Split along the three letters as in
`Shuffle22UnitLettersSrc`:

* **the head letter `(braidNat L_I U) ⊗ U` is `b̂_{(L_I,U)} = bHatLU β b₂a` (BU's `LetterStock`) transported along `R_{(I⊗I)⊗I}`**
  (`headR_eq`): its references read through the tensorator are `⊗(refLUb β, 𝟙)` and `⊗(refB₂UL b₂a, 𝟙)` (`hR₁_eq`, `hR₂_eq`, the
  pseudofunctor axioms `mapComp_collapse₂`, `tensorRightComp_whiskerRight`, `whiskerNatRight_unit_eq`), then `relClass_tensorRightUnit`;
* **the tail letter `U ⊗ (braidNat L_I U)` is `bHatLU β b₂a` transported along `L_{(I⊗I)⊗I}`** (`tailR_eq`: the mirror, with a base change
  along `refAUL⁻¹` from `R_{I⊗I}` to `a ⊙ (U⊗L_I)`), then along `a₂` (together `T_W`, `autTransport_TW`) and `a⊗U`;
* the middle letter `assocNat (U,L_I,U)` has class 0 against the π-route references (`τT`, `σπ`), and what remains is the **junction of
  BU's `σ₁L`-route with the π-route at the word `(a⊗U) ⊙ ((U⊗L_I)⊗U) ⊙ a`: the NEW stock loop `aHatULU`** (`routeA` against `routeB`;
  the `â_{(U,L_I,U)}` content of PLAN §12.3: `μ_{I⊗I,I}`, `tensorIdLeft`, `assocNat (U,U,L_I)`, `refAUL`, `assocNat (U,L_I,U)`, `refLU`,
  the tensorators and the pentagonator).

**`nRTgt_eq : n̂_{R,tgt} = tr_{R_{(I⊗I)⊗I}}(b̂_{(L_I,U)}) + â_{(U,L_I,U)} + tr_{a⊗U}(tr_{T_W}(b̂_{(L_I,U)}))`** at BU's `σ₁L`.
Generic lemmas: `relClass_headChange` (a common change of the head letter in both references drops out), `relClass_refl_conj`,
`mapComp_collapse₂` and its `− ⊗ W` / `W ⊗ −` instances, `tensorRightComp_whiskerRight`, `tensorLeftComp_whiskerRight`
(`map₂_whisker_right` through the tensorators), `whiskerNatRight_unit_eq`, `whiskerNatLeft_unit_eq` (`whiskerNat` at a unit 1-cell is the
tensored naturality cell between the tensorators). The mirror `n̂_{S,tgt}` follows in the next module.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22` (generic lemmas in `Cattrace.Bicategory` and
`Cattrace.MonoidalBicategory`). Parent-clean (imports Shuffle22UnitLettersSrc, TensorSlotLift; NL's closure walker).
-/

universe w v u w' v' u'

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Bicategory

variable {C : Type u} [Bicategory.{w, v} C]

theorem relClass_headChange {X Y Z : C} {V : X ⟶ Z} {V' : Z ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) {p p' : X ⟶ Y} (φ : p ≅ p')
    {w w' : Y ⟶ Z} (θ : w ≅ w') (ρ₁ : p' ≫ w ≅ V) (ρ₂ : p' ≫ w' ≅ V) :
    relClass ε (whiskerRightIso φ w ≪≫ ρ₁) (whiskerRightIso φ w' ≪≫ ρ₂) (whiskerLeftIso p θ) =
      relClass ε ρ₁ ρ₂ (whiskerLeftIso p' θ) := by
  unfold relClass
  congr 1
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

theorem relClass_refl_conj {X Y : C} {V : X ⟶ Y} {V' : Y ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) {w u : X ⟶ Y} (κ : w ≅ u)
    (ρ₁ ρ₂ : u ≅ V) :
    relClass ε (κ ≪≫ ρ₁) (κ ≪≫ ρ₂) (Iso.refl w) = relClass ε ρ₁ ρ₂ (Iso.refl u) := by
  unfold relClass
  congr 1
  ext
  simp

variable {D : Type u'} [Bicategory.{w', v'} D]

theorem mapComp_collapse₂_hom (F : C ⥤ᵖ D) {X Y : C} (x : X ⟶ Y) {y : Y ⟶ Y} (φ : y ≅ 𝟙 Y) {x' : X ⟶ Y} (ρX : x ≅ x') :
    (F.mapComp x y).inv ≫ F.map₂ (x ◁ φ.hom ≫ (ρ_ x).hom ≫ ρX.hom) =
      F.map x ◁ (F.map₂ φ.hom ≫ (F.mapId Y).hom) ≫ (ρ_ (F.map x)).hom ≫ F.map₂ ρX.hom := by
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_right_unitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_comp]

theorem mapComp_collapse₂ (F : C ⥤ᵖ D) {X Y : C} (x : X ⟶ Y) {y : Y ⟶ Y} (φ : y ≅ 𝟙 Y) {x' : X ⟶ Y} (ρX : x ≅ x') :
    (F.mapComp x y).symm ≪≫ F.map₂Iso (whiskerLeftIso x φ ≪≫ ρ_ x ≪≫ ρX) =
      whiskerLeftIso (F.map x) (F.map₂Iso φ ≪≫ F.mapId Y) ≪≫ ρ_ (F.map x) ≪≫ F.map₂Iso ρX := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom]
  exact mapComp_collapse₂_hom F x φ ρX

end Cattrace.Bicategory

namespace Cattrace.MonoidalBicategory

open Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

theorem tensorRightComp_collapse₂ {X Y : B} (x : X ⟶ Y) {y : Y ⟶ Y} (φ : y ≅ 𝟙 Y) {x' : X ⟶ Y} (ρX : x ≅ x') (W : B) :
    tensorRightComp x y W ≪≫ (tensorFun B).map₂Iso (Iso.prod (whiskerLeftIso x φ ≪≫ ρ_ x ≪≫ ρX) (Iso.refl (𝟙 W))) =
      whiskerLeftIso (x ⊗ₘ 𝟙 W) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 W))) ≪≫ (tensorFun B).mapId (Y, W)) ≪≫
        ρ_ (x ⊗ₘ 𝟙 W) ≪≫ (tensorFun B).map₂Iso (Iso.prod ρX (Iso.refl (𝟙 W))) := by
  have h := mapComp_collapse₂_hom (tensorRight W) x φ ρX
  simp only [tensorRight_mapId] at h
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact h

theorem tensorLeftComp_collapse₂ (W : B) {X Y : B} (x : X ⟶ Y) {y : Y ⟶ Y} (φ : y ≅ 𝟙 Y) {x' : X ⟶ Y} (ρX : x ≅ x') :
    tensorLeftComp W x y ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (whiskerLeftIso x φ ≪≫ ρ_ x ≪≫ ρX)) =
      whiskerLeftIso (𝟙 W ⊗ₘ x) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) φ) ≪≫ (tensorFun B).mapId (W, Y)) ≪≫
        ρ_ (𝟙 W ⊗ₘ x) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) ρX) := by
  have h := mapComp_collapse₂_hom (tensorLeft W) x φ ρX
  simp only [tensorLeft_mapComp_inv_eq, tensorLeft_mapId] at h
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact h

theorem tensorRightComp_whiskerRight {X Y Z : B} {x x' : X ⟶ Y} (φ : x ≅ x') (z : Y ⟶ Z) (W : B) :
    tensorRightComp x z W ≪≫ (tensorFun B).map₂Iso (Iso.prod (whiskerRightIso φ z) (Iso.refl (𝟙 W))) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 W)))) (z ⊗ₘ 𝟙 W) ≪≫ tensorRightComp x' z W := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [tensorRight_map₂_whiskerRight_weak]
  simp only [Iso.hom_inv_id_assoc]

theorem tensorLeftComp_whiskerRight (W : B) {X Y Z : B} {x x' : X ⟶ Y} (φ : x ≅ x') (z : Y ⟶ Z) :
    tensorLeftComp W x z ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (whiskerRightIso φ z)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) φ)) (𝟙 W ⊗ₘ z) ≪≫ tensorLeftComp W x' z := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [tensorLeft_map₂_whiskerRight_weak]
  simp only [Iso.hom_inv_id_assoc]

theorem whiskerNatRight_unit_eq {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y)
    (W : B) :
    whiskerNatRight n (𝟙 W) =
      tensorRightComp x s' W ≪≫ (tensorFun B).map₂Iso (Iso.prod n (Iso.refl (𝟙 W))) ≪≫ (tensorRightComp s y W).symm := by
  ext
  simp only [whiskerNatRight, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_ <;> simp

theorem whiskerNatLeft_unit_eq (W : B) {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) :
    whiskerNatLeft (𝟙 W) n =
      tensorLeftComp W x s' ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) n) ≪≫ (tensorLeftComp W s y).symm := by
  ext
  simp only [whiskerNatLeft, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_ <;> simp

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory Cattrace.BraidedMonoidalBicategory.LetterStock
open scoped Cattrace.Bicategory.AutId

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B
local notation "LU" => (lunit I ⊗ₘ 𝟙 I)
local notation "UL" => (𝟙 I ⊗ₘ lunit I)
local notation "LUU" => ((lunit I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I)
local notation "ULU" => ((𝟙 I ⊗ₘ lunit I) ⊗ₘ 𝟙 I)
local notation "ULU'" => (𝟙 I ⊗ₘ (lunit I ⊗ₘ 𝟙 I))
local notation "UUL" => (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunit I))
local notation "RU" => (runit (I ⊗ I) ⊗ₘ 𝟙 I)
local notation "bU" => (Lb B ⊗ₘ 𝟙 I)
local notation "Ub" => (𝟙 I ⊗ₘ Lb B)
local notation "b₂U" => (Lb₂ B ⊗ₘ 𝟙 I)
local notation "Ub₂" => (𝟙 I ⊗ₘ Lb₂ B)
local notation "aU" => (La B ⊗ₘ 𝟙 I)
local notation "Ua" => (𝟙 I ⊗ₘ La B)

/-- BU's `σ₁L` after its first factor `refLU ⊗ U`: `(R_{I⊗I} ⊗ U) ⊙ a ≅ (a₁ ⊙ a₃) ⊙ (U⊗(U⊗L_I))` by `μ_{I⊗I,I}`, `tensorIdLeft⁻¹`, `assocNat (U,U,L_I)`. -/
def σ₁Lrest : RU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL :=
  whiskerRightIso (middleTwoUnitor (I ⊗ I) I) (La B) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (La₁ B) (whiskerRightIso (tensorIdLeft I I (lunit I)).symm (La B) ≪≫ assocNat (𝟙 I) (𝟙 I) (lunit I)) ≪≫
    (α_ _ _ _).symm

theorem σ₁L_eq : (σ₁L : LUU ≫ La B ≅ (La₁ B ≫ La₃ B) ≫ UUL) = whiskerRightIso (tensorRightIso₁₁ refLU I) (La B) ≪≫ σ₁Lrest := by
  ext
  simp [σ₁L, σ₁Lrest]

/-- The tail collapse of `refRTgt β`: `a ⊙ (U⊗b) ≅ a`. -/
def cRT (β : Lb B ≅ 𝟙 (I ⊗ I)) : La B ≫ Ub ≅ La B := whiskerLeftIso (La B) (trivUb β) ≪≫ ρ_ (La B)

/-- Counit of the base `R_{I⊗I} ⊗ U` of the head letter. -/
def εRU : RU ≫ (runitInv (I ⊗ I) ⊗ₘ 𝟙 I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) := whiskerRightEquivCounit runitIICounit I
/-- Its unit. -/
def ηRU : 𝟙 ((I ⊗ I) ⊗ I) ≅ (runitInv (I ⊗ I) ⊗ₘ 𝟙 I) ≫ RU := whiskerRightEquivUnit runitIIUnit I

/-- Source reference of the head letter `whiskerNatRight (braidNat L_I U) U`: `((L⊗U)⊗U) ⊙ (b⊗U) ≅ (L⊗U)⊗U ≅ R_{I⊗I} ⊗ U`. -/
def hR₁ (β : Lb B ≅ 𝟙 (I ⊗ I)) : LUU ≫ bU ≅ RU := whiskerLeftIso LUU (trivbU β) ≪≫ ρ_ LUU ≪≫ tensorRightIso₁₁ refLU I

/-- Target reference of the head letter: `(b₂⊗U) ⊙ ((U⊗L)⊗U) ≅ (a⊗U) ⊙ ((U⊗L)⊗U) ≅ (a ⊙ (U⊗L)) ⊗ U ≅ R_{I⊗I} ⊗ U`. -/
def hR₂ (b₂a : Lb₂ B ≅ La B) : b₂U ≫ ULU ≅ RU :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))) ULU ≪≫ tensorRightComp (La B) UL I ≪≫
    tensorRightIso₁₁ refAUL I

theorem hR₁_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    hR₁ β = tensorRightComp LU (Lb B) I ≪≫ (tensorFun B).map₂Iso (Iso.prod (refLUb β) (Iso.refl (𝟙 I))) :=
  (tensorRightComp_collapse₂ LU β refLU I).symm

theorem hR₂_eq (b₂a : Lb₂ B ≅ La B) :
    hR₂ b₂a = (tensorRightComp (Lb₂ B) UL I).symm.symm ≪≫ (tensorFun B).map₂Iso (Iso.prod (refB₂UL b₂a) (Iso.refl (𝟙 I))) := by
  ext
  simp only [hR₂, refB₂UL, tensorRightIso₁₁, Iso.symm_symm_eq, Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  have hsplit : ((b₂a.hom ▷ UL ≫ refAUL.hom) ×ₘ 𝟙 (𝟙 I)) = ((b₂a.hom ▷ UL) ×ₘ 𝟙 (𝟙 I)) ≫ (refAUL.hom ×ₘ 𝟙 (𝟙 I)) := by
    rw [prod_comp]; simp
  rw [hsplit, PrelaxFunctor.map₂_comp, tensorRight_map₂_whiskerRight_weak]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Counit of `Q = a ⊙ (U⊗b)` (inverse `a•`, through the tail collapse). -/
def εQR (β : Lb B ≅ 𝟙 (I ⊗ I)) : (La B ≫ Ub) ≫ Lā B ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  whiskerRightIso (cRT β) (Lā B) ≪≫ (assocUnit I I I).symm
/-- Its unit. -/
def ηQR (β : Lb B ≅ 𝟙 (I ⊗ I)) : 𝟙 (I ⊗ (I ⊗ I)) ≅ Lā B ≫ (La B ≫ Ub) :=
  (assocCounit I I I).symm ≪≫ whiskerLeftIso (Lā B) (cRT β).symm

/-- The common rest of the head-letter references: `(R_{I⊗I} ⊗ U) ⊙ a ⊙ (U⊗b) ≅ (R_{I⊗I} ⊗ U) ⊙ a ≅ V` (tail collapse, BU's `σ₁Lrest`). -/
def σTR (β : Lb B ≅ 𝟙 (I ⊗ I)) : RU ≫ (La B ≫ Ub) ≅ (La₁ B ≫ La₃ B) ≫ UUL :=
  whiskerLeftIso RU (cRT β) ≪≫ σ₁Lrest

/-- **Piece 1 of `n̂_{R,tgt}`: the head letter `whiskerNatRight (braidNat L_I U) U` is `b̂_{(L_I,U)} = bHatLU β b₂a` transported along
`R_{(I⊗I)⊗I}`.** -/
theorem headR_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B) :
    relClass εRU (hR₁ β) (hR₂ b₂a) (whiskerNatRight (braidNat (lunit I) (𝟙 I)) (𝟙 I)) = autTransport εRI3 (bHatLU β b₂a) := by
  rw [hR₁_eq, hR₂_eq, whiskerNatRight_unit_eq, relClass_conj_refs]
  unfold εRU εRI3 bHatLU
  exact relClass_tensorRightUnit runitIICounit runitIIUnit (refLUb β) (refB₂UL b₂a) (braidNat (lunit I) (𝟙 I))

/-- Counit of `U ⊗ L_I`. -/
def εUL : UL ≫ (𝟙 I ⊗ₘ lunitInv I) ≅ 𝟙 (I ⊗ (I ⊗ I)) := whiskerLeftEquivCounit I lunitICounit
/-- Unit of `U ⊗ L_I`. -/
def ηUL : 𝟙 (I ⊗ I) ≅ (𝟙 I ⊗ₘ lunitInv I) ≫ UL := whiskerLeftEquivUnit I lunitIUnit

/-- Source reference of the tail letter `U ⊗ braidNat (L_I,U)`: `(U⊗(L⊗U)) ⊙ (U⊗b) ≅ U⊗(L⊗U) ≅ U ⊗ (a ⊙ (U⊗L)) ≅ (U⊗a) ⊙ (U⊗(U⊗L))`. -/
def tailR₁ (β : Lb B ≅ 𝟙 (I ⊗ I)) : ULU' ≫ Ub ≅ Ua ≫ UUL :=
  whiskerLeftIso ULU' (trivUb β) ≪≫ ρ_ ULU' ≪≫ tensorLeftIso₁₁ I (refLU ≪≫ refAUL.symm) ≪≫ (tensorLeftComp I (La B) UL).symm

/-- Target reference of the tail letter: `(U⊗b₂) ⊙ (U⊗(U⊗L)) ≅ (U⊗a) ⊙ (U⊗(U⊗L))` by `U ⊗ b₂a`. -/
def tailR₂ (b₂a : Lb₂ B ≅ La B) : Ub₂ ≫ UUL ≅ Ua ≫ UUL :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂a)) UUL

theorem tailR₁_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    tailR₁ β = (tensorLeftComp I LU (Lb B) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (whiskerLeftIso LU β ≪≫ ρ_ LU ≪≫ (refLU ≪≫ refAUL.symm)))) ≪≫
      (tensorLeftComp I (La B) UL).symm := by
  unfold tailR₁
  rw [tensorLeftComp_collapse₂, Iso.trans_assoc, Iso.trans_assoc]
  rfl

theorem tailR₂_eq (b₂a : Lb₂ B ≅ La B) :
    tailR₂ b₂a = ((tensorLeftComp I (Lb₂ B) UL).symm.symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (whiskerRightIso b₂a UL))) ≪≫ (tensorLeftComp I (La B) UL).symm := by
  rw [Iso.symm_symm_eq, tensorLeftComp_whiskerRight, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rfl

/-- **Piece 3 of `n̂_{R,tgt}`: the tail letter `U ⊗ braidNat (L_I,U)` is `bHatLU β b₂a` transported along `L_{(I⊗I)⊗I}`.** -/
theorem tailR_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B) :
    relClass (compCounit εUa εUUL) (tailR₁ β) (tailR₂ b₂a) (whiskerNatLeft (𝟙 I) (braidNat (lunit I) (𝟙 I))) =
      autTransport εLI3 (bHatLU β b₂a) := by
  rw [tailR₁_eq, tailR₂_eq, whiskerNatLeft_unit_eq,
    relClass_base_change (whiskerLeftEquivCounit I (compCounit (assocUnit I I I).symm εUL)) (compCounit εUa εUUL)
      (whiskerLeftEquivUnit I (compUnit (assocCounit I I I).symm ηUL)) (tensorLeftComp I (La B) UL).symm,
    relClass_conj_refs, relClass_tensorLeftUnit (compCounit (assocUnit I I I).symm εUL) (compUnit (assocCounit I I I).symm ηUL)]
  unfold εLI3 bHatLU
  congr 1
  rw [← relClass_base_change runitIICounit (compCounit (assocUnit I I I).symm εUL) runitIIUnit refAUL.symm (refLUb β) (refB₂UL b₂a)
    (braidNat (lunit I) (𝟙 I))]
  congr 1
  · exact Iso.ext (by simp [refLUb])
  · exact Iso.ext (by simp [refB₂UL])

local notation "Uā" => (𝟙 I ⊗ₘ Lā B)

/-- `τ_T : ((U⊗L_I)⊗U) ⊙ a ≅ a₂ ⊙ (U⊗a) ⊙ (U⊗(U⊗L_I))`: `assocNat (U,L_I,U)`, then `U ⊗ (L_I⊗U ≅ a ⊙ (U⊗L_I))` (`refLU`, `refAUL⁻¹`) and
the inverse tensorator. -/
def τT : ULU ≫ La B ≅ La₂ B ≫ (Ua ≫ UUL) :=
  assocNat (𝟙 I) (lunit I) (𝟙 I) ≪≫
    whiskerLeftIso (La₂ B) (tensorLeftIso₁₁ I (refLU ≪≫ refAUL.symm) ≪≫ (tensorLeftComp I (La B) UL).symm)

/-- The π-route to the base: `(a⊗U) ⊙ a₂ ⊙ (U⊗a) ⊙ (U⊗(U⊗L_I)) ≅ (a₁ ⊙ a₃) ⊙ (U⊗(U⊗L_I))` by the pentagonator. -/
def σπ : aU ≫ (La₂ B ≫ (Ua ≫ UUL)) ≅ (La₁ B ≫ La₃ B) ≫ UUL :=
  whiskerLeftIso aU (α_ (La₂ B) Ua UUL).symm ≪≫ (α_ aU (La₂ B ≫ Ua) UUL).symm ≪≫ whiskerRightIso (pentagonator I I I I) UUL

/-- BU's route for the word `(a⊗U) ⊙ ((U⊗L_I)⊗U) ⊙ a`: tensorator, `refAUL ⊗ U`, then `σ₁Lrest` (`μ_{I⊗I,I}`, …). -/
def routeA : aU ≫ (ULU ≫ La B) ≅ (La₁ B ≫ La₃ B) ≫ UUL :=
  (α_ aU ULU (La B)).symm ≪≫ whiskerRightIso (tensorRightComp (La B) UL I ≪≫ tensorRightIso₁₁ refAUL I) (La B) ≪≫ σ₁Lrest

/-- The π-route for the same word: `(a⊗U) ◁ τ_T`, then `σπ`. -/
def routeB : aU ≫ (ULU ≫ La B) ≅ (La₁ B ≫ La₃ B) ≫ UUL := whiskerLeftIso aU τT ≪≫ σπ

/-- **`â_{(U,L_I,U)}`: the loop of BU's route `routeA` against the π-route `routeB` at `(a⊗U) ⊙ ((U⊗L_I)⊗U) ⊙ a`** (the class of the
identity between the two references), a loop of unit 2-cells (`μ_{I⊗I,I}`, `tensorIdLeft`, `assocNat (U,U,L_I)`, `refAUL`, `assocNat (U,L_I,U)`,
`refLU`, the tensorators, `π`), in `Aut(𝟙 (((I⊗I)⊗I)⊗I))`. -/
def aHatULU : 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) ≅ 𝟙 (((I ⊗ I) ⊗ I) ⊗ I) :=
  relClass (compCounit εV₁ εUUL) routeA routeB (Iso.refl (aU ≫ (ULU ≫ La B)))

/-- The π-route reference of the inner word `((U⊗L_I)⊗U) ⊙ a ⊙ (U⊗b)`: tail collapse, then `τ_T`. -/
def ρπ (β : Lb B ≅ 𝟙 (I ⊗ I)) : ULU ≫ (La B ≫ Ub) ≅ La₂ B ≫ (Ua ≫ UUL) := whiskerLeftIso ULU (cRT β) ≪≫ τT

/-- Counit of the base `a₂ ⊙ (U⊗a) ⊙ (U⊗(U⊗L_I))`. -/
def εA₂ : (La₂ B ≫ (Ua ≫ UUL)) ≫ (((𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunitInv I)) ≫ Uā) ≫ Lā₂ B) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) :=
  compCounit εC2 (compCounit εUa εUUL)
/-- Its unit. -/
def ηA₂ : 𝟙 (I ⊗ (I ⊗ I)) ≅ (((𝟙 I ⊗ₘ (𝟙 I ⊗ₘ lunitInv I)) ≫ Uā) ≫ Lā₂ B) ≫ (La₂ B ≫ (Ua ≫ UUL)) :=
  compUnit ηC2 (compUnit ηUa ηUUL)

/-- **`n̂_{R,tgt} = tr_R(b̂_{(L_I,U)}) + â_{(U,L_I,U)} + tr_{a⊗U}(tr_{T_W}(b̂_{(L_I,U)}))`** at BU's `σ₁L`: the head letter is `bHatLU β b₂a`
transported along `R_{(I⊗I)⊗I}`, the tail letter is `bHatLU β b₂a` transported along `L_{(I⊗I)⊗I}` then `a₂` (= `T_W`) then `a⊗U`,
the middle letter `assocNat (U,L_I,U)` has class 0 against the π-route, and the junction of BU's route with the π-route is `aHatULU`. -/
theorem nRTgt_eq (β : Lb B ≅ 𝟙 (I ⊗ I)) (b₂a : Lb₂ B ≅ La B) :
    nRTgt β b₂a σ₁L =
      autTransport εRI3 (bHatLU β b₂a) + aHatULU + autTransport εaU (autTransport εTW (bHatLU β b₂a)) := by
  have e₁ : (α_ LUU bU (La B ≫ Ub)).symm.symm ≪≫ (whiskerLeftIso LUU (refRTgt β) ≪≫ σ₁L) =
      whiskerRightIso (hR₁ β) (La B ≫ Ub) ≪≫ σTR β := by
    rw [σ₁L_eq]
    ext
    simp only [refRTgt, hR₁, σTR, cRT, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = (LUU ◁ (trivbU β).hom ≫ (ρ_ LUU).hom) ▷ (La B ≫ Ub) ≫
            (LUU ◁ (La B ◁ (trivUb β).hom ≫ (ρ_ (La B)).hom) ≫ (tensorRightIso₁₁ refLU I).hom ▷ La B) ≫ σ₁Lrest.hom := by
          bicategory
      _ = (LUU ◁ (trivbU β).hom ≫ (ρ_ LUU).hom) ▷ (La B ≫ Ub) ≫
            ((tensorRightIso₁₁ refLU I).hom ▷ (La B ≫ Ub) ≫ RU ◁ (La B ◁ (trivUb β).hom ≫ (ρ_ (La B)).hom)) ≫
            σ₁Lrest.hom := by
          rw [whisker_exchange]
      _ = _ := by bicategory
  have e₃ : (α_ b₂U ULU (La B ≫ Ub)).symm ≪≫ (whiskerRightIso (hR₂ b₂a) (La B ≫ Ub) ≪≫ σTR β) =
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))) (ULU ≫ (La B ≫ Ub)) ≪≫ whiskerLeftIso aU (whiskerLeftIso ULU (cRT β))) ≪≫ routeA := by
    ext
    simp only [hR₂, σTR, cRT, routeA, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))).hom ▷ (ULU ≫ (La B ≫ Ub)) ≫ (α_ aU ULU (La B ≫ Ub)).inv ≫
            (((tensorRightComp (La B) UL I).hom ≫ (tensorRightIso₁₁ refAUL I).hom) ▷ (La B ≫ Ub) ≫
              RU ◁ (La B ◁ (trivUb β).hom ≫ (ρ_ (La B)).hom)) ≫ σ₁Lrest.hom := by
          bicategory
      _ = ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))).hom ▷ (ULU ≫ (La B ≫ Ub)) ≫ (α_ aU ULU (La B ≫ Ub)).inv ≫
            ((aU ≫ ULU) ◁ (La B ◁ (trivUb β).hom ≫ (ρ_ (La B)).hom) ≫
              ((tensorRightComp (La B) UL I).hom ≫ (tensorRightIso₁₁ refAUL I).hom) ▷ La B) ≫ σ₁Lrest.hom := by
          rw [← whisker_exchange]
      _ = _ := by bicategory
  have e₃π : (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))) (ULU ≫ (La B ≫ Ub)) ≪≫ whiskerLeftIso aU (whiskerLeftIso ULU (cRT β))) ≪≫ routeB =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))) (ULU ≫ (La B ≫ Ub)) ≪≫ (whiskerLeftIso aU (ρπ β) ≪≫ σπ) := by
    ext
    simp [routeB, ρπ]
  have e₄ : (α_ b₂U (La₂ B ≫ Ub₂) UUL).symm ≪≫ whiskerRightIso (refR₂Tgt b₂a) UUL =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))) ((La₂ B ≫ Ub₂) ≫ UUL) ≪≫
        (whiskerLeftIso aU (α_ (La₂ B) Ub₂ UUL ≪≫ whiskerLeftIso (La₂ B) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂a)) UUL)) ≪≫ σπ) := by
    ext
    simp only [refR₂Tgt, σπ, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  -- inner refs
  have e₅ : (α_ ULU (La B) Ub).symm.symm ≪≫ ρπ β =
      whiskerRightIso (assocNat (𝟙 I) (lunit I) (𝟙 I)) Ub ≪≫
        (whiskerLeftIso (La₂ B ≫ ULU') (trivUb β) ≪≫ ρ_ (La₂ B ≫ ULU') ≪≫
          whiskerLeftIso (La₂ B) (tensorLeftIso₁₁ I (refLU ≪≫ refAUL.symm) ≪≫ (tensorLeftComp I (La B) UL).symm)) := by
    ext
    simp only [ρπ, τT, cRT, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
    calc _ = (ULU ≫ La B) ◁ (trivUb β).hom ≫ (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom ▷ 𝟙 (I ⊗ (I ⊗ I)) ≫
            (ρ_ (La₂ B ≫ ULU')).hom ≫
            La₂ B ◁ ((tensorLeftIso₁₁ I (refLU ≪≫ refAUL.symm)).hom ≫ (tensorLeftComp I (La B) UL).inv) := by
          bicategory
      _ = (assocNat (𝟙 I) (lunit I) (𝟙 I)).hom ▷ Ub ≫ (La₂ B ≫ ULU') ◁ (trivUb β).hom ≫
            (ρ_ (La₂ B ≫ ULU')).hom ≫
            La₂ B ◁ ((tensorLeftIso₁₁ I (refLU ≪≫ refAUL.symm)).hom ≫ (tensorLeftComp I (La B) UL).inv) := by
          rw [whisker_exchange_assoc]
      _ = _ := by bicategory
  have e₆ : (α_ (La₂ B) ULU' Ub).symm ≪≫
      (whiskerLeftIso (La₂ B ≫ ULU') (trivUb β) ≪≫ ρ_ (La₂ B ≫ ULU') ≪≫
        whiskerLeftIso (La₂ B) (tensorLeftIso₁₁ I (refLU ≪≫ refAUL.symm) ≪≫ (tensorLeftComp I (La B) UL).symm)) =
      whiskerLeftIso (La₂ B) (tailR₁ β) := by
    ext
    simp only [tailR₁, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    bicategory
  have e₇ : (α_ (La₂ B) Ub₂ UUL).symm ≪≫ (α_ (La₂ B) Ub₂ UUL ≪≫ whiskerLeftIso (La₂ B) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂a)) UUL)) =
      whiskerLeftIso (La₂ B) (tailR₂ b₂a) := by
    ext
    simp [tailR₂]
  -- the A-term
  have hA : relClass (compCounit εV₁ εUUL)
      ((α_ LUU bU (La B ≫ Ub)).symm.symm ≪≫ (whiskerLeftIso LUU (refRTgt β) ≪≫ σ₁L))
      (whiskerRightIso (hR₂ b₂a) (La B ≫ Ub) ≪≫ σTR β)
      (whiskerRightIso (whiskerNatRight (braidNat (lunit I) (𝟙 I)) (𝟙 I)) (La B ≫ Ub)) =
      autTransport εRI3 (bHatLU β b₂a) := by
    rw [e₁, relClass_head εRU ηRU (εQR β) (ηQR β) (compCounit εV₁ εUUL) (σTR β) (hR₁ β) (hR₂ b₂a)
      (whiskerNatRight (braidNat (lunit I) (𝟙 I)) (𝟙 I)), headR_eq]
  -- the B-term
  have hB : relClass (compCounit εV₁ εUUL)
      ((α_ b₂U ULU (La B ≫ Ub)).symm ≪≫ (whiskerRightIso (hR₂ b₂a) (La B ≫ Ub) ≪≫ σTR β))
      ((α_ b₂U (La₂ B ≫ Ub₂) UUL).symm ≪≫ whiskerRightIso (refR₂Tgt b₂a) UUL)
      (whiskerLeftIso b₂U ((α_ ULU (La B) Ub).symm ≪≫ whiskerRightIso (assocNat (𝟙 I) (lunit I) (𝟙 I)) Ub ≪≫
        α_ (La₂ B) ULU' Ub ≪≫ whiskerLeftIso (La₂ B) (whiskerNatLeft (𝟙 I) (braidNat (lunit I) (𝟙 I))) ≪≫
        (α_ (La₂ B) Ub₂ UUL).symm)) =
      aHatULU + autTransport εaU (autTransport εTW (bHatLU β b₂a)) := by
    rw [← Iso.refl_trans (whiskerLeftIso b₂U _),
      relClass_trans _ _ ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))) (ULU ≫ (La B ≫ Ub)) ≪≫ whiskerLeftIso aU (whiskerLeftIso ULU (cRT β))) ≪≫ routeB)
        _ _ _,
      e₃, relClass_refl_conj, e₃π, e₄,
      relClass_headChange (compCounit εV₁ εUUL) ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))) _ (whiskerLeftIso aU (ρπ β) ≪≫ σπ)
        (whiskerLeftIso aU (α_ (La₂ B) Ub₂ UUL ≪≫ whiskerLeftIso (La₂ B) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂a)) UUL)) ≪≫ σπ),
      relClass_tail εaU ηaU εA₂ ηA₂ (compCounit εV₁ εUUL) σπ (ρπ β)
        (α_ (La₂ B) Ub₂ UUL ≪≫ whiskerLeftIso (La₂ B) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂a)) UUL)) _,
      relClass_trans _ _ ((α_ ULU (La B) Ub).symm.symm ≪≫ ρπ β) _ _ _, relClass_glue,
      relClass_trans _ _ (whiskerLeftIso (La₂ B ≫ ULU') (trivUb β) ≪≫ ρ_ (La₂ B ≫ ULU') ≪≫
          whiskerLeftIso (La₂ B) (tensorLeftIso₁₁ I (refLU ≪≫ refAUL.symm) ≪≫ (tensorLeftComp I (La B) UL).symm)) _ _ _,
      e₅, relClass_self_src,
      relClass_trans _ _ ((α_ (La₂ B) ULU' Ub).symm ≪≫
          (whiskerLeftIso (La₂ B ≫ ULU') (trivUb β) ≪≫ ρ_ (La₂ B ≫ ULU') ≪≫
            whiskerLeftIso (La₂ B) (tensorLeftIso₁₁ I (refLU ≪≫ refAUL.symm) ≪≫ (tensorLeftComp I (La B) UL).symm))) _ _ _,
      relClass_glue,
      relClass_trans _ _ ((α_ (La₂ B) Ub₂ UUL).symm ≪≫
          (α_ (La₂ B) Ub₂ UUL ≪≫ whiskerLeftIso (La₂ B) (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂a)) UUL))) _ _ _,
      relClass_self_src, e₆, e₇]
    unfold εA₂
    rw [relClass_whiskerLeft εC2 (compCounit εUa εUUL) (tailR₁ β) (tailR₂ b₂a)
      (whiskerNatLeft (𝟙 I) (braidNat (lunit I) (𝟙 I))), tailR_eq, autTransport_TW]
    unfold aHatULU
    simp only [AutId.trans_eq_add, AutId.refl_eq_zero, zero_add, add_zero]
  -- assemble
  unfold nRTgt hexRTgtNat compNat
  rw [relClass_trans _ _ ((α_ LUU bU (La B ≫ Ub)).symm.symm ≪≫ (whiskerLeftIso LUU (refRTgt β) ≪≫ σ₁L)) _ _ _,
    relClass_glue,
    relClass_trans _ _ (whiskerRightIso (hR₂ b₂a) (La B ≫ Ub) ≪≫ σTR β) _ _ _,
    relClass_trans _ _ ((α_ b₂U ULU (La B ≫ Ub)).symm ≪≫ (whiskerRightIso (hR₂ b₂a) (La B ≫ Ub) ≪≫ σTR β)) _ _ _,
    relClass_glue,
    relClass_trans _ _ ((α_ b₂U (La₂ B ≫ Ub₂) UUL).symm ≪≫ whiskerRightIso (refR₂Tgt b₂a) UUL) _ _ _,
    relClass_self_src, hA, hB]
  simp only [AutId.trans_eq_add, AutId.refl_eq_zero, zero_add, add_zero, add_assoc]

end Cattrace.BraidedMonoidalBicategory.Shuffle22
