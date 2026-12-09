import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Mathlib.CategoryTheory.Whiskering

/-!
# Slot-generic cells for the slot family of `γ₁`: contents, bricks and wrappers as natural isomorphisms

DAG node `lem_slot_family_gamma1_natural` (the naturality of the pair-form slot family `ρ_Z = gamma1Slot d M N P Z` of
`def_3_fold_twisting_gamma1` in the slot `Z`, theorem `gamma1Slot_natural` of
`Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Bridges`). The proof is the NatIso route of `lem_pentagon_slot_family_natural`
(`NAT_INTERFACE.md`): every generated step of `gamma1Slot` is mirrored by a natural isomorphism of the slot functors
(`Cattrace.Bicategory.Monoidal.SlotGenericCells`, section "Natural isomorphisms of the slot functors"), whose component at
`Z` is the step by definition. This module adds what the `gamma1slot` configuration needs beyond the pentagon's toolkit:

* **slot contents**: in `gamma1Slot` the slot does not stay a bare `Z`; after `slotConj` it is `b' ⊙ Z ⊙ b`, and after
  `slotBoxSinkFuse` it is the sink `Z ⊙ X_P ⊙ C*_2 : A ⊗ A* ⟶ I`. So the bricks are stated for a *content functor*
  `K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)` (or `⥤ (y₁ ⊗ y₂ ⟶ I)` for the sinks) in place of `𝟭`: `slotBlockFK K R`,
  `sinkBlockFK K R`, and the `…NatK` versions of the pentagon's bricks (`slotPastNatK`, `slotTopInsertNatK`,
  `srcBottomPastNatK`, `slotAcrossCrossWNatK`), with components `brick (K.obj Z)`; at `K = 𝟭 _` they are the landed ones
  up to `𝟭 _ ⋙ G ≡ G`;
* **new bricks**: `blockInterchange` in either argument, `sinkBottomPast` in either argument, `sinkTopEmptyPast` in either
  argument, `slotConj`, `slotConjCancel`, `slotBoxSinkFuse`, `slideOverT` (in the sink), `enclosedSlideOverT` (in the second
  sink), each with its whiskered naturality lemma and its natural iso;
* **wrappers** beyond `tlComp₂₂Nat*`: `tlComp₃₁`, `tlComp₁₂`, `tlComp₂₃`, `tlComp₂₂Top` on natural isos, in the side patterns
  the configuration uses.

Conventions as in `SlotGenericCells`: words are right-nested `compPairF` trees of `constF` leaves (a factor without the
slot is the constant of its whole text), `K ⋙ tensorRF (𝟙 R) _ _` for `K Z ⊗ₘ 𝟙 R`, `G ⋙ tensorLF (𝟙 W) _ _` for
`𝟙 W ⊗ₘ G Z`; every component at `Z` is the generated 2-cell by definition (`NatIso.ofComponents`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Contents

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {X Y : B}

/-- The slot block with its content given by a functor `K` of the slot: `Z ↦ a• ≫ (K Z ⊗ₘ 𝟙 R) ≫ a`
(`slotBlockF y₁ y₂ R = slotBlockFK (𝟭 _) R` up to `𝟭 _ ⋙ G ≡ G`). -/
abbrev slotBlockFK {y₁ y₂ : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)) (R : B) :
    (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ y₁ ⊗ (y₂ ⊗ R)) :=
  compPairF (constF X Y (assocInv y₁ y₂ R))
    (compPairF (K ⋙ tensorRF (𝟙 R) _ _) (constF X Y (assoc y₁ y₂ R)))

/-- The sink block with its content given by a functor `K` of the slot: `Z ↦ a• ≫ (K Z ⊗ₘ 𝟙 R) ≫ L_R`. -/
abbrev sinkBlockFK {y₁ y₂ : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ unitObj B)) (R : B) :
    (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R) :=
  compPairF (constF X Y (assocInv y₁ y₂ R))
    (compPairF (K ⋙ tensorRF (𝟙 R) _ _) (constF X Y (lunit R)))

example {y₁ y₂ : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)) (R : B) (Z : X ⟶ Y) :
    (slotBlockFK K R).obj Z = (assocInv y₁ y₂ R ≫ (K.obj Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) := rfl

example {y₁ y₂ : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ unitObj B)) (R : B) (Z : X ⟶ Y) :
    (sinkBlockFK K R).obj Z = (assocInv y₁ y₂ R ≫ (K.obj Z ⊗ₘ 𝟙 R) ≫ lunit R) := rfl

end Contents

section BricksK

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X Y : B}

/-- `slotPast (K Z) G` as a natural iso of the slot functors, for a content functor `K`. -/
def slotPastNatK {y₁ y₂ : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)) {R R' : B} (G : R ⟶ R') :
    compPairF (constF X Y (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G))) (slotBlockFK K R') ≅
      compPairF (slotBlockFK K R) (constF X Y (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G))) :=
  NatIso.ofComponents (fun Z => slotPast (K.obj Z) G) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorRF_obj, tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      using slotPast_natural (K.map π) G)

/-- `slotTopInsert (K Z) S` as a natural iso, for a content functor `K`. -/
def slotTopInsertNatK {y₁ y₂ : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)) {z : B} (S : unitObj B ⟶ z) :
    compPairF K (constF X Y (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S)))) ≅
      compPairF (constF X Y (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S)))) (slotBlockFK K z) :=
  NatIso.ofComponents (fun Z => slotTopInsert (K.obj Z) S) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorRF_obj, tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      using slotTopInsert_natural (K.map π) S)

/-- `srcBottomPast S (K Z)` as a natural iso in the passed event, for a content functor `K : … ⥤ (R ⟶ R')`. -/
def srcBottomPastNatK {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (K : (X ⟶ Y) ⥤ (R ⟶ R')) :
    compPairF K (constF X Y (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R')) ≅
      compPairF (constF X Y (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R))
        ((K ⋙ tensorLF (𝟙 z₂) R R') ⋙ tensorLF (𝟙 z₁) _ _) :=
  NatIso.ofComponents (fun Z => srcBottomPast S (K.obj Z)) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorLF_obj, tensorLF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      using srcBottomPast_natural_right S (K.map π))

/-- `blockInterchange f (K Z)` as a natural iso in its second 1-cell (`blockInterchange_natural_right`). -/
def blockInterchangeNatKRight {X₀ X₀' Y₀ Y₀' : B} (f : X₀ ⟶ X₀') (K : (X ⟶ Y) ⥤ (Y₀ ⟶ Y₀')) :
    compPairF (K ⋙ tensorLF (𝟙 X₀) Y₀ Y₀') (constF X Y (f ⊗ₘ 𝟙 Y₀')) ≅
      compPairF (constF X Y (f ⊗ₘ 𝟙 Y₀)) (K ⋙ tensorLF (𝟙 X₀') Y₀ Y₀') :=
  NatIso.ofComponents (fun Z => blockInterchange f (K.obj Z)) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorLF_obj, tensorLF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      using blockInterchange_natural_right f (K.map π))

/-- `blockInterchange (K Z) g` as a natural iso in its first 1-cell (`blockInterchange_natural_left`). -/
def blockInterchangeNatKLeft {X₀ X₀' Y₀ Y₀' : B} (K : (X ⟶ Y) ⥤ (X₀ ⟶ X₀')) (g : Y₀ ⟶ Y₀') :
    compPairF (constF X Y (𝟙 X₀ ⊗ₘ g)) (K ⋙ tensorRF (𝟙 Y₀') X₀ X₀') ≅
      compPairF (K ⋙ tensorRF (𝟙 Y₀) X₀ X₀') (constF X Y (𝟙 X₀' ⊗ₘ g)) :=
  NatIso.ofComponents (fun Z => blockInterchange (K.obj Z) g) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorRF_obj, tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      using blockInterchange_natural_left (K.map π) g)

end BricksK

section BraidedK

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {X Y : B}

open Cattrace.BraidedMonoidalBicategory

/-- `slotAcrossCrossW z (K Z) T` as a natural iso, for a content functor `K` (the crossing word as in `acwW0`). -/
noncomputable def slotAcrossCrossWNatK {y₁ y₂ : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)) (z T : B) :
    compPairF (slotBlockFK K T ⋙ tensorLF (𝟙 z) _ _)
        (constF X Y ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
          (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T)))) ≅
      compPairF
        (constF X Y ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
          (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T))))
        (slotBlockFK K (z ⊗ T)) :=
  NatIso.ofComponents (fun Z => slotAcrossCrossW z (K.obj Z) T) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorLF_obj, tensorLF_map, tensorRF_obj, tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp,
      Category.comp_id] using slotAcrossCrossW_natural y₁ y₂ z T (K.map π))

end BraidedK

section SinkBottomPast

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X Y : B}
variable {y₁ y₂ : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ unitObj B)) {R R' : B} (E : R ⟶ R')

local notation "cc" u => constF X Y u

/-! `sinkBottomPast F E` (`NecklaceMoves`: a sink `F` on the pair passes the event `E` below it) with the sink `F = K Z` a
functor of the slot: `Iso.refl ≪⊗≫ [a•-naturality, unit constraint] ≪⊗≫ [blockInterchange F E] ≪⊗≫ [L-naturality] ≪⊗≫ Iso.refl`,
mirrored stage by stage (the words between the stages as trees, the glue by `glueNat`). -/

/-- The source word `(𝟙 y₁ ⊗ (𝟙 y₂ ⊗ E)) ≫ sink block F R'`. -/
abbrev sbpW0 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (cc (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E))) (sinkBlockFK K R')
abbrev sbpW1 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (compPairF (cc (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E))) (cc (assocInv y₁ y₂ R')))
    (compPairF (K ⋙ tensorRF (𝟙 R') _ _) (cc (lunit R')))
abbrev sbpW1' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (compPairF (cc (assocInv y₁ y₂ R)) (cc (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)))
    (compPairF (K ⋙ tensorRF (𝟙 R') _ _) (cc (lunit R')))
abbrev sbpW2 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (cc (assocInv y₁ y₂ R))
    (compPairF (compPairF (cc (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)) (K ⋙ tensorRF (𝟙 R') _ _)) (cc (lunit R')))
abbrev sbpW2' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (cc (assocInv y₁ y₂ R))
    (compPairF (compPairF (K ⋙ tensorRF (𝟙 R) _ _) (cc (𝟙 (unitObj B) ⊗ₘ E))) (cc (lunit R')))
abbrev sbpW3 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (cc (assocInv y₁ y₂ R))
    (compPairF (K ⋙ tensorRF (𝟙 R) _ _) (compPairF (cc (𝟙 (unitObj B) ⊗ₘ E)) (cc (lunit R'))))
abbrev sbpW3' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (cc (assocInv y₁ y₂ R))
    (compPairF (K ⋙ tensorRF (𝟙 R) _ _) (compPairF (cc (lunit R)) (cc E)))
/-- The target word `sink block F R ≫ E`. -/
abbrev sbpW4 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (sinkBlockFK K R) (cc E)

example (Z : X ⟶ Y) : (sbpW0 K E).obj Z =
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ (assocInv y₁ y₂ R' ≫ (K.obj Z ⊗ₘ 𝟙 R') ≫ lunit R') := rfl
example (Z : X ⟶ Y) : (sbpW4 K E).obj Z =
    (assocInv y₁ y₂ R ≫ (K.obj Z ⊗ₘ 𝟙 R) ≫ lunit R) ≫ E := rfl

/-- Stage 1: the pseudonaturality of `a•` at `(𝟙, 𝟙, E)` and the unit constraint, on the first two (constant) factors. -/
def sbpP1 : sbpW1 K E ≅ sbpW1' K E :=
  compPairNatIsoLeft
    (constPairNatIso (assocInvNat (𝟙 y₁) (𝟙 y₂) E ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ E))) _
/-- Stage 2: `blockInterchange (K Z) E`, natural in the sink. -/
def sbpP2 : sbpW2 K E ≅ sbpW2' K E :=
  compPairNatIsoRight _ (compPairNatIsoLeft (blockInterchangeNatKLeft K E) _)
/-- Stage 3: the pseudonaturality of `L` at `E` (constant). -/
def sbpP3 : sbpW3 K E ≅ sbpW3' K E :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (constPairNatIso (lunitNat E)))

/-- `sinkBottomPast (K Z) E` as a natural iso of the slot functors, natural in the sink `K Z`. -/
def sinkBottomPastNatLeft : sbpW0 K E ≅ sbpW4 K E :=
  reflNat _ ≪≫ glueNat _ _ (by slot_glue) ≪≫ sbpP1 K E ≪≫ glueNat _ _ (by slot_glue) ≪≫ sbpP2 K E ≪≫
    glueNat _ _ (by slot_glue) ≪≫ sbpP3 K E ≪≫ glueNat _ _ (by slot_glue) ≪≫ reflNat _

/-- The component at `Z` is the brick. -/
theorem sinkBottomPastNatLeft_app (Z : X ⟶ Y) :
    (sinkBottomPastNatLeft K E).app Z = sinkBottomPast (K.obj Z) E := rfl

end SinkBottomPast

section Atoms

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X Y : B}

local notation "cc" u => constF X Y u

/-! ### Atoms with a content functor: the tensorators, unit constraints and pseudonaturality cells at `K Z` -/

/-- `tensorLeftComp W (K Z) y`, natural in the first factor (`DualPair.tensorLeftComp_natural_left`). -/
def tensorLeftCompNatLeft (W : B) {a b c : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) (y : b ⟶ c) :
    compPairF (K ⋙ tensorLF (𝟙 W) a b) (cc (𝟙 W ⊗ₘ y)) ≅ compPairF K (cc y) ⋙ tensorLF (𝟙 W) a c :=
  NatIso.ofComponents (fun Z => tensorLeftComp W (K.obj Z) y) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, whiskerLeft_id,
      Category.comp_id]
    exact DualPair.tensorLeftComp_natural_left W (K.map π) y)

/-- `tensorLeftComp W x (K Z)`, natural in the second factor (`DualPair.tensorLeftComp_natural_right`). -/
def tensorLeftCompNatRight (W : B) {a b c : B} (x : a ⟶ b) (K : (X ⟶ Y) ⥤ (b ⟶ c)) :
    compPairF (cc (𝟙 W ⊗ₘ x)) (K ⋙ tensorLF (𝟙 W) b c) ≅ compPairF (cc x) K ⋙ tensorLF (𝟙 W) a c :=
  NatIso.ofComponents (fun Z => tensorLeftComp W x (K.obj Z)) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map, id_whiskerRight,
      Category.id_comp]
    exact DualPair.tensorLeftComp_natural_right W x (K.map π))

/-- `tensorLeftComp₃ W (K Z) y z`, natural in the first factor (`y ≫ z` the constant of its whole text). -/
def tensorLeftComp₃NatFirst (W : B) {a b c d : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) (y : b ⟶ c) (z : c ⟶ d) :
    compPairF (K ⋙ tensorLF (𝟙 W) a b) (compPairF (cc (𝟙 W ⊗ₘ y)) (cc (𝟙 W ⊗ₘ z))) ≅
      compPairF K (cc (y ≫ z)) ⋙ tensorLF (𝟙 W) a d :=
  compPairNatIsoRight _ (constMergeNatIso (tensorLeftComp W y z)) ≪≫ tensorLeftCompNatLeft W K (y ≫ z)

/-- `tensorLeftComp₃ W x y (K Z)`, natural in the last factor. -/
def tensorLeftComp₃NatLast (W : B) {a b c d : B} (x : a ⟶ b) (y : b ⟶ c) (K : (X ⟶ Y) ⥤ (c ⟶ d)) :
    compPairF (cc (𝟙 W ⊗ₘ x)) (compPairF (cc (𝟙 W ⊗ₘ y)) (K ⋙ tensorLF (𝟙 W) c d)) ≅
      compPairF (cc x) (compPairF (cc y) K) ⋙ tensorLF (𝟙 W) a d :=
  compPairNatIsoRight _ (tensorLeftCompNatRight W y K) ≪≫ tensorLeftCompNatRight W x (compPairF (cc y) K)

/-- `tensorRightComp₃ x (K Z) z V`, natural in the middle factor. -/
def tensorRightComp₃NatMid {a b c d : B} (x : a ⟶ b) (K : (X ⟶ Y) ⥤ (b ⟶ c)) (z : c ⟶ d) (V : B) :
    compPairF (cc (x ⊗ₘ 𝟙 V)) (compPairF (K ⋙ tensorRF (𝟙 V) b c) (cc (z ⊗ₘ 𝟙 V))) ≅
      compPairF (cc x) (compPairF K (cc z)) ⋙ tensorRF (𝟙 V) a d :=
  compPairNatIsoRight _ (tensorRightCompNatLeft K z V) ≪≫ tensorRightCompNatRight x (compPairF K (cc z)) V

/-- `tensorRightComp₃ (K Z) y z V`, natural in the first factor (`y ≫ z` the constant of its whole text). -/
def tensorRightComp₃NatFirst {a b c d : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) (y : b ⟶ c) (z : c ⟶ d) (V : B) :
    compPairF (K ⋙ tensorRF (𝟙 V) a b) (compPairF (cc (y ⊗ₘ 𝟙 V)) (cc (z ⊗ₘ 𝟙 V))) ≅
      compPairF K (cc (y ≫ z)) ⋙ tensorRF (𝟙 V) a d :=
  compPairNatIsoRight _ (constMergeNatIso (tensorRightComp y z V)) ≪≫ tensorRightCompNatLeft K (y ≫ z) V

example {a b c d : B} (x : a ⟶ b) (K : (X ⟶ Y) ⥤ (b ⟶ c)) (z : c ⟶ d) (V : B) (Z : X ⟶ Y) :
    (tensorRightComp₃NatMid x K z V).app Z = tensorRightComp₃ x (K.obj Z) z V := rfl
example {a b c d : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) (y : b ⟶ c) (z : c ⟶ d) (V : B) (Z : X ⟶ Y) :
    (tensorRightComp₃NatFirst K y z V).app Z = tensorRightComp₃ (K.obj Z) y z V := rfl
example (W : B) {a b c d : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) (y : b ⟶ c) (z : c ⟶ d) (Z : X ⟶ Y) :
    (tensorLeftComp₃NatFirst W K y z).app Z = tensorLeftComp₃ W (K.obj Z) y z := rfl
example (W : B) {a b c d : B} (x : a ⟶ b) (y : b ⟶ c) (K : (X ⟶ Y) ⥤ (c ⟶ d)) (Z : X ⟶ Y) :
    (tensorLeftComp₃NatLast W x y K).app Z = tensorLeftComp₃ W x y (K.obj Z) := rfl

/-- The unit constraint `tensorIdLeft X₁ Y₁ s` is natural in `s`. -/
theorem tensorIdLeft_natural (X₁ Y₁ : B) {Z W : B} {s s' : Z ⟶ W} (η : s ⟶ s') :
    (tensorFun B).map₂ (𝟙 (𝟙 X₁ ⊗ₘ 𝟙 Y₁) ×ₘ η) ≫ (tensorIdLeft X₁ Y₁ s').hom =
      (tensorIdLeft X₁ Y₁ s).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (X₁ ⊗ Y₁)) ×ₘ η) := by
  simp only [tensorIdLeft, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- `tensorIdLeft X₁ Y₁ (K Z)` as a natural iso. -/
def tensorIdLeftNat (X₁ Y₁ : B) {a b : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) :
    K ⋙ tensorLF (𝟙 X₁ ⊗ₘ 𝟙 Y₁) a b ≅ K ⋙ tensorLF (𝟙 (X₁ ⊗ Y₁)) a b :=
  NatIso.ofComponents (fun Z => tensorIdLeft X₁ Y₁ (K.obj Z)) (fun π => tensorIdLeft_natural X₁ Y₁ (K.map π))

/-- The pseudonaturality cell of `a•` at `(𝟙 y₁, 𝟙 y₂, K Z)`, natural in `Z`. -/
def assocInvNatThirdNat (y₁ y₂ : B) {a b : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) :
    compPairF ((K ⋙ tensorLF (𝟙 y₂) a b) ⋙ tensorLF (𝟙 y₁) _ _) (cc (assocInv y₁ y₂ b)) ≅
      compPairF (cc (assocInv y₁ y₂ a)) (K ⋙ tensorLF (𝟙 y₁ ⊗ₘ 𝟙 y₂) a b) :=
  NatIso.ofComponents (fun Z => assocInvNat (𝟙 y₁) (𝟙 y₂) (K.obj Z)) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map,
      id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    have e := (assocEquiv B).inv.naturality_naturality (a := (y₁, y₂, a)) (b := (y₁, y₂, b))
      (f := 𝟙 y₁ ×ₘ (𝟙 y₂ ×ₘ K.obj Z)) (g := 𝟙 y₁ ×ₘ (𝟙 y₂ ×ₘ K.obj Z')) (𝟙 (𝟙 y₁) ×ₘ (𝟙 (𝟙 y₂) ×ₘ K.map π))
    have h : (assocSource B (tensorFun B)).map₂ (a := (y₁, y₂, a)) (b := (y₁, y₂, b))
          (𝟙 (𝟙 y₁) ×ₘ (𝟙 (𝟙 y₂) ×ₘ K.map π)) = (tensorFun B).map₂ (𝟙 (𝟙 y₁ ⊗ₘ 𝟙 y₂) ×ₘ K.map π) := by
      show (tensorFun B).map₂ (a := (y₁ ⊗ y₂, a)) (b := (y₁ ⊗ y₂, b))
        ((tensorFun B).map₂ (a := (y₁, y₂)) (b := (y₁, y₂)) (𝟙 (𝟙 y₁) ×ₘ 𝟙 (𝟙 y₂)) ×ₘ K.map π) = _
      rw [show (𝟙 (𝟙 y₁) ×ₘ 𝟙 (𝟙 y₂) : (𝟙 y₁, 𝟙 y₂) ⟶ (𝟙 y₁, 𝟙 y₂)) = 𝟙 (𝟙 y₁, 𝟙 y₂) from rfl,
        PrelaxFunctor.map₂_id]
      rfl
    rw [h] at e
    exact e)

/-- The pseudonaturality cell of `L` at `K Z`, natural in `Z`. -/
def lunitNatNatK {a b : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) :
    compPairF (K ⋙ tensorLF (𝟙 (unitObj B)) a b) (cc (lunit b)) ≅ compPairF (cc (lunit a)) K :=
  NatIso.ofComponents (fun Z => lunitNat (K.obj Z)) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map,
      id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact DualPair.lunitNat_natural (K.map π))

/-- The pseudonaturality cell of `R` at `K Z`, natural in `Z`. -/
def runitNatNatK {a b : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) :
    compPairF (K ⋙ tensorRF (𝟙 (unitObj B)) a b) (cc (runit b)) ≅ compPairF (cc (runit a)) K :=
  NatIso.ofComponents (fun Z => runitNat (K.obj Z)) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map,
      id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact runitNat_natural (K.map π))

end Atoms

section WrappersGamma1

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X Y : B}

local notation "cc" u => constF X Y u

/-! ### The wrappers `tlComp₃₁`, `tlComp₁₂`, `tlComp₂₃`, `tlComp₂₂Top` on natural isos, in the side patterns of
`gamma1Slot`: `tlWhisk W (h Z)` is `Functor.isoWhiskerRight h (tensorLF (𝟙 W) _ _)` (its component is `(tensorLF …).mapIso (h.app Z)`,
which is `tlWhisk W (h.app Z)` by `rfl`). -/

/-- `tlComp₃₁ W` on a natural iso of three factors to one, the slot in the middle factor (and in the result). -/
def tlComp₃₁NatCSC (W : B) {a b c d : B} {x : a ⟶ b} {F : (X ⟶ Y) ⥤ (b ⟶ c)} {z : c ⟶ d} {G : (X ⟶ Y) ⥤ (a ⟶ d)}
    (h : compPairF (cc x) (compPairF F (cc z)) ≅ G) :
    compPairF (cc (𝟙 W ⊗ₘ x)) (compPairF (F ⋙ tensorLF (𝟙 W) b c) (cc (𝟙 W ⊗ₘ z))) ≅ G ⋙ tensorLF (𝟙 W) a d :=
  tensorLeftComp₃NatMid W x F z ≪≫ Functor.isoWhiskerRight h (tensorLF (𝟙 W) a d)

/-- `tensorLeftComp₃ W (K Z) y z`, natural in the first factor, the two constants kept apart on both sides (the words' trees:
the wrappers `tlComp₃₁ W (tlComp₃₁ W' _)` nest on this form). -/
def tensorLeftComp₃NatFirstSplit (W : B) {a b c d : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) (y : b ⟶ c) (z : c ⟶ d) :
    compPairF (K ⋙ tensorLF (𝟙 W) a b) (compPairF (cc (𝟙 W ⊗ₘ y)) (cc (𝟙 W ⊗ₘ z))) ≅
      compPairF K (compPairF (cc y) (cc z)) ⋙ tensorLF (𝟙 W) a d :=
  NatIso.ofComponents (fun Z => tensorLeftComp₃ W (K.obj Z) y z) (by
    intro Z Z' π
    have h := (tensorLeftComp₃NatFirst W K y z).hom.naturality π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map,
      id_whiskerRight, whiskerLeft_id, Category.comp_id] at h ⊢
    exact h)

/-- `tlComp₃₁ W` on a natural iso of three factors to one, the slot in the first factor (and in the result); the two constants
apart, as in the words' trees. -/
def tlComp₃₁NatSCC (W : B) {a b c d : B} {F : (X ⟶ Y) ⥤ (a ⟶ b)} {y : b ⟶ c} {z : c ⟶ d} {G : (X ⟶ Y) ⥤ (a ⟶ d)}
    (h : compPairF F (compPairF (cc y) (cc z)) ≅ G) :
    compPairF (F ⋙ tensorLF (𝟙 W) a b) (compPairF (cc (𝟙 W ⊗ₘ y)) (cc (𝟙 W ⊗ₘ z))) ≅ G ⋙ tensorLF (𝟙 W) a d :=
  tensorLeftComp₃NatFirstSplit W F y z ≪≫ Functor.isoWhiskerRight h (tensorLF (𝟙 W) a d)

/-- `tlComp₁₂ W` on a natural iso of one factor to two, the slot in the second factor of the result. -/
def tlComp₁₂NatCS (W : B) {a b c : B} {F : (X ⟶ Y) ⥤ (a ⟶ c)} {x : a ⟶ b} {G : (X ⟶ Y) ⥤ (b ⟶ c)}
    (h : F ≅ compPairF (cc x) G) :
    F ⋙ tensorLF (𝟙 W) a c ≅ compPairF (cc (𝟙 W ⊗ₘ x)) (G ⋙ tensorLF (𝟙 W) b c) :=
  Functor.isoWhiskerRight h (tensorLF (𝟙 W) a c) ≪≫ (tensorLeftCompNatRight W x G).symm

/-- `tlComp₂₃ W` on a natural iso of two factors to three, the slot in the second factor and in the third of the result. -/
def tlComp₂₃NatCS_CCS (W : B) {a b c b' c' : B} {x : a ⟶ b} {F : (X ⟶ Y) ⥤ (b ⟶ c)} {x' : a ⟶ b'} {y' : b' ⟶ c'}
    {G : (X ⟶ Y) ⥤ (c' ⟶ c)} (h : compPairF (cc x) F ≅ compPairF (cc x') (compPairF (cc y') G)) :
    compPairF (cc (𝟙 W ⊗ₘ x)) (F ⋙ tensorLF (𝟙 W) b c) ≅
      compPairF (cc (𝟙 W ⊗ₘ x')) (compPairF (cc (𝟙 W ⊗ₘ y')) (G ⋙ tensorLF (𝟙 W) c' c)) :=
  tensorLeftCompNatRight W x F ≪≫ Functor.isoWhiskerRight h (tensorLF (𝟙 W) a c) ≪≫ (tensorLeftComp₃NatLast W x' y' G).symm

/-- `(α_ (F Z) u v).symm` as a natural iso, the two constants merged in the source (one word factor `u ≫ v`) and apart in the
target. -/
def assocInvSplitNat {a b c d : B} (F : (X ⟶ Y) ⥤ (a ⟶ b)) (u : b ⟶ c) (v : c ⟶ d) :
    compPairF F (cc (u ≫ v)) ≅ compPairF (compPairF F (cc u)) (cc v) :=
  NatIso.ofComponents (fun Z => (α_ (F.obj Z) u v).symm) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Iso.symm_hom, whiskerLeft_id,
      Category.comp_id, associator_inv_naturality_left])

/-- `tlComp₂₂Top W` on a natural iso of pairs, the slot moving from the first factor to the second (`tlComp₂₂NatLR`); the top
pair `(𝟙 W ⊗ₘ v) ≫ runit W` of the source is one word factor (a merged constant), the target's second factor the pair with the
slot. -/
def tlComp₂₂TopNatLR (W : B) {a b b' : B} {Fa : (X ⟶ Y) ⥤ (a ⟶ b)} {v : b ⟶ unitObj B} {u' : a ⟶ b'}
    {Fb' : (X ⟶ Y) ⥤ (b' ⟶ unitObj B)} (h : compPairF Fa (cc v) ≅ compPairF (cc u') Fb') :
    compPairF (Fa ⋙ tensorLF (𝟙 W) a b) (cc ((𝟙 W ⊗ₘ v) ≫ runit W)) ≅
      compPairF (cc (𝟙 W ⊗ₘ u')) (compPairF (Fb' ⋙ tensorLF (𝟙 W) b' (unitObj B)) (cc (runit W))) :=
  assocInvSplitNat _ _ _ ≪≫ compPairNatIsoLeft (tlComp₂₂NatLR W h) (cc (runit W)) ≪≫ assocNatIso _ _ _

example (W : B) {a b c d : B} {x : a ⟶ b} {F : (X ⟶ Y) ⥤ (b ⟶ c)} {z : c ⟶ d} {G : (X ⟶ Y) ⥤ (a ⟶ d)}
    (h : compPairF (cc x) (compPairF F (cc z)) ≅ G) (Z : X ⟶ Y) :
    (tlComp₃₁NatCSC W h).app Z = tlComp₃₁ W (h.app Z) := rfl
example (W : B) {a b c d : B} {F : (X ⟶ Y) ⥤ (a ⟶ b)} {y : b ⟶ c} {z : c ⟶ d} {G : (X ⟶ Y) ⥤ (a ⟶ d)}
    (h : compPairF F (compPairF (cc y) (cc z)) ≅ G) (Z : X ⟶ Y) :
    (tlComp₃₁NatSCC W h).app Z = tlComp₃₁ W (h.app Z) := rfl
example (W : B) {a b c : B} {F : (X ⟶ Y) ⥤ (a ⟶ c)} {x : a ⟶ b} {G : (X ⟶ Y) ⥤ (b ⟶ c)}
    (h : F ≅ compPairF (cc x) G) (Z : X ⟶ Y) :
    (tlComp₁₂NatCS W h).app Z = tlComp₁₂ W (h.app Z) := rfl
example (W : B) {a b c b' c' : B} {x : a ⟶ b} {F : (X ⟶ Y) ⥤ (b ⟶ c)} {x' : a ⟶ b'} {y' : b' ⟶ c'}
    {G : (X ⟶ Y) ⥤ (c' ⟶ c)} (h : compPairF (cc x) F ≅ compPairF (cc x') (compPairF (cc y') G)) (Z : X ⟶ Y) :
    (tlComp₂₃NatCS_CCS W h).app Z = tlComp₂₃ W (h.app Z) := rfl
example (W : B) {a b b' : B} {Fa : (X ⟶ Y) ⥤ (a ⟶ b)} {v : b ⟶ unitObj B} {u' : a ⟶ b'}
    {Fb' : (X ⟶ Y) ⥤ (b' ⟶ unitObj B)} (h : compPairF Fa (cc v) ≅ compPairF (cc u') Fb') (Z : X ⟶ Y) :
    (tlComp₂₂TopNatLR W h).app Z = tlComp₂₂Top W (h.app Z) := rfl

end WrappersGamma1

section SinkBottomPastRight

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X Y : B}
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R' : B} (K : (X ⟶ Y) ⥤ (R ⟶ R'))

local notation "cc" u => constF X Y u

/-! `sinkBottomPast F E` with the passed event `E = K Z` a functor of the slot (the sink `F` constant). -/

abbrev sbprW0 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF ((K ⋙ tensorLF (𝟙 y₂) R R') ⋙ tensorLF (𝟙 y₁) _ _) (cc (assocInv y₁ y₂ R' ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R'))
abbrev sbprW1 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (compPairF ((K ⋙ tensorLF (𝟙 y₂) R R') ⋙ tensorLF (𝟙 y₁) _ _) (cc (assocInv y₁ y₂ R')))
    (compPairF (cc (F ⊗ₘ 𝟙 R')) (cc (lunit R')))
abbrev sbprW1' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (compPairF (cc (assocInv y₁ y₂ R)) (K ⋙ tensorLF (𝟙 (y₁ ⊗ y₂)) R R'))
    (compPairF (cc (F ⊗ₘ 𝟙 R')) (cc (lunit R')))
abbrev sbprW2 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (cc (assocInv y₁ y₂ R))
    (compPairF (compPairF (K ⋙ tensorLF (𝟙 (y₁ ⊗ y₂)) R R') (cc (F ⊗ₘ 𝟙 R'))) (cc (lunit R')))
abbrev sbprW2' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (cc (assocInv y₁ y₂ R))
    (compPairF (compPairF (cc (F ⊗ₘ 𝟙 R)) (K ⋙ tensorLF (𝟙 (unitObj B)) R R')) (cc (lunit R')))
abbrev sbprW3 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (cc (assocInv y₁ y₂ R))
    (compPairF (cc (F ⊗ₘ 𝟙 R)) (compPairF (K ⋙ tensorLF (𝟙 (unitObj B)) R R') (cc (lunit R'))))
abbrev sbprW3' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (cc (assocInv y₁ y₂ R)) (compPairF (cc (F ⊗ₘ 𝟙 R)) (compPairF (cc (lunit R)) K))
abbrev sbprW4 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ R') :=
  compPairF (cc (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) K

/-- Stage 1: the pseudonaturality of `a•` at `(𝟙, 𝟙, K Z)` and the unit constraint. -/
def sbprP1 : sbprW1 F K ≅ sbprW1' F K :=
  compPairNatIsoLeft (assocInvNatThirdNat y₁ y₂ K ≪≫ compPairNatIsoRight _ (tensorIdLeftNat y₁ y₂ K)) _
/-- Stage 2: `blockInterchange F (K Z)`. -/
def sbprP2 : sbprW2 F K ≅ sbprW2' F K :=
  compPairNatIsoRight _ (compPairNatIsoLeft (blockInterchangeNatKRight F K) _)
/-- Stage 3: the pseudonaturality of `L` at `K Z`. -/
def sbprP3 : sbprW3 F K ≅ sbprW3' F K :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (lunitNatNatK K))

/-- `sinkBottomPast F (K Z)` as a natural iso of the slot functors, natural in the passed event. -/
def sinkBottomPastNatRight : sbprW0 F K ≅ sbprW4 F K :=
  reflNat _ ≪≫ glueNat _ _ (by slot_glue) ≪≫ sbprP1 F K ≪≫ glueNat _ _ (by slot_glue) ≪≫ sbprP2 F K ≪≫
    glueNat _ _ (by slot_glue) ≪≫ sbprP3 F K ≪≫ glueNat _ _ (by slot_glue) ≪≫ reflNat _

theorem sinkBottomPastNatRight_app (Z : X ⟶ Y) :
    (sinkBottomPastNatRight F K).app Z = sinkBottomPast F (K.obj Z) := rfl

end SinkBottomPastRight

section AtomsSinks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X Y : B}

local notation "cc" u => constF X Y u

/-! ### Atoms and wrappers for the sink slides -/

/-- `(ρ_ (F Z)).symm` as a natural iso of the slot. -/
def runitInvSplitNat {a b : B} (F : (X ⟶ Y) ⥤ (a ⟶ b)) : F ≅ compPairF F (cc (𝟙 b)) :=
  NatIso.ofComponents (fun Z => (ρ_ (F.obj Z)).symm) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Iso.symm_hom, whiskerLeft_id,
      Category.comp_id, rightUnitor_inv_naturality])

/-- `varSrcLast η (θ Z)` (`Basic` (V3): reversing the last factor of the source along the unit `η : 𝟙 ≅ e ≫ e'`) on a
natural iso `θ`. -/
def varSrcLastNat {a b c : B} {e : b ⟶ c} {e' : c ⟶ b} (η : 𝟙 b ≅ e ≫ e') {F' : (X ⟶ Y) ⥤ (a ⟶ b)}
    {G : (X ⟶ Y) ⥤ (a ⟶ c)} (θ : compPairF F' (cc e) ≅ G) : F' ≅ compPairF G (cc e') :=
  runitInvSplitNat F' ≪≫ compPairNatIsoRight F' (constSplitNatIso η) ≪≫ (assocNatIso F' (cc e) (cc e')).symm ≪≫
    compPairNatIsoLeft θ (cc e')

example {a b c : B} {e : b ⟶ c} {e' : c ⟶ b} (η : 𝟙 b ≅ e ≫ e') {F' : (X ⟶ Y) ⥤ (a ⟶ b)}
    {G : (X ⟶ Y) ⥤ (a ⟶ c)} (θ : compPairF F' (cc e) ≅ G) (Z : X ⟶ Y) :
    (varSrcLastNat η θ).app Z = varSrcLast η (θ.app Z) := rfl

/-- The pseudonaturality cell of `a•` at `(K Z, 𝟙 z, 𝟙 T)`, natural in `Z`. -/
def assocInvNatFirstNat {a b : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) (z T : B) :
    compPairF (K ⋙ tensorRF (𝟙 z ⊗ₘ 𝟙 T) a b) (cc (assocInv b z T)) ≅
      compPairF (cc (assocInv a z T)) ((K ⋙ tensorRF (𝟙 z) a b) ⋙ tensorRF (𝟙 T) _ _) :=
  NatIso.ofComponents (fun Z => assocInvNat (K.obj Z) (𝟙 z) (𝟙 T)) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map,
      id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    have e := (assocEquiv B).inv.naturality_naturality (a := (a, z, T)) (b := (b, z, T))
      (f := K.obj Z ×ₘ (𝟙 z ×ₘ 𝟙 T)) (g := K.obj Z' ×ₘ (𝟙 z ×ₘ 𝟙 T)) (K.map π ×ₘ (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T)))
    have h : (assocTarget B (tensorFun B)).map₂ (a := (a, z, T)) (b := (b, z, T))
          (K.map π ×ₘ (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T))) = (tensorFun B).map₂ (K.map π ×ₘ 𝟙 (𝟙 z ⊗ₘ 𝟙 T)) := by
      show (tensorFun B).map₂ (a := (a, z ⊗ T)) (b := (b, z ⊗ T))
        (K.map π ×ₘ (tensorFun B).map₂ (a := (z, T)) (b := (z, T)) (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T))) = _
      rw [show (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T) : (𝟙 z, 𝟙 T) ⟶ (𝟙 z, 𝟙 T)) = 𝟙 (𝟙 z, 𝟙 T) from rfl,
        PrelaxFunctor.map₂_id]
      rfl
    rw [h] at e
    exact e)

/-- The pseudonaturality cell of `a` at `(𝟙 z, K Z, 𝟙 T)`, natural in `Z`. -/
def assocNatMidNatK (z : B) {a b : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) (T : B) :
    compPairF ((K ⋙ tensorLF (𝟙 z) a b) ⋙ tensorRF (𝟙 T) _ _) (cc (assoc z b T)) ≅
      compPairF (cc (assoc z a T)) ((K ⋙ tensorRF (𝟙 T) a b) ⋙ tensorLF (𝟙 z) _ _) :=
  NatIso.ofComponents (fun Z => assocNat (𝟙 z) (K.obj Z) (𝟙 T)) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map,
      id_whiskerRight, whiskerLeft_id, Category.id_comp,
      Category.comp_id]
    exact (assocEquiv B).hom.naturality_naturality (a := (z, a, T)) (b := (z, b, T))
      (f := 𝟙 z ×ₘ (K.obj Z ×ₘ 𝟙 T)) (g := 𝟙 z ×ₘ (K.obj Z' ×ₘ 𝟙 T)) (𝟙 (𝟙 z) ×ₘ (K.map π ×ₘ 𝟙 (𝟙 T))))

/-- `tlWhisk W (h Z)` on a natural iso (`𝟙 W ⊗ −` on the 2-cell; `tlWhiskNat` is the name of the box version in
`SlotGenericCellsGamma2`). -/
def tlWhiskNatK (W : B) {a b : B} {F G : (X ⟶ Y) ⥤ (a ⟶ b)} (h : F ≅ G) :
    F ⋙ tensorLF (𝟙 W) a b ≅ G ⋙ tensorLF (𝟙 W) a b :=
  Functor.isoWhiskerRight h (tensorLF (𝟙 W) a b)

example (W : B) {a b : B} {F G : (X ⟶ Y) ⥤ (a ⟶ b)} (h : F ≅ G) (Z : X ⟶ Y) :
    (tlWhiskNatK W h).app Z = tlWhisk W (h.app Z) := rfl

/-- `trComp₂₃ (h Z) W` on a natural iso of two factors to three, the slot in the first factor and in the second of the
result. -/
def trComp₂₃NatSC_CSC {a b c b' c' : B} {Fa : (X ⟶ Y) ⥤ (a ⟶ b)} {v : b ⟶ c} {u' : a ⟶ b'}
    {Fb' : (X ⟶ Y) ⥤ (b' ⟶ c')} {w' : c' ⟶ c} (h : compPairF Fa (cc v) ≅ compPairF (cc u') (compPairF Fb' (cc w')))
    (W : B) :
    compPairF (Fa ⋙ tensorRF (𝟙 W) a b) (cc (v ⊗ₘ 𝟙 W)) ≅
      compPairF (cc (u' ⊗ₘ 𝟙 W)) (compPairF (Fb' ⋙ tensorRF (𝟙 W) b' c') (cc (w' ⊗ₘ 𝟙 W))) :=
  tensorRightCompNatLeft Fa v W ≪≫ Functor.isoWhiskerRight h (tensorRF (𝟙 W) a c) ≪≫
    (tensorRightComp₃NatMid u' Fb' w' W).symm

example {a b c b' c' : B} {Fa : (X ⟶ Y) ⥤ (a ⟶ b)} {v : b ⟶ c} {u' : a ⟶ b'} {Fb' : (X ⟶ Y) ⥤ (b' ⟶ c')}
    {w' : c' ⟶ c} (h : compPairF Fa (cc v) ≅ compPairF (cc u') (compPairF Fb' (cc w'))) (W : B) (Z : X ⟶ Y) :
    (trComp₂₃NatSC_CSC h W).app Z = trComp₂₃ (h.app Z) W := rfl

end AtomsSinks

section SinkTopEmptyPastLeft

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X Y : B}
variable {y₁ y₂ R : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ unitObj B)) (E : R ⟶ unitObj B)

local notation "cc" u => constF X Y u
local notation "KR" => K ⋙ tensorRF (𝟙 R) (y₁ ⊗ y₂) (unitObj B)
local notation "KI" => K ⋙ tensorRF (𝟙 (unitObj B)) (y₁ ⊗ y₂) (unitObj B)
local notation "aI" => assocInv y₁ y₂ R
local notation "aII" => assocInv y₁ y₂ (unitObj B)
local notation "E'" => 𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)

/-! `sinkTopEmptyPast F E` (`NecklaceSinkMoves`: the sink `F` on the pair and the event `E` above it, read as the top pair
`(U_{y₂} ⊗ E) ⊙ R_{y₂}` under `y₁` then `F`, against the sink block then `E`), with the sink `F = K Z` a functor of the slot.
The brick is the `.symm` of a chain of eight stages, mirrored stage by stage. -/

abbrev stplW0 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) := compPairF (sinkBlockFK K R) (cc E)
abbrev stplW1 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc aI) (compPairF KR (compPairF (cc (lunit R)) (cc E)))
abbrev stplW1' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc aI) (compPairF KR (compPairF (cc (𝟙 (unitObj B) ⊗ₘ E)) (cc (lunit (unitObj B)))))
abbrev stplW2 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc aI) (compPairF (compPairF KR (cc (𝟙 (unitObj B) ⊗ₘ E))) (cc (lunit (unitObj B))))
abbrev stplW2' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc aI) (compPairF (compPairF (cc (𝟙 (y₁ ⊗ y₂) ⊗ₘ E)) KI) (cc (lunit (unitObj B))))
abbrev stplW3 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (compPairF (cc aI) (cc (𝟙 (y₁ ⊗ y₂) ⊗ₘ E))) (compPairF KI (cc (lunit (unitObj B))))
abbrev stplW3' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (compPairF (cc E') (cc aII)) (compPairF KI (cc (lunit (unitObj B))))
abbrev stplW4 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc E') (compPairF (cc aII) (compPairF KI (cc (lunit (unitObj B)))))
abbrev stplW4' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc E') (compPairF (cc aII) (compPairF KI (cc (runit (unitObj B)))))
abbrev stplW5' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc E') (compPairF (cc aII) (compPairF (cc (runit (y₁ ⊗ y₂))) K))
abbrev stplW6 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc E') (compPairF (compPairF (cc aII) (cc (runit (y₁ ⊗ y₂)))) K)
abbrev stplW6' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc E') (compPairF (cc (𝟙 y₁ ⊗ₘ runit y₂)) K)
abbrev stplW7 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (compPairF (cc E') (cc (𝟙 y₁ ⊗ₘ runit y₂))) K
/-- The source word of the brick, `(𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) ≫ F`. -/
abbrev stplW8 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂))) K

example (Z : X ⟶ Y) : (stplW8 K E).obj Z = (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) ≫ K.obj Z := rfl
example (Z : X ⟶ Y) : (stplW0 K E).obj Z = (assocInv y₁ y₂ R ≫ (K.obj Z ⊗ₘ 𝟙 R) ≫ lunit R) ≫ E := rfl

def stplP1 : stplW1 K E ≅ stplW1' K E :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (constPairNatIso (lunitNat E).symm))
def stplP2 : stplW2 K E ≅ stplW2' K E :=
  compPairNatIsoRight _ (compPairNatIsoLeft (blockInterchangeNatKLeft K E).symm _)
def stplP3 : stplW3 K E ≅ stplW3' K E :=
  compPairNatIsoLeft (constPairNatIso (whiskerLeftIso aI (tensorIdLeft y₁ y₂ E).symm ≪≫
    (assocInvNat (𝟙 y₁) (𝟙 y₂) E).symm)) _
def stplP4 : stplW4 K E ≅ stplW4' K E :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (compPairNatIsoRight _ (constNatIso lunitIsoRunitUnit)))
def stplP5 : stplW4' K E ≅ stplW5' K E :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (runitNatNatK K))
def stplP6 : stplW6 K E ≅ stplW6' K E :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constMergeNatIso (rightTwoUnitorAssocInv y₁ y₂)) K)
def stplP7 : stplW7 K E ≅ stplW8 K E :=
  compPairNatIsoLeft (constMergeNatIso (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (runit y₂))) K

/-- `sinkTopEmptyPast (K Z) E` as a natural iso of the slot functors, natural in the sink `K Z`. -/
def sinkTopEmptyPastNatLeft : stplW8 K E ≅ stplW0 K E :=
  (reflNat (stplW0 K E) ≪≫ glueNat _ _ (by slot_glue) ≪≫ stplP1 K E ≪≫ glueNat _ _ (by slot_glue) ≪≫ stplP2 K E ≪≫
    glueNat _ _ (by slot_glue) ≪≫ stplP3 K E ≪≫ glueNat _ _ (by slot_glue) ≪≫ stplP4 K E ≪≫
    glueNat _ _ (by slot_glue) ≪≫ stplP5 K E ≪≫ glueNat _ _ (by slot_glue) ≪≫ stplP6 K E ≪≫
    glueNat _ _ (by slot_glue) ≪≫ stplP7 K E ≪≫ glueNat _ _ (by slot_glue) ≪≫ reflNat (stplW8 K E)).symm

/-- The component at `Z` is the brick. -/
theorem sinkTopEmptyPastNatLeft_app (Z : X ⟶ Y) :
    (sinkTopEmptyPastNatLeft K E).app Z = sinkTopEmptyPast (K.obj Z) E := rfl

end SinkTopEmptyPastLeft

section SinkTopEmptyPastRight

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X Y : B}
variable {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (K : (X ⟶ Y) ⥤ (R ⟶ unitObj B))

local notation "cc" u => constF X Y u
local notation "KI" => K ⋙ tensorLF (𝟙 (unitObj B)) R (unitObj B)
local notation "KY" => K ⋙ tensorLF (𝟙 (y₁ ⊗ y₂)) R (unitObj B)
local notation "KE'" => (K ⋙ tensorLF (𝟙 y₂) R (unitObj B)) ⋙ tensorLF (𝟙 y₁) (y₂ ⊗ R) (y₂ ⊗ unitObj B)
local notation "aI" => assocInv y₁ y₂ R
local notation "aII" => assocInv y₁ y₂ (unitObj B)

/-! `sinkTopEmptyPast F E` with the passed event `E = K Z` a functor of the slot (the sink `F` constant). -/

/-- The target word of the brick, `sink block F R ≫ E`, the sink block a constant. -/
abbrev stprW0 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R)) K
abbrev stprW1 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc aI) (compPairF (cc (F ⊗ₘ 𝟙 R)) (compPairF (cc (lunit R)) K))
abbrev stprW1' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc aI) (compPairF (cc (F ⊗ₘ 𝟙 R)) (compPairF KI (cc (lunit (unitObj B)))))
abbrev stprW2 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc aI) (compPairF (compPairF (cc (F ⊗ₘ 𝟙 R)) KI) (cc (lunit (unitObj B))))
abbrev stprW2' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (cc aI) (compPairF (compPairF KY (cc (F ⊗ₘ 𝟙 (unitObj B)))) (cc (lunit (unitObj B))))
abbrev stprW3 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (compPairF (cc aI) KY) (compPairF (cc (F ⊗ₘ 𝟙 (unitObj B))) (cc (lunit (unitObj B))))
abbrev stprW3' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (compPairF KE' (cc aII)) (compPairF (cc (F ⊗ₘ 𝟙 (unitObj B))) (cc (lunit (unitObj B))))
abbrev stprW4 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF KE' (compPairF (cc aII) (compPairF (cc (F ⊗ₘ 𝟙 (unitObj B))) (cc (lunit (unitObj B)))))
abbrev stprW4' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF KE' (compPairF (cc aII) (compPairF (cc (F ⊗ₘ 𝟙 (unitObj B))) (cc (runit (unitObj B)))))
abbrev stprW5' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF KE' (compPairF (cc aII) (compPairF (cc (runit (y₁ ⊗ y₂))) (cc F)))
abbrev stprW6 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF KE' (compPairF (compPairF (cc aII) (cc (runit (y₁ ⊗ y₂)))) (cc F))
abbrev stprW6' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF KE' (compPairF (cc (𝟙 y₁ ⊗ₘ runit y₂)) (cc F))
abbrev stprW7 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (compPairF KE' (cc (𝟙 y₁ ⊗ₘ runit y₂))) (cc F)
/-- The source word of the brick, `(𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ runit y₂)) ≫ F`, the slot inside the whiskered pair. -/
abbrev stprW8 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ unitObj B) :=
  compPairF (compPairF (K ⋙ tensorLF (𝟙 y₂) R (unitObj B)) (cc (runit y₂)) ⋙ tensorLF (𝟙 y₁) (y₂ ⊗ R) y₂) (cc F)

example (Z : X ⟶ Y) : (stprW8 F K).obj Z = (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ K.obj Z) ≫ runit y₂)) ≫ F := rfl
example (Z : X ⟶ Y) : (stprW0 F K).obj Z = (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ K.obj Z := rfl

def stprP1 : stprW1 F K ≅ stprW1' F K :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (lunitNatNatK K).symm)
def stprP2 : stprW2 F K ≅ stprW2' F K :=
  compPairNatIsoRight _ (compPairNatIsoLeft (blockInterchangeNatKRight F K).symm _)
def stprP3 : stprW3 F K ≅ stprW3' F K :=
  compPairNatIsoLeft (compPairNatIsoRight (cc aI) (tensorIdLeftNat y₁ y₂ K).symm ≪≫
    (assocInvNatThirdNat y₁ y₂ K).symm) _
def stprP4 : stprW4 F K ≅ stprW4' F K :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (compPairNatIsoRight _ (constNatIso lunitIsoRunitUnit)))
def stprP5 : stprW4' F K ≅ stprW5' F K :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (constPairNatIso (runitNat F)))
def stprP6 : stprW6 F K ≅ stprW6' F K :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constMergeNatIso (rightTwoUnitorAssocInv y₁ y₂)) _)
def stprP7 : stprW7 F K ≅ stprW8 F K :=
  compPairNatIsoLeft (tensorLeftCompNatLeft y₁ (K ⋙ tensorLF (𝟙 y₂) R (unitObj B)) (runit y₂)) _

/-- `sinkTopEmptyPast F (K Z)` as a natural iso of the slot functors, natural in the passed event `K Z`. -/
def sinkTopEmptyPastNatRight : stprW8 F K ≅ stprW0 F K :=
  (reflNat (stprW0 F K) ≪≫ glueNat _ _ (by slot_glue) ≪≫ stprP1 F K ≪≫ glueNat _ _ (by slot_glue) ≪≫ stprP2 F K ≪≫
    glueNat _ _ (by slot_glue) ≪≫ stprP3 F K ≪≫ glueNat _ _ (by slot_glue) ≪≫ stprP4 F K ≪≫
    glueNat _ _ (by slot_glue) ≪≫ stprP5 F K ≪≫ glueNat _ _ (by slot_glue) ≪≫ stprP6 F K ≪≫
    glueNat _ _ (by slot_glue) ≪≫ stprP7 F K ≪≫ glueNat _ _ (by slot_glue) ≪≫ reflNat (stprW8 F K)).symm

/-- The component at `Z` is the brick. -/
theorem sinkTopEmptyPastNatRight_app (Z : X ⟶ Y) :
    (sinkTopEmptyPastNatRight F K).app Z = sinkTopEmptyPast F (K.obj Z) := rfl

end SinkTopEmptyPastRight

section EnclosedBlock

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X Y : B}
variable {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (K : (X ⟶ Y) ⥤ (x ⊗ w ⟶ unitObj B)) (U : B)

local notation "cc" u => constF X Y u
local notation "sb" => assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w
local notation "sbU" => assocInv y₁ y₂ (w ⊗ U) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ U)) ≫ lunit (w ⊗ U)
local notation "AU" => 𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)
local notation "aIx" => assocInv x (y₁ ⊗ (y₂ ⊗ w)) U

/-! `enclosedBlock F₁ F₂ U` (`NecklaceSinkMoves`: the sink `F₁` on `(y₁, y₂)` enclosed by the sink `F₂` on `(x, w)`, both
fused into one sink on the block `x ⊗ (y₁ ⊗ (y₂ ⊗ w))`), with the second sink `F₂ = K Z` a functor of the slot. -/

/-- The content of the fused sink `(U_x ⊗ sink F₁ w) ⊙ F₂`, as a functor of the slot. -/
abbrev enclosedK : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ w)) ⟶ unitObj B) := compPairF (cc (𝟙 x ⊗ₘ sb)) K

abbrev enbW0 : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ⟶ U) := compPairF (cc (𝟙 x ⊗ₘ sbU)) (sinkBlockFK K U)
abbrev enbW1 : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ⟶ U) :=
  compPairF (compPairF (cc AU) (cc (𝟙 x ⊗ₘ (sb ⊗ₘ 𝟙 U)))) (sinkBlockFK K U)
abbrev enbW1' : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ⟶ U) :=
  compPairF (cc AU) (compPairF (compPairF (cc (𝟙 x ⊗ₘ (sb ⊗ₘ 𝟙 U))) (cc (assocInv x w U)))
    (compPairF (K ⋙ tensorRF (𝟙 U) _ _) (cc (lunit U))))
abbrev enbW2 : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ⟶ U) :=
  compPairF (cc AU) (compPairF (compPairF (cc aIx) (cc ((𝟙 x ⊗ₘ sb) ⊗ₘ 𝟙 U)))
    (compPairF (K ⋙ tensorRF (𝟙 U) _ _) (cc (lunit U))))
abbrev enbW2' : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ⟶ U) :=
  compPairF (cc AU) (compPairF (cc aIx)
    (compPairF (compPairF (cc ((𝟙 x ⊗ₘ sb) ⊗ₘ 𝟙 U)) (K ⋙ tensorRF (𝟙 U) _ _)) (cc (lunit U))))
abbrev enbW3 : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ⟶ U) :=
  compPairF (cc AU) (compPairF (cc aIx) (compPairF (enclosedK F₁ K ⋙ tensorRF (𝟙 U) _ _) (cc (lunit U))))
/-- The target word of the brick: the regrouping, then the fused sink on the block whiskered by `U_U`, then `L_U`. -/
abbrev enbW4 : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ U))) ⟶ U) :=
  compPairF (cc (AU ≫ aIx)) (compPairF (enclosedK F₁ K ⋙ tensorRF (𝟙 U) _ _) (cc (lunit U)))

example (Z : X ⟶ Y) : (enbW0 F₁ K U).obj Z =
    (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ U) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ U)) ≫ lunit (w ⊗ U))) ≫
      (assocInv x w U ≫ (K.obj Z ⊗ₘ 𝟙 U) ≫ lunit U) := rfl
example (Z : X ⟶ Y) : (enbW4 F₁ K U).obj Z =
    ((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U) ≫
      ((((𝟙 x ⊗ₘ (assocInv y₁ y₂ w ≫ (F₁ ⊗ₘ 𝟙 w) ≫ lunit w)) ≫ K.obj Z) ⊗ₘ 𝟙 U) ≫ lunit U) := rfl

def enbP1 : enbW0 F₁ K U ≅ enbW1 F₁ K U :=
  compPairNatIsoLeft (constSplitNatIso (tlWhisk x (sinkRegroup F₁ w U) ≪≫ (tensorLeftComp x _ _).symm)) _
def enbP2 : enbW1' F₁ K U ≅ enbW2 F₁ K U :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constPairNatIso (assocInvNat (𝟙 x) sb (𝟙 U))) _)
def enbP3 : enbW2' F₁ K U ≅ enbW3 F₁ K U :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (compPairNatIsoLeft (tensorRightCompNatRight (𝟙 x ⊗ₘ sb) K U) _))

/-- `enclosedBlock F₁ (K Z) U` as a natural iso of the slot functors, natural in the second sink `K Z`. -/
def enclosedBlockNatK : enbW0 F₁ K U ≅ enbW4 F₁ K U :=
  enbP1 F₁ K U ≪≫ glueNat _ _ (by slot_glue) ≪≫ enbP2 F₁ K U ≪≫ glueNat _ _ (by slot_glue) ≪≫ enbP3 F₁ K U ≪≫
    glueNat _ _ (by slot_glue) ≪≫ reflNat _

/-- The component at `Z` is the brick. -/
theorem enclosedBlockNatK_app (Z : X ⟶ Y) :
    (enclosedBlockNatK F₁ K U).app Z = enclosedBlock F₁ (K.obj Z) U := rfl

end EnclosedBlock


end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open Cattrace.MonoidalBicategory Cattrace.SyllepticMonoidalBicategory

section SlotConj

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {X Y : B}
variable (y₁ y₂ : B) (K : (X ⟶ Y) ⥤ (y₂ ⊗ y₁ ⟶ y₂ ⊗ y₁)) (T : B)

local notation "cc" u => constF X Y u
local notation "aI₁₂" => assocInv y₁ y₂ T
local notation "a₁₂" => assoc y₁ y₂ T
local notation "aI₂₁" => assocInv y₂ y₁ T
local notation "a₂₁" => assoc y₂ y₁ T
local notation "b₁₂" => braid y₁ y₂
local notation "b₂₁" => braid y₂ y₁

/-- The conjugated content `Z ↦ b_{y₁,y₂} ≫ K Z ≫ b_{y₂,y₁}` (right-nested, the tree of the word). -/
abbrev conjK : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) := compPairF (cc b₁₂) (compPairF K (cc b₂₁))

/-! `slotConj Z T`: the crossing, the slot `Z` on `(y₂, y₁)` and the crossing back are the slot `b ⊙ Z ⊙ b'` on `(y₁, y₂)`. -/

abbrev scjW0 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₁ ⊗ (y₂ ⊗ T)) :=
  compPairF (cc ((aI₁₂ ≫ (b₁₂ ⊗ₘ 𝟙 T)) ≫ a₂₁))
    (compPairF (slotBlockFK K T) (cc ((aI₂₁ ≫ (b₂₁ ⊗ₘ 𝟙 T)) ≫ a₁₂)))
abbrev scjREST : (X ⟶ Y) ⥤ ((y₂ ⊗ y₁) ⊗ T ⟶ y₁ ⊗ (y₂ ⊗ T)) :=
  compPairF (K ⋙ tensorRF (𝟙 T) _ _) (compPairF (cc (a₂₁ ≫ aI₂₁)) (compPairF (cc (b₂₁ ⊗ₘ 𝟙 T)) (cc a₁₂)))
abbrev scjW1 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₁ ⊗ (y₂ ⊗ T)) :=
  compPairF (cc (aI₁₂ ≫ (b₁₂ ⊗ₘ 𝟙 T))) (compPairF (cc (a₂₁ ≫ aI₂₁)) (scjREST y₁ y₂ K T))
abbrev scjW1' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₁ ⊗ (y₂ ⊗ T)) :=
  compPairF (cc (aI₁₂ ≫ (b₁₂ ⊗ₘ 𝟙 T))) (compPairF (cc (𝟙 ((y₂ ⊗ y₁) ⊗ T))) (scjREST y₁ y₂ K T))
abbrev scjW2 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₁ ⊗ (y₂ ⊗ T)) :=
  compPairF (compPairF (cc aI₁₂) (compPairF (cc (b₁₂ ⊗ₘ 𝟙 T)) (K ⋙ tensorRF (𝟙 T) _ _)))
    (compPairF (cc (a₂₁ ≫ aI₂₁)) (compPairF (cc (b₂₁ ⊗ₘ 𝟙 T)) (cc a₁₂)))
abbrev scjW2' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₁ ⊗ (y₂ ⊗ T)) :=
  compPairF (compPairF (cc aI₁₂) (compPairF (cc (b₁₂ ⊗ₘ 𝟙 T)) (K ⋙ tensorRF (𝟙 T) _ _)))
    (compPairF (cc (𝟙 ((y₂ ⊗ y₁) ⊗ T))) (compPairF (cc (b₂₁ ⊗ₘ 𝟙 T)) (cc a₁₂)))
abbrev scjW3 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₁ ⊗ (y₂ ⊗ T)) :=
  compPairF (cc aI₁₂)
    (compPairF (compPairF (cc (b₁₂ ⊗ₘ 𝟙 T)) (compPairF (K ⋙ tensorRF (𝟙 T) _ _) (cc (b₂₁ ⊗ₘ 𝟙 T)))) (cc a₁₂))
abbrev scjW4 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₁ ⊗ (y₂ ⊗ T)) := slotBlockFK (conjK y₁ y₂ K) T

example (Z : X ⟶ Y) : (scjW4 y₁ y₂ K T).obj Z =
    (assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ≫ K.obj Z ≫ braid y₂ y₁) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) := rfl

def scjP1 : scjW1 y₁ y₂ K T ≅ scjW1' y₁ y₂ K T :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constNatIso (assocUnit y₂ y₁ T).symm) _)
def scjP2 : scjW2 y₁ y₂ K T ≅ scjW2' y₁ y₂ K T :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constNatIso (assocUnit y₂ y₁ T).symm) _)
def scjP3 : scjW3 y₁ y₂ K T ≅ scjW4 y₁ y₂ K T :=
  compPairNatIsoRight _ (compPairNatIsoLeft (tensorRightComp₃NatMid b₁₂ K b₂₁ T) _)

/-- `slotConj (K Z) T` as a natural iso of the slot functors. -/
noncomputable def slotConjNatK : scjW0 y₁ y₂ K T ≅ scjW4 y₁ y₂ K T :=
  reflNat _ ≪≫ glueNat _ _ (by slot_glue) ≪≫ scjP1 y₁ y₂ K T ≪≫ glueNat _ _ (by slot_glue) ≪≫
    scjP2 y₁ y₂ K T ≪≫ glueNat _ _ (by slot_glue) ≪≫ scjP3 y₁ y₂ K T ≪≫ glueNat _ _ (by slot_glue) ≪≫
    reflNat _

theorem slotConjNatK_app (Z : X ⟶ Y) : (slotConjNatK y₁ y₂ K T).app Z = slotConj (K.obj Z) T := rfl

/-! `slotConjCancel Z T`: the conjugated slot `b ⊙ Z ⊙ b'` on `(y₁, y₂)` followed by the crossing is the crossing followed
by the slot `Z` on `(y₂, y₁)` (the syllepsis `ν_{y₂,y₁}`). -/

abbrev sccW0 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₂ ⊗ (y₁ ⊗ T)) :=
  compPairF (slotBlockFK (conjK y₁ y₂ K) T) (cc ((aI₁₂ ≫ (b₁₂ ⊗ₘ 𝟙 T)) ≫ a₂₁))
abbrev sccW1 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₂ ⊗ (y₁ ⊗ T)) :=
  compPairF (compPairF (cc aI₁₂) (conjK y₁ y₂ K ⋙ tensorRF (𝟙 T) _ _))
    (compPairF (cc (a₁₂ ≫ aI₁₂)) (compPairF (cc (b₁₂ ⊗ₘ 𝟙 T)) (cc a₂₁)))
abbrev sccW1' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₂ ⊗ (y₁ ⊗ T)) :=
  compPairF (compPairF (cc aI₁₂) (conjK y₁ y₂ K ⋙ tensorRF (𝟙 T) _ _))
    (compPairF (cc (𝟙 ((y₁ ⊗ y₂) ⊗ T))) (compPairF (cc (b₁₂ ⊗ₘ 𝟙 T)) (cc a₂₁)))
abbrev sccW2 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₂ ⊗ (y₁ ⊗ T)) :=
  compPairF (cc aI₁₂)
    (compPairF (compPairF (conjK y₁ y₂ K ⋙ tensorRF (𝟙 T) _ _) (cc (b₁₂ ⊗ₘ 𝟙 T))) (cc a₂₁))
abbrev sccW2' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₂ ⊗ (y₁ ⊗ T)) :=
  compPairF (cc aI₁₂)
    (compPairF (compPairF (cc (b₁₂ ⊗ₘ 𝟙 T)) (K ⋙ tensorRF (𝟙 T) _ _)) (cc a₂₁))
abbrev sccW3 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₂ ⊗ (y₁ ⊗ T)) :=
  compPairF (cc (aI₁₂ ≫ (b₁₂ ⊗ₘ 𝟙 T)))
    (compPairF (cc (𝟙 ((y₂ ⊗ y₁) ⊗ T))) (compPairF (K ⋙ tensorRF (𝟙 T) _ _) (cc a₂₁)))
abbrev sccW3' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₂ ⊗ (y₁ ⊗ T)) :=
  compPairF (cc (aI₁₂ ≫ (b₁₂ ⊗ₘ 𝟙 T)))
    (compPairF (cc (a₂₁ ≫ aI₂₁)) (compPairF (K ⋙ tensorRF (𝟙 T) _ _) (cc a₂₁)))
abbrev sccW4 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ y₂ ⊗ (y₁ ⊗ T)) :=
  compPairF (cc ((aI₁₂ ≫ (b₁₂ ⊗ₘ 𝟙 T)) ≫ a₂₁)) (slotBlockFK K T)

/-- The inner cell `(b ⊙ Z ⊙ b') ⊙ b ≅ b ⊙ Z` (the syllepsis), natural in `Z`. -/
noncomputable def sccInnerNat : compPairF (conjK y₁ y₂ K) (cc b₁₂) ≅ compPairF (cc b₁₂) K :=
  reflNat _ ≪≫ glueNat _ (compPairF (compPairF (cc b₁₂) K) (compPairF (cc b₂₁) (cc b₁₂))) (by slot_glue) ≪≫
    compPairNatIsoRight _ (constMergeNatIso (syllepsis y₂ y₁)) ≪≫ glueNat _ _ (by slot_glue) ≪≫ reflNat _

example (Z : X ⟶ Y) : (sccInnerNat y₁ y₂ K).app Z =
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid y₁ y₂ ≫ K.obj Z) (syllepsis y₂ y₁) ≪⊗≫ Iso.refl _ :
      (braid y₁ y₂ ≫ K.obj Z ≫ braid y₂ y₁) ≫ braid y₁ y₂ ≅ braid y₁ y₂ ≫ K.obj Z) := rfl

def sccP1 : sccW1 y₁ y₂ K T ≅ sccW1' y₁ y₂ K T :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constNatIso (assocUnit y₁ y₂ T).symm) _)
noncomputable def sccP2 : sccW2 y₁ y₂ K T ≅ sccW2' y₁ y₂ K T :=
  compPairNatIsoRight _ (compPairNatIsoLeft
    (tensorRightCompNatLeft (conjK y₁ y₂ K) b₁₂ T ≪≫ tensorRightIso₁₁Nat (sccInnerNat y₁ y₂ K) T ≪≫
      (tensorRightCompNatRight b₁₂ K T).symm) _)
def sccP3 : sccW3 y₁ y₂ K T ≅ sccW3' y₁ y₂ K T :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constNatIso (assocUnit y₂ y₁ T)) _)

/-- `slotConjCancel (K Z) T` as a natural iso of the slot functors. -/
noncomputable def slotConjCancelNatK : sccW0 y₁ y₂ K T ≅ sccW4 y₁ y₂ K T :=
  reflNat _ ≪≫ glueNat _ _ (by slot_glue) ≪≫ sccP1 y₁ y₂ K T ≪≫ glueNat _ _ (by slot_glue) ≪≫
    sccP2 y₁ y₂ K T ≪≫ glueNat _ _ (by slot_glue) ≪≫ sccP3 y₁ y₂ K T ≪≫ glueNat _ _ (by slot_glue) ≪≫
    reflNat _

example (Z : X ⟶ Y) : (sccP1 y₁ y₂ K T).app Z =
    whiskerLeftIso (assocInv y₁ y₂ T ≫ ((braid y₁ y₂ ≫ K.obj Z ≫ braid y₂ y₁) ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit y₁ y₂ T).symm ((braid y₁ y₂ ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T)) := rfl
example (Z : X ⟶ Y) : (sccP2 y₁ y₂ K T).app Z =
    whiskerLeftIso (assocInv y₁ y₂ T)
      (whiskerRightIso (tensorRightComp (braid y₁ y₂ ≫ K.obj Z ≫ braid y₂ y₁) (braid y₁ y₂) T ≪≫
          tensorRightIso₁₁ (Iso.refl _ ≪⊗≫ whiskerLeftIso (braid y₁ y₂ ≫ K.obj Z) (syllepsis y₂ y₁) ≪⊗≫ Iso.refl _ :
            (braid y₁ y₂ ≫ K.obj Z ≫ braid y₂ y₁) ≫ braid y₁ y₂ ≅ braid y₁ y₂ ≫ K.obj Z) T ≪≫
          (tensorRightComp (braid y₁ y₂) (K.obj Z) T).symm)
        (assoc y₂ y₁ T)) := rfl
example (Z : X ⟶ Y) : (sccP3 y₁ y₂ K T).app Z =
    whiskerLeftIso (assocInv y₁ y₂ T ≫ (braid y₁ y₂ ⊗ₘ 𝟙 T))
      (whiskerRightIso (assocUnit y₂ y₁ T) ((K.obj Z ⊗ₘ 𝟙 T) ≫ assoc y₂ y₁ T)) := rfl

theorem slotConjCancelNatK_app (Z : X ⟶ Y) :
    (slotConjCancelNatK y₁ y₂ K T).app Z = slotConjCancel (K.obj Z) T := rfl

end SlotConj

section SlotBoxSinkFuse

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {X Y : B}
variable {y₁ y₂ : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)) (P : y₁ ⟶ y₁) (F : y₁ ⊗ y₂ ⟶ unitObj B) (T : B)

local notation "cc" u => constF X Y u
local notation "aI" => assocInv y₁ y₂ T
local notation "aa" => assoc y₁ y₂ T

/-- The fused sink content `Z ↦ K Z ≫ ((P ⊗ 𝟙 y₂) ≫ F)` (the tree of the word). -/
abbrev fuseK : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ unitObj B) := compPairF K (cc ((P ⊗ₘ 𝟙 y₂) ≫ F))

abbrev sbfW0 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ T) :=
  compPairF (slotBlockFK K T)
    (compPairF (cc (P ⊗ₘ 𝟙 (y₂ ⊗ T))) (cc (aI ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))
abbrev sbfW1 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ T) :=
  compPairF (compPairF (cc aI) (K ⋙ tensorRF (𝟙 T) _ _))
    (compPairF (cc aa) (compPairF (cc (P ⊗ₘ 𝟙 (y₂ ⊗ T))) (cc (aI ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))))
abbrev sbfW1' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ T) :=
  compPairF (compPairF (cc aI) (K ⋙ tensorRF (𝟙 T) _ _))
    (compPairF (cc aa) (compPairF (cc (P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T))) (cc (aI ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T))))
abbrev sbfW2 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ T) :=
  compPairF (compPairF (cc aI) (K ⋙ tensorRF (𝟙 T) _ _))
    (compPairF (compPairF (cc aa) (cc (P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T)))) (cc (aI ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))
abbrev sbfW2' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ T) :=
  compPairF (compPairF (cc aI) (K ⋙ tensorRF (𝟙 T) _ _))
    (compPairF (compPairF (cc ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T)) (cc aa)) (cc (aI ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)))
abbrev sbfW3 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ T) :=
  compPairF (compPairF (cc aI) (compPairF (K ⋙ tensorRF (𝟙 T) _ _) (cc ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T))))
    (compPairF (cc (aa ≫ aI)) (compPairF (cc (F ⊗ₘ 𝟙 T)) (cc (lunit T))))
abbrev sbfW3' : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ T) :=
  compPairF (compPairF (cc aI) (compPairF (K ⋙ tensorRF (𝟙 T) _ _) (cc ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T))))
    (compPairF (cc (𝟙 ((y₁ ⊗ y₂) ⊗ T))) (compPairF (cc (F ⊗ₘ 𝟙 T)) (cc (lunit T))))
abbrev sbfW4 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ T) :=
  compPairF (cc aI)
    (compPairF (compPairF (K ⋙ tensorRF (𝟙 T) _ _) (compPairF (cc ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T)) (cc (F ⊗ₘ 𝟙 T))))
      (cc (lunit T)))
abbrev sbfW5 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ T) ⟶ T) := sinkBlockFK (fuseK K P F) T

def sbfP1 : sbfW1 K P F T ≅ sbfW1' K P F T :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (compPairNatIsoLeft (constNatIso (tensorIdRight P y₂ T).symm) _))
def sbfP2 : sbfW2 K P F T ≅ sbfW2' K P F T :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constPairNatIso (assocNat P (𝟙 y₂) (𝟙 T)).symm) _)
def sbfP3 : sbfW3 K P F T ≅ sbfW3' K P F T :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constNatIso (assocUnit y₁ y₂ T).symm) _)
def sbfP4 : sbfW4 K P F T ≅ sbfW5 K P F T :=
  compPairNatIsoRight _ (compPairNatIsoLeft (tensorRightComp₃NatFirst K (P ⊗ₘ 𝟙 y₂) F T) _)

/-- `slotBoxSinkFuse (K Z) P F T` as a natural iso of the slot functors. -/
noncomputable def slotBoxSinkFuseNatK : sbfW0 K P F T ≅ sbfW5 K P F T :=
  reflNat _ ≪≫ glueNat _ _ (by slot_glue) ≪≫ sbfP1 K P F T ≪≫ glueNat _ _ (by slot_glue) ≪≫
    sbfP2 K P F T ≪≫ glueNat _ _ (by slot_glue) ≪≫ sbfP3 K P F T ≪≫ glueNat _ _ (by slot_glue) ≪≫
    sbfP4 K P F T ≪≫ glueNat _ _ (by slot_glue) ≪≫ reflNat _

theorem slotBoxSinkFuseNatK_app (Z : X ⟶ Y) :
    (slotBoxSinkFuseNatK K P F T).app Z = slotBoxSinkFuse (K.obj Z) P F T := rfl

end SlotBoxSinkFuse

section SinkSlides

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {X Y : B}

local notation "cc" u => constF X Y u

/-! ### The sink slides with the sink a functor of the slot: `sinkSlideUp`, `sinkSlideUpBlockT`, `sinkSlideUpT`,
`slideOverT`, `enclosedSlideOverT` -/

/-- The pseudonaturality cell of `b` at `(K Z, 𝟙 z)`, natural in `Z`. -/
def braidNatRightNatK {a b : B} (K : (X ⟶ Y) ⥤ (a ⟶ b)) (z : B) :
    compPairF (K ⋙ tensorRF (𝟙 z) a b) (cc (braid b z)) ≅ compPairF (cc (braid a z)) (K ⋙ tensorLF (𝟙 z) a b) :=
  NatIso.ofComponents (fun Z => braidNat (K.obj Z) (𝟙 z)) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, Functor.comp_obj, Functor.comp_map,
      id_whiskerRight, whiskerLeft_id, Category.id_comp,
      Category.comp_id]
    exact braidNat_natural (K.map π) (𝟙 (𝟙 z)))

section Block

variable {Y₀ : B} (K : (X ⟶ Y) ⥤ (Y₀ ⟶ unitObj B)) (z T : B)

local notation "Kz" => K ⋙ tensorRF (𝟙 z) Y₀ (unitObj B)
local notation "KT" => K ⋙ tensorRF (𝟙 T) Y₀ (unitObj B)
local notation "KzT" => (K ⋙ tensorRF (𝟙 z) Y₀ (unitObj B)) ⋙ tensorRF (𝟙 T) (Y₀ ⊗ z) (unitObj B ⊗ z)
local notation "KzL" => (K ⋙ tensorLF (𝟙 z) Y₀ (unitObj B)) ⋙ tensorRF (𝟙 T) (z ⊗ Y₀) (z ⊗ unitObj B)
local notation "KTz" => (K ⋙ tensorRF (𝟙 T) Y₀ (unitObj B)) ⋙ tensorLF (𝟙 z) (Y₀ ⊗ T) (unitObj B ⊗ T)
local notation "SS" => compPairF (K ⋙ tensorRF (𝟙 T) Y₀ (unitObj B)) (cc (lunit T))
local notation "aIY" => assocInv Y₀ z T
local notation "brT" => braid Y₀ z ⊗ₘ 𝟙 T
local notation "aZ" => assoc z Y₀ T

/-- `sinkSlideUp F z` (`NecklaceMoves`: `(F ⊗ U_z) ⊙ L_z ≅ b ⊙ (U_z ⊗ F) ⊙ R_z`) with the sink `F = K Z`. -/
abbrev ssuW0 : (X ⟶ Y) ⥤ (Y₀ ⊗ z ⟶ z) := compPairF Kz (cc (lunit z))
abbrev ssuW1 : (X ⟶ Y) ⥤ (Y₀ ⊗ z ⟶ z) :=
  compPairF Kz (compPairF (cc (braid (unitObj B) z)) (cc (runit z)))
abbrev ssuW1' : (X ⟶ Y) ⥤ (Y₀ ⊗ z ⟶ z) :=
  compPairF (compPairF Kz (cc (braid (unitObj B) z))) (cc (runit z))
abbrev ssuW2 : (X ⟶ Y) ⥤ (Y₀ ⊗ z ⟶ z) :=
  compPairF (compPairF (cc (braid Y₀ z)) (K ⋙ tensorLF (𝟙 z) Y₀ (unitObj B))) (cc (runit z))
abbrev ssuW3 : (X ⟶ Y) ⥤ (Y₀ ⊗ z ⟶ z) :=
  compPairF (cc (braid Y₀ z)) (compPairF (K ⋙ tensorLF (𝟙 z) Y₀ (unitObj B)) (cc (runit z)))

/-- `sinkSlideUp (K Z) z` as a natural iso of the slot functors. -/
def sinkSlideUpNatK : ssuW0 K z ≅ ssuW3 K z :=
  compPairNatIsoRight Kz (constSplitNatIso (braidUnitUIso z).symm) ≪≫ glueNat (ssuW1 K z) (ssuW1' K z) (by slot_glue) ≪≫
    compPairNatIsoLeft (braidNatRightNatK K z) (cc (runit z)) ≪≫ glueNat (ssuW2 K z) (ssuW3 K z) (by slot_glue) ≪≫
    reflNat (ssuW3 K z)

theorem sinkSlideUpNatK_app (Z : X ⟶ Y) : (sinkSlideUpNatK K z).app Z = sinkSlideUp (K.obj Z) z := rfl

/-! `sinkSlideUpBlockT F z T` (`NecklaceSinkMoves`: a sink `F` on the block `Y₀` slides over the bundle `z`, rest `T`), with
the sink `F = K Z`: six stages. -/

abbrev ssbW0 : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (K ⋙ tensorRF (𝟙 (z ⊗ T)) Y₀ (unitObj B)) (cc (lunit (z ⊗ T)))
abbrev ssbW1 : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (compPairF (compPairF (cc aIY) KzT) (cc (assoc (unitObj B) z T))) (cc (lunit (z ⊗ T)))
abbrev ssbW1' : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (cc aIY) (compPairF KzT (compPairF (cc (assoc (unitObj B) z T)) (cc (lunit (z ⊗ T)))))
abbrev ssbW2 : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (cc aIY) (compPairF KzT (cc (lunit z ⊗ₘ 𝟙 T)))
abbrev ssbW3 : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (cc aIY) (compPairF (cc brT) (compPairF KzL (cc (runit z ⊗ₘ 𝟙 T))))
abbrev ssbW4 : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (cc aIY) (compPairF (cc brT)
    (compPairF KzL (compPairF (cc (assoc z (unitObj B) T)) (cc (𝟙 z ⊗ₘ lunit T)))))
abbrev ssbW4' : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (cc aIY) (compPairF (cc brT)
    (compPairF (compPairF KzL (cc (assoc z (unitObj B) T))) (cc (𝟙 z ⊗ₘ lunit T))))
abbrev ssbW5 : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (cc aIY) (compPairF (cc brT) (compPairF (compPairF (cc aZ) KTz) (cc (𝟙 z ⊗ₘ lunit T))))
abbrev ssbW5' : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (cc aIY) (compPairF (cc brT) (compPairF (cc aZ) (compPairF KTz (cc (𝟙 z ⊗ₘ lunit T)))))
abbrev ssbW6 : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (cc aIY) (compPairF (cc brT) (compPairF (cc aZ) (SS ⋙ tensorLF (𝟙 z) (Y₀ ⊗ T) T)))
/-- The target word: the block crossing `a• ⊙ (b ⊗ U_T) ⊙ a` (one constant), then the sink under `U_z`. -/
abbrev ssbW7 : (X ⟶ Y) ⥤ (Y₀ ⊗ (z ⊗ T) ⟶ z ⊗ T) :=
  compPairF (cc (aIY ≫ brT ≫ aZ)) (SS ⋙ tensorLF (𝟙 z) (Y₀ ⊗ T) T)

def ssbP1 : ssbW0 K z T ≅ ssbW1 K z T :=
  compPairNatIsoLeft ((Functor.isoWhiskerLeft K (tensorIdRightNat Y₀ (unitObj B) z T)).symm ≪≫
    varSrcLastNat (assocCounit (unitObj B) z T).symm (assocInvNatFirstNat K z T)) _
def ssbP2 : ssbW1' K z T ≅ ssbW2 K z T :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (constMergeNatIso (leftTwoUnitor z T).symm))
def ssbP3 : ssbW2 K z T ≅ ssbW3 K z T :=
  compPairNatIsoRight _ (trComp₂₃NatSC_CSC (sinkSlideUpNatK K z) T)
def ssbP4 : ssbW3 K z T ≅ ssbW4 K z T :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (compPairNatIsoRight _ (constSplitNatIso (middleTwoUnitor z T))))
def ssbP5 : ssbW4' K z T ≅ ssbW5 K z T :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (compPairNatIsoLeft (assocNatMidNatK z K T) _))
def ssbP6 : ssbW5' K z T ≅ ssbW6 K z T :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (compPairNatIsoRight _ (tensorLeftCompNatLeft z KT (lunit T))))

/-- `sinkSlideUpBlockT (K Z) z T` as a natural iso of the slot functors. -/
def sinkSlideUpBlockTNatK : ssbW0 K z T ≅ ssbW7 K z T :=
  ssbP1 K z T ≪≫ glueNat _ _ (by slot_glue) ≪≫ ssbP2 K z T ≪≫ glueNat _ _ (by slot_glue) ≪≫ ssbP3 K z T ≪≫
    glueNat _ _ (by slot_glue) ≪≫ ssbP4 K z T ≪≫ glueNat _ _ (by slot_glue) ≪≫ ssbP5 K z T ≪≫
    glueNat _ _ (by slot_glue) ≪≫ ssbP6 K z T ≪≫ glueNat _ _ (by slot_glue) ≪≫ reflNat _

theorem sinkSlideUpBlockTNatK_app (Z : X ⟶ Y) :
    (sinkSlideUpBlockTNatK K z T).app Z = sinkSlideUpBlockT (K.obj Z) z T := rfl

end Block

section Pair

variable {y₁ y₂ : B} (K : (X ⟶ Y) ⥤ (y₁ ⊗ y₂ ⟶ unitObj B)) (z T : B)

local notation "aI" => assocInv y₁ y₂ (z ⊗ T)
local notation "SS" => compPairF (K ⋙ tensorRF (𝟙 T) (y₁ ⊗ y₂) (unitObj B)) (cc (lunit T))

/-! `sinkSlideUpT F z T` (`NecklaceMoves`: the sink block on the pair slides over the bundle `z`, rest `T`): `Iso.refl` and the
six stages of `sinkSlideUpBlockT` under `a•`; then `slideOverT F z T` (`NecklaceSinkMoves`): the unit of `a` inserted. -/

/-- The target word of `sinkSlideUpT`: the crossing `a• ⊙ a• ⊙ (b ⊗ U_T) ⊙ a` (one constant), then `U_z ⊗ ((F ⊗ U_T) ⊙ L_T)`. -/
abbrev ssuTW7 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ (z ⊗ T)) ⟶ z ⊗ T) :=
  compPairF (cc (assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T))
    (SS ⋙ tensorLF (𝟙 z) ((y₁ ⊗ y₂) ⊗ T) T)

/-- `sinkSlideUpT (K Z) z T` as a natural iso of the slot functors. -/
def sinkSlideUpTNatK : sinkBlockFK K (z ⊗ T) ≅ ssuTW7 K z T :=
  reflNat (sinkBlockFK K (z ⊗ T)) ≪≫ glueNat _ _ (by slot_glue) ≪≫ compPairNatIsoRight (cc aI) (ssbP1 K z T) ≪≫
    glueNat _ _ (by slot_glue) ≪≫ compPairNatIsoRight (cc aI) (ssbP2 K z T) ≪≫ glueNat _ _ (by slot_glue) ≪≫
    compPairNatIsoRight (cc aI) (ssbP3 K z T) ≪≫ glueNat _ _ (by slot_glue) ≪≫
    compPairNatIsoRight (cc aI) (ssbP4 K z T) ≪≫ glueNat _ _ (by slot_glue) ≪≫
    compPairNatIsoRight (cc aI) (ssbP5 K z T) ≪≫ glueNat _ _ (by slot_glue) ≪≫
    compPairNatIsoRight (cc aI) (ssbP6 K z T) ≪≫ glueNat _ _ (by slot_glue) ≪≫ reflNat (ssuTW7 K z T)

theorem sinkSlideUpTNatK_app (Z : X ⟶ Y) : (sinkSlideUpTNatK K z T).app Z = sinkSlideUpT (K.obj Z) z T := rfl

abbrev sotW2 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ (z ⊗ T)) ⟶ z ⊗ T) :=
  compPairF (cc (assocInv y₁ y₂ (z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) z T ≫ (braid (y₁ ⊗ y₂) z ⊗ₘ 𝟙 T) ≫ assoc z (y₁ ⊗ y₂) T))
    (compPairF (cc (𝟙 z ⊗ₘ assoc y₁ y₂ T)) (sinkBlockFK K T ⋙ tensorLF (𝟙 z) (y₁ ⊗ (y₂ ⊗ T)) T))
/-- The target word of `slideOverT`: the crossing with the regrouping associator (one constant), then `U_z ⊗ sink block F T`. -/
abbrev sotW3 : (X ⟶ Y) ⥤ (y₁ ⊗ (y₂ ⊗ (z ⊗ T)) ⟶ z ⊗ T) :=
  compPairF (cc ((((assocInv y₁ y₂ (z ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) z T)) ≫ ((braid (y₁ ⊗ y₂) z) ⊗ₘ 𝟙 T)) ≫
      ((assoc z (y₁ ⊗ y₂) T) ≫ (𝟙 z ⊗ₘ (assoc y₁ y₂ T)))))
    (sinkBlockFK K T ⋙ tensorLF (𝟙 z) (y₁ ⊗ (y₂ ⊗ T)) T)

example (Z : X ⟶ Y) : (sotW3 K z T).obj Z =
    ((((assocInv y₁ y₂ (z ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) z T)) ≫ ((braid (y₁ ⊗ y₂) z) ⊗ₘ 𝟙 T)) ≫
        ((assoc z (y₁ ⊗ y₂) T) ≫ (𝟙 z ⊗ₘ (assoc y₁ y₂ T)))) ≫
      (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (K.obj Z ⊗ₘ 𝟙 T) ≫ lunit T)) := rfl

/-- Stage 2 of `slideOverT`: `tlComp₁₂ z` on the insertion of the unit of `a` before the sink. -/
def sotP2 : ssuTW7 K z T ≅ sotW2 K z T :=
  compPairNatIsoRight _ (tlComp₁₂NatCS z (lunitInvSplitNat SS ≪≫
    compPairNatIsoLeft (constSplitNatIso (assocUnit y₁ y₂ T)) SS ≪≫ assocNatIso _ _ _))

/-- `slideOverT (K Z) z T` as a natural iso of the slot functors, natural in the sink `K Z`. -/
def slideOverTNatK : sinkBlockFK K (z ⊗ T) ≅ sotW3 K z T :=
  sinkSlideUpTNatK K z T ≪≫ glueNat _ _ (by slot_glue) ≪≫ sotP2 K z T ≪≫ glueNat _ _ (by slot_glue) ≪≫
    reflNat (sotW3 K z T)

/-- The component at `Z` is the brick. -/
theorem slideOverTNatK_app (Z : X ⟶ Y) : (slideOverTNatK K z T).app Z = slideOverT (K.obj Z) z T := rfl

end Pair

section Enclosed

variable {x y₁ y₂ w : B} (F₁ : y₁ ⊗ y₂ ⟶ unitObj B) (K : (X ⟶ Y) ⥤ (x ⊗ w ⟶ unitObj B)) (z T : B)

local notation "Y'" => x ⊗ (y₁ ⊗ (y₂ ⊗ w))
local notation "sbT" => assocInv y₁ y₂ (w ⊗ T) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ T)) ≫ lunit (w ⊗ T)
local notation "AaI" U => (𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ w U) ≫ assocInv y₁ (y₂ ⊗ w) U)) ≫ assocInv x (y₁ ⊗ (y₂ ⊗ w)) U
local notation "crossE" => assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) z T ≫ (braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) z ⊗ₘ 𝟙 T) ≫
  assoc z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T
local notation "RR" => assoc x (y₁ ⊗ (y₂ ⊗ w)) T ≫ (𝟙 x ⊗ₘ (assoc y₁ (y₂ ⊗ w) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ w T)))
local notation "SE" => compPairF (enclosedK F₁ K ⋙ tensorRF (𝟙 T) (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) (unitObj B)) (cc (lunit T))

/-! `enclosedSlideOverT F₁ F₂ z T` (`NecklaceSinkMoves`: the enclosed sinks slide over the bundle `z` together), with the
second sink `F₂ = K Z`: `enclosedBlock` at `z ⊗ T`, `sinkSlideUpBlockT` of the fused sink, the fused sink opened again under
`U_z` (`enclosedCancel`, `enclosedBlock` at `T` backwards, `tensorLeftComp₃`), the bookkeeping `enclosedSlideOverTRebr`. -/

abbrev esoW2 : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ (z ⊗ T)))) ⟶ z ⊗ T) :=
  compPairF (cc (AaI (z ⊗ T))) (ssbW7 (enclosedK F₁ K) z T)
abbrev esoW3 : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ (z ⊗ T)))) ⟶ z ⊗ T) :=
  compPairF (cc (AaI (z ⊗ T))) (compPairF (cc crossE) (compPairF (cc (𝟙 z ⊗ₘ RR))
    (compPairF (cc (𝟙 z ⊗ₘ (𝟙 x ⊗ₘ sbT))) (sinkBlockFK K T ⋙ tensorLF (𝟙 z) (x ⊗ (w ⊗ T)) T))))
abbrev esoW3' : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ (z ⊗ T)))) ⟶ z ⊗ T) :=
  compPairF (compPairF (cc (AaI (z ⊗ T))) (compPairF (cc crossE) (cc (𝟙 z ⊗ₘ RR))))
    (compPairF (cc (𝟙 z ⊗ₘ (𝟙 x ⊗ₘ sbT))) (sinkBlockFK K T ⋙ tensorLF (𝟙 z) (x ⊗ (w ⊗ T)) T))
/-- The target word of the brick: the block crossing with its regroupings (one constant), `U_z ⊗ (U_x ⊗ sink F₁ (w ⊗ T))`,
`U_z ⊗ sink block F₂ T`. -/
abbrev esoW4 : (X ⟶ Y) ⥤ (x ⊗ (y₁ ⊗ (y₂ ⊗ (w ⊗ (z ⊗ T)))) ⟶ z ⊗ T) :=
  compPairF (cc (((((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ w (z ⊗ T))) ≫ (assocInv y₁ (y₂ ⊗ w) (z ⊗ T)))) ≫
      (assocInv x (y₁ ⊗ (y₂ ⊗ w)) (z ⊗ T))) ≫ (assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) z T)) ≫
      ((braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) z) ⊗ₘ 𝟙 T)) ≫ ((assoc z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T) ≫
      (𝟙 z ⊗ₘ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (𝟙 x ⊗ₘ ((assoc y₁ (y₂ ⊗ w) T) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ w T)))))))))
    (compPairF (cc (𝟙 z ⊗ₘ (𝟙 x ⊗ₘ sbT))) (sinkBlockFK K T ⋙ tensorLF (𝟙 z) (x ⊗ (w ⊗ T)) T))

example (Z : X ⟶ Y) : (esoW4 F₁ K z T).obj Z =
    (((((𝟙 x ⊗ₘ ((𝟙 y₁ ⊗ₘ (assocInv y₂ w (z ⊗ T))) ≫ (assocInv y₁ (y₂ ⊗ w) (z ⊗ T)))) ≫
      (assocInv x (y₁ ⊗ (y₂ ⊗ w)) (z ⊗ T))) ≫ (assocInv (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) z T)) ≫
      ((braid (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) z) ⊗ₘ 𝟙 T)) ≫ ((assoc z (x ⊗ (y₁ ⊗ (y₂ ⊗ w))) T) ≫
      (𝟙 z ⊗ₘ ((assoc x (y₁ ⊗ (y₂ ⊗ w)) T) ≫ (𝟙 x ⊗ₘ ((assoc y₁ (y₂ ⊗ w) T) ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ w T)))))))) ≫
      (𝟙 z ⊗ₘ (𝟙 x ⊗ₘ (assocInv y₁ y₂ (w ⊗ T) ≫ (F₁ ⊗ₘ 𝟙 (w ⊗ T)) ≫ lunit (w ⊗ T)))) ≫
      (𝟙 z ⊗ₘ (assocInv x w T ≫ (K.obj Z ⊗ₘ 𝟙 T) ≫ lunit T)) := rfl

/-- The inner rewriting of stage 3: the unit `enclosedCancel` inserted and `enclosedBlock F₁ F₂ T` read backwards. -/
noncomputable def esoH3 : SE ≅ compPairF (cc RR) (compPairF (cc (𝟙 x ⊗ₘ sbT)) (sinkBlockFK K T)) :=
  lunitInvSplitNat SE ≪≫ compPairNatIsoLeft (constSplitNatIso (enclosedCancel x y₁ y₂ w T).symm) SE ≪≫
    assocNatIso _ _ _ ≪≫ compPairNatIsoRight (cc RR) (enclosedBlockNatK F₁ K T).symm
noncomputable def esoP3 : esoW2 F₁ K z T ≅ esoW3 F₁ K z T :=
  compPairNatIsoRight _ (compPairNatIsoRight _ (tlWhiskNatK z (esoH3 F₁ K T) ≪≫
    (tensorLeftComp₃NatLast z RR (𝟙 x ⊗ₘ sbT) (sinkBlockFK K T)).symm))
noncomputable def esoP4 : esoW3' F₁ K z T ≅ esoW4 F₁ K z T :=
  compPairNatIsoLeft (constMerge₃NatIso (enclosedSlideOverTRebr x y₁ y₂ w z T)) _

/-- `enclosedSlideOverT F₁ (K Z) z T` as a natural iso of the slot functors, natural in the second sink `K Z`. -/
noncomputable def enclosedSlideOverTNatK : enbW0 F₁ K (z ⊗ T) ≅ esoW4 F₁ K z T :=
  enclosedBlockNatK F₁ K (z ⊗ T) ≪≫ glueNat _ _ (by slot_glue) ≪≫
    compPairNatIsoRight (cc (AaI (z ⊗ T))) (sinkSlideUpBlockTNatK (enclosedK F₁ K) z T) ≪≫
    glueNat _ _ (by slot_glue) ≪≫ esoP3 F₁ K z T ≪≫ glueNat _ _ (by slot_glue) ≪≫ esoP4 F₁ K z T ≪≫
    glueNat _ _ (by slot_glue) ≪≫ reflNat (esoW4 F₁ K z T)

/-- The component at `Z` is the brick. -/
theorem enclosedSlideOverTNatK_app (Z : X ⟶ Y) :
    (enclosedSlideOverTNatK F₁ K z T).app Z = enclosedSlideOverT F₁ (K.obj Z) z T := rfl

end Enclosed

end SinkSlides


end Cattrace.BraidedMonoidalBicategory
