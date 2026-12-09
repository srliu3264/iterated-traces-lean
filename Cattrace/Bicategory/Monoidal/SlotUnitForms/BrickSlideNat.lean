import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcross
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink

/-! # The W-bundle bricks of side B, with the event as a parameter (part `SlotUnitForms.BrickSlideNat`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G2). G3's W-bundle bricks of G4's `BricksB` — the source
brick `srcAcrossW d Z₁ Zr W T` (`g1eBSrcWAcross3-6`: the source `E*_8` inserted after the single strand `W` carried back
across the crossing `⟦(Z₁ Zr) ▷ W⟧` with the rest `T`) and the sink brick `sinkAcrossW d Z₁ Z₂ W T` (`g1eBSinkWAcross1-4`:
the sink `C*_7` on the pair in front of `W` carried back across `⟦(Z₁ Z₂) ▷ (y₁ y₂ W)⟧`) — restated with the source
`S : I ⟶ z₁ ⊗ z₂` resp. the sink `F : y₁ ⊗ y₂ ⟶ I` as a parameter, same bodies, so that G4's bricks are instances by `rfl`
(`g1eBSrcWAcross4 d M N P = srcAcrossWg d.evDual A d.dual A d.dual`, `g1eBSinkWAcross2 d M N P = sinkAcrossWg d.coevDual A
d.dual A d.dual`). Both are `srcAcrossCore` of their two end cells; the bundle crossing they share (the right-hand crossing of
`srcAcrossWg`, the left-hand crossing of `sinkAcrossWg`: the crossing of the pair over the re-nested bundle `b₁ ⊗ (b₂ ⊗ b₃)`
with the re-nesting letters) is `bundleCrossW`. The naturality of the slide of a sink over a strand against these bricks
(the walk blocks `g1eBSq27Blk263`, `g1eBSq33Blk514`, `g1eBSq36Blk331`) is the part `BrickSlideHex`.

* `Cattrace.MonoidalBicategory`: `srcAcrossW1g`, `srcAcrossW7g` (G4's `srcAcrossW1`, `srcAcrossW7`); `sinkAcrossB1g`,
  `sinkAcrossB7g` (G4's `sinkAcrossB1`, `sinkAcrossB7`; the sink fired at the bottom of a stacking is G3's `sinkAtF`, G4's
  `c7SinkOn`; the re-nesting `c7Nest`, `c7NestInv`, `c7Counit` are `srcNest`, `srcNestInv`, `srcNestCounit`).
* `Cattrace.BraidedMonoidalBicategory`: `bundleCrossW`, `srcAcrossWg`, `sinkAcrossWg`, `sinkAcrossWg_eq_core`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-! ### The end cells of the W-bundle source brick (G4's `srcAcrossW1`, `srcAcrossW7`, the source `S` a parameter) -/

/-- Letter 1 of the W-bundle source brick: the right-insertion regrouping onto `W` (`srcRegroupRInv`, under
`U_{Z₁} ⊗ (U_{Zr} ⊗ −)`) and the naturality of `a•` at `(U, U, srcAtR ⊗ U)`. G4's `srcAcrossW1 d Z₁ Zr W T` at
`S := d.evDual`. -/
def srcAcrossW1g {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) :
    (𝟙 Z₁ ⊗ₘ (𝟙 Zr ⊗ₘ (𝟙 W ⊗ₘ srcAt S T))) ≫
        ((𝟙 Z₁ ⊗ₘ (𝟙 Zr ⊗ₘ srcNestInv W z₁ z₂ T)) ≫ assocInv Z₁ Zr ((W ⊗ (z₁ ⊗ z₂)) ⊗ T)) ≅
      assocInv Z₁ Zr (W ⊗ T) ≫ ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ (srcAtR S W ⊗ₘ 𝟙 T)) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tlComp₂₁ Z₁ (tlComp₂₁ Zr (srcRegroupRInv S W T).symm))
      (assocInv Z₁ Zr ((W ⊗ (z₁ ⊗ z₂)) ⊗ T)) ≪≫
    assocInvNat (𝟙 Z₁) (𝟙 Zr) (srcAtR S W ⊗ₘ 𝟙 T)

/-- The last letter of the W-bundle source brick: the unit box of `(Z₁ ⊗ Zr) ⊗ T` removed, the right-insertion regrouping
read backwards (`srcRegroupR`), the carry of the source past `a_{Z₁,Zr,T}` (`srcBottomPast`). G4's `srcAcrossW7 d Z₁ Zr W T`
at `S := d.evDual`. -/
def srcAcrossW7g {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) :
    (srcAtR S W ⊗ₘ ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ 𝟙 T)) ≫
        (assoc W (z₁ ⊗ z₂) ((Z₁ ⊗ Zr) ⊗ T) ≫
          (𝟙 W ⊗ₘ (assoc z₁ z₂ ((Z₁ ⊗ Zr) ⊗ T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc Z₁ Zr T))))) ≅
      (𝟙 W ⊗ₘ assoc Z₁ Zr T) ≫ (𝟙 W ⊗ₘ srcAt S (Z₁ ⊗ (Zr ⊗ T))) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (srcAtR S W))
      (tensorIdLeft Z₁ Zr (𝟙 T) ≪≫ (tensorFun B).mapId (Z₁ ⊗ Zr, T)))) _ ≪≫
    whiskerLeftIso (srcAtR S W ⊗ₘ 𝟙 ((Z₁ ⊗ Zr) ⊗ T))
      (whiskerLeftIso (assoc W (z₁ ⊗ z₂) ((Z₁ ⊗ Zr) ⊗ T))
          (tensorLeftComp W (assoc z₁ z₂ ((Z₁ ⊗ Zr) ⊗ T)) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc Z₁ Zr T))).symm ≪≫
        (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (srcRegroupR S W ((Z₁ ⊗ Zr) ⊗ T)).symm
      (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc Z₁ Zr T))) ≪≫
    tlComp₂₂ W (srcBottomPast S (assoc Z₁ Zr T)).symm

/-! ### The end cells of the W-bundle sink brick (G4's `sinkAcrossB1`, `sinkAcrossB7`, the sink `F` a parameter) -/

/-- Letter 1 of the W-bundle sink brick (`W` a single strand): the sink regrouped onto `W` (`sinkRegroup`, under
`U_{Z₁} ⊗ (U_{Z₂} ⊗ −)`) and the naturality of `a•` at `(U, U, sinkAtF ⊗ U)`. G4's `sinkAcrossB1 d Z₁ Z₂ W T` at
`F := d.coevDual`. -/
def sinkAcrossB1g {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B) :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ sinkAtF F (W ⊗ T))) ≫ assocInv Z₁ Z₂ (W ⊗ T) ≅
      ((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ srcNestInv y₁ y₂ W T)) ≫ assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T)) ≫
        ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ (sinkAtF F W ⊗ₘ 𝟙 T)) :=
  whiskerRightIso (tlComp₁₂ Z₁ (tlComp₁₂ Z₂ (sinkRegroup F W T))) (assocInv Z₁ Z₂ (W ⊗ T)) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ srcNestInv y₁ y₂ W T)) (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (sinkAtF F W ⊗ₘ 𝟙 T)) ≪≫
    (α_ _ _ _).symm

/-- The last letter of the W-bundle sink brick (`W` a single strand): the unit box of `(Z₁ ⊗ Z₂) ⊗ T` removed, the counit of
the re-nesting (`srcNestCounit`), `sinkRegroup` read backwards, the carry of the sink past `U_W ⊗ a_{Z₁,Z₂,T}`
(`sinkBottomPast`), the re-nesting split into the generated letters. G4's `sinkAcrossB7 d Z₁ Z₂ W T` at `F := d.coevDual`. -/
def sinkAcrossB7g {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B) :
    (sinkAtF F W ⊗ₘ ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ 𝟙 T)) ≫ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T) ≅
      (assoc y₁ (y₂ ⊗ W) ((Z₁ ⊗ Z₂) ⊗ T) ≫
          (𝟙 y₁ ⊗ₘ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T) ≫ (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T))))) ≫
        sinkAtF F (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T))) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (sinkAtF F W))
      (tensorIdLeft Z₁ Z₂ (𝟙 T) ≪≫ (tensorFun B).mapId (Z₁ ⊗ Z₂, T)))) (𝟙 W ⊗ₘ assoc Z₁ Z₂ T) ≪≫
    (λ_ _).symm ≪≫
    whiskerRightIso (srcNestCounit y₁ y₂ W ((Z₁ ⊗ Z₂) ⊗ T)).symm _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (srcNest y₁ y₂ W ((Z₁ ⊗ Z₂) ⊗ T))
      ((α_ _ _ _).symm ≪≫
        whiskerRightIso (sinkRegroup F W ((Z₁ ⊗ Z₂) ⊗ T)).symm (𝟙 W ⊗ₘ assoc Z₁ Z₂ T) ≪≫
        (sinkBottomPast F (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (assoc y₁ (y₂ ⊗ W) ((Z₁ ⊗ Z₂) ⊗ T))
        (tensorLeftComp y₁ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T)) (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T))))
      (sinkAtF F (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T))))

end

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

noncomputable section

/-- **The bundle crossing of the W-bundle bricks**: the pair `(y₁, y₂)` crosses the re-nested bundle `b₁ ⊗ (b₂ ⊗ b₃)` with
the rest `T`, the re-nesting `Φ•` of the bundle in front (under `U_{y₁} ⊗ (U_{y₂} ⊗ −)`) and `Φ` behind, split into the
generated letters: the right-hand crossing of `srcAcrossWg S y₁ y₂ b₁ T` (bundle `(W, z₁, z₂)`) and the left-hand crossing
of `sinkAcrossWg F' y₁ y₂ b₃ T` (bundle `(y₁', y₂', W)`), the same term. -/
abbrev bundleCrossW (y₁ y₂ b₁ b₂ b₃ T : B) :
    y₁ ⊗ (y₂ ⊗ (b₁ ⊗ (b₂ ⊗ (b₃ ⊗ T)))) ⟶ b₁ ⊗ (b₂ ⊗ (b₃ ⊗ (y₁ ⊗ (y₂ ⊗ T)))) :=
  ((((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ srcNestInv b₁ b₂ b₃ T)) ≫ assocInv y₁ y₂ ((b₁ ⊗ (b₂ ⊗ b₃)) ⊗ T)) ≫
        assocInv (y₁ ⊗ y₂) (b₁ ⊗ (b₂ ⊗ b₃)) T) ≫
      (braid (y₁ ⊗ y₂) (b₁ ⊗ (b₂ ⊗ b₃)) ⊗ₘ 𝟙 T)) ≫
    (assoc (b₁ ⊗ (b₂ ⊗ b₃)) (y₁ ⊗ y₂) T ≫
      (assoc b₁ (b₂ ⊗ b₃) ((y₁ ⊗ y₂) ⊗ T) ≫
        (𝟙 b₁ ⊗ₘ (assoc b₂ b₃ ((y₁ ⊗ y₂) ⊗ T) ≫ (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ assoc y₁ y₂ T))))))

/-- **The W-bundle source brick** (G4's `srcAcrossW d Z₁ Zr W T` at `S := d.evDual`): `srcAcrossCore` of its two end cells.
In G4's form `cross ⊙ event-after ≅ event-before ⊙ cross'`, `cross'` the bundle crossing `bundleCrossW Z₁ Zr W z₁ z₂ T`. -/
def srcAcrossWg {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) :
    (((assocInv Z₁ Zr (W ⊗ T) ≫ assocInv (Z₁ ⊗ Zr) W T) ≫ (braid (Z₁ ⊗ Zr) W ⊗ₘ 𝟙 T)) ≫
        (assoc W (Z₁ ⊗ Zr) T ≫ (𝟙 W ⊗ₘ assoc Z₁ Zr T))) ≫
      (𝟙 W ⊗ₘ srcAt S (Z₁ ⊗ (Zr ⊗ T))) ≅
    (𝟙 Z₁ ⊗ₘ (𝟙 Zr ⊗ₘ (𝟙 W ⊗ₘ srcAt S T))) ≫
      (((((𝟙 Z₁ ⊗ₘ (𝟙 Zr ⊗ₘ srcNestInv W z₁ z₂ T)) ≫ assocInv Z₁ Zr ((W ⊗ (z₁ ⊗ z₂)) ⊗ T)) ≫
            assocInv (Z₁ ⊗ Zr) (W ⊗ (z₁ ⊗ z₂)) T) ≫
          (braid (Z₁ ⊗ Zr) (W ⊗ (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T)) ≫
        (assoc (W ⊗ (z₁ ⊗ z₂)) (Z₁ ⊗ Zr) T ≫
          (assoc W (z₁ ⊗ z₂) ((Z₁ ⊗ Zr) ⊗ T) ≫
            (𝟙 W ⊗ₘ (assoc z₁ z₂ ((Z₁ ⊗ Zr) ⊗ T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc Z₁ Zr T))))))) :=
  srcAcrossCore (srcAcrossW1g S Z₁ Zr W T) (srcAcrossW7g S Z₁ Zr W T)

/-- **The W-bundle sink brick** (G4's `sinkAcrossW d Z₁ Z₂ W T` at `F := d.coevDual`): the pasting of the end cell
`sinkAcrossB1g`, the naturality squares of `a•`, `b ⊗ U_T`, `a` at the sink, and `sinkAcrossB7g`, reversed (`srcAcrossCore`,
`sinkAcrossWg_eq_core`). In G4's form `cross ⊙ event-after ≅ event-before ⊙ cross'`, `cross` the bundle crossing
`bundleCrossW Z₁ Z₂ y₁ y₂ W T`. -/
def sinkAcrossWg {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B) :
    (((((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ srcNestInv y₁ y₂ W T)) ≫ assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T)) ≫
          assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T) ≫
        (braid (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) ⊗ₘ 𝟙 T)) ≫
        (assoc (y₁ ⊗ (y₂ ⊗ W)) (Z₁ ⊗ Z₂) T ≫
          (assoc y₁ (y₂ ⊗ W) ((Z₁ ⊗ Z₂) ⊗ T) ≫
            (𝟙 y₁ ⊗ₘ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T) ≫ (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T))))))) ≫
        sinkAtF F (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T))) ≅
      (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ sinkAtF F (W ⊗ T))) ≫
        (((assocInv Z₁ Z₂ (W ⊗ T) ≫ assocInv (Z₁ ⊗ Z₂) W T) ≫ (braid (Z₁ ⊗ Z₂) W ⊗ₘ 𝟙 T)) ≫
          (assoc W (Z₁ ⊗ Z₂) T ≫ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T))) :=
  (compNat (compNat (compNat (sinkAcrossB1g F Z₁ Z₂ W T)
        (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W) (𝟙 T)))
      (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W)) (𝟙 T)))
    (compNat (assocNat (sinkAtF F W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T)) (sinkAcrossB7g F Z₁ Z₂ W T))).symm

/-- The sink brick is `srcAcrossCore` of its two end cells (the twin of `sinkAcrossZF_eq_core`). -/
theorem sinkAcrossWg_eq_core {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B) :
    sinkAcrossWg F Z₁ Z₂ W T = srcAcrossCore (sinkAcrossB1g F Z₁ Z₂ W T) (sinkAcrossB7g F Z₁ Z₂ W T) := rfl

/-- The right-hand crossing of the source brick is `bundleCrossW` at the bundle `(W, z₁, z₂)` (by definition). -/
theorem srcAcrossWg_cross_eq (z₁ z₂ Z₁ Zr W T : B) :
    (((((𝟙 Z₁ ⊗ₘ (𝟙 Zr ⊗ₘ srcNestInv W z₁ z₂ T)) ≫ assocInv Z₁ Zr ((W ⊗ (z₁ ⊗ z₂)) ⊗ T)) ≫
            assocInv (Z₁ ⊗ Zr) (W ⊗ (z₁ ⊗ z₂)) T) ≫
          (braid (Z₁ ⊗ Zr) (W ⊗ (z₁ ⊗ z₂)) ⊗ₘ 𝟙 T)) ≫
        (assoc (W ⊗ (z₁ ⊗ z₂)) (Z₁ ⊗ Zr) T ≫
          (assoc W (z₁ ⊗ z₂) ((Z₁ ⊗ Zr) ⊗ T) ≫
            (𝟙 W ⊗ₘ (assoc z₁ z₂ ((Z₁ ⊗ Zr) ⊗ T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc Z₁ Zr T))))))) =
      bundleCrossW Z₁ Zr W z₁ z₂ T := rfl

/-- The left-hand crossing of the sink brick is `bundleCrossW` at the bundle `(y₁, y₂, W)` (by definition). -/
theorem sinkAcrossWg_cross_eq (y₁ y₂ Z₁ Z₂ W T : B) :
    (((((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ srcNestInv y₁ y₂ W T)) ≫ assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T)) ≫
          assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T) ≫
        (braid (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) ⊗ₘ 𝟙 T)) ≫
        (assoc (y₁ ⊗ (y₂ ⊗ W)) (Z₁ ⊗ Z₂) T ≫
          (assoc y₁ (y₂ ⊗ W) ((Z₁ ⊗ Z₂) ⊗ T) ≫
            (𝟙 y₁ ⊗ₘ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T) ≫ (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T))))))) =
      bundleCrossW Z₁ Z₂ y₁ y₂ W T := rfl

end

end BraidedMonoidalBicategory

end Cattrace

#print axioms Cattrace.BraidedMonoidalBicategory.srcAcrossWg
#print axioms Cattrace.BraidedMonoidalBicategory.sinkAcrossWg
