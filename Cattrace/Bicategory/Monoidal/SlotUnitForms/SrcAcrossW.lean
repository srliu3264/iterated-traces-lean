import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcross
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves

/-!
# Right-identity bricks: the source inserted before the W-bundle, carried across the crossing (G3 a1c63)

For G4's `g1eRASrcWAcross1` (the right identity `gamma1SlotR_eq`, stage (3), words 37–46): the source `S : I ⟶ z₁ ⊗ z₂`
(`C_5 = d.coev` on the fresh strands `(1 2)`) is born directly before the bundle `W = (3 4)` of the crossing
`s8a = ⟦8 ▷ (3 4)⟧`, `Z = 8`, rest `T = (9 10)`, and is carried back across the crossing: the LEFT insertion `srcAt S W`
(`U_Z ⊗ srcAt S (W ⊗ T)` one strand deep before the crossing, `srcAt S (W ⊗ (Z ⊗ T))` at the top after it). The engine is
`srcAcrossCore`/`srcAcrossCoreBare` (SrcAcross) with `evZ = U_Z`, `evW = srcAt S W`, the end cells on the regrouping law of the
left insertion (`srcRegroupInv`, `srcRegroup`); the same family as G4's own `srcL1Inner`/`srcAcrossL7` (BricksA, the left
identity), at depth 0 in `W`.

* `srcAcrossWL1 S Z W T`: the first letter — the source one strand deep, re-nested by `Φ•` (`srcNestInv`), is the insertion
  on `W` tensored with `U_T`, under `U_Z` (`tlComp₂₁ Z (srcRegroupInv S W T).symm`);
* `srcAcrossWL7 S Z W T`: the last letter — the insertion on `W` tensored with `U_Z ⊗ U_T`, re-nested by `Φ` (`srcNest`), is
  the insertion at the top (`tensorIdRight`, `srcRegroup`);
* `srcAcrossWL₀ S Z W T`: the bare brick, in G4's form `core(cross) ⊙ event-after ≅ event-before ⊙ core(cross')`;
* `srcAcrossWL1F`, `srcAcrossWL7F`, `srcAcrossWLF₀ S Z W T E₀ E'`: the brick with an un-nesting letter `E₀ : Wn ⟶ W ⊗ T` of the
  `W`-part before the crossing (under `U_Z`) and a re-nesting letter `E' : W ⊗ (Z ⊗ T) ⟶ Zn'` after it (the source carried past
  them by `srcBottomPast`);
* `srcAcrossWL₀' S Z W₁ W₂ T`: the bare brick with `W = W₁ ⊗ W₂` un-nested (`E₀ = a•_{W₁,W₂,T}`, `E' = a_{W₁,W₂,Z⊗T}`), letter by
  letter the engine's spelling when `W` is a two-strand bundle.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

noncomputable section

section Bare

variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W T : B)

/-- The first letter of the W-source brick: the source inserted before `W ⊗ T` under `Z`, re-nested by `Φ•`, is the
insertion on `W` tensored with `U_T`, under `U_Z` (`srcRegroupInv` under `U_Z ⊗ −`). -/
def srcAcrossWL1 :
    (𝟙 Z ⊗ₘ srcAt S (W ⊗ T)) ≫ (𝟙 Z ⊗ₘ srcNestInv z₁ z₂ W T) ≅ 𝟙 Z ⊗ₘ (srcAt S W ⊗ₘ 𝟙 T) :=
  tlComp₂₁ Z (srcRegroupInv S W T).symm

/-- The last letter of the W-source brick: the insertion on `W` tensored with `U_Z ⊗ U_T` and re-nested by `Φ` is the
insertion at the top of `W ⊗ (Z ⊗ T)` (the unit constraint `tensorIdRight`, `srcRegroup`). -/
def srcAcrossWL7 :
    (srcAt S W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ srcNest z₁ z₂ W (Z ⊗ T) ≅ srcAt S (W ⊗ (Z ⊗ T)) :=
  whiskerRightIso (tensorIdRight (srcAt S W) Z T) (srcNest z₁ z₂ W (Z ⊗ T)) ≪≫ (srcRegroup S W (Z ⊗ T)).symm

/-- **The bare W-source brick**: the source `S` born directly before `W` (one strand deep, under `Z`) carried back across the
crossing `⟦Z ▷ W⟧` with the rest `T`, in G4's form `core(cross) ⊙ event-after ≅ event-before ⊙ core(cross')`
(`srcAcrossCoreBare` with `evZ = U_Z`, `evW = srcAt S W`). -/
def srcAcrossWL₀ :
    ((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ srcAt S (W ⊗ (Z ⊗ T)) ≅
      (𝟙 Z ⊗ₘ srcAt S (W ⊗ T)) ≫
        ((((𝟙 Z ⊗ₘ srcNestInv z₁ z₂ W T) ≫ assocInv Z (z₁ ⊗ (z₂ ⊗ W)) T) ≫ (braid Z (z₁ ⊗ (z₂ ⊗ W)) ⊗ₘ 𝟙 T)) ≫
          (assoc (z₁ ⊗ (z₂ ⊗ W)) Z T ≫ srcNest z₁ z₂ W (Z ⊗ T))) :=
  srcAcrossCoreBare (srcAcrossWL1 S Z W T) (srcAcrossWL7 S Z W T)

end Bare

section Letters

variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W T : B) {Wn Zn' : B} (E₀ : Wn ⟶ W ⊗ T) (E' : W ⊗ (Z ⊗ T) ⟶ Zn')

/-- The first letter with the un-nesting letter `E₀` of the `W`-part: the source before `E₀` carried past it
(`srcBottomPast`) and regrouped (`srcRegroupInv`), under `U_Z`. -/
def srcAcrossWL1F :
    (𝟙 Z ⊗ₘ srcAt S Wn) ≫ (𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₀)) ≫ srcNestInv z₁ z₂ W T)) ≅
      (𝟙 Z ⊗ₘ E₀) ≫ (𝟙 Z ⊗ₘ (srcAt S W ⊗ₘ 𝟙 T)) :=
  tlComp₂₂ Z ((α_ _ _ _).symm ≪≫ whiskerRightIso (srcBottomPast S E₀).symm (srcNestInv z₁ z₂ W T) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso E₀ (srcRegroupInv S W T).symm)

/-- The last letter with the re-nesting letter `E'` after the crossing: `srcAcrossWL7` and the source carried past `E'`. -/
def srcAcrossWL7F :
    (srcAt S W ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) ≫ (srcNest z₁ z₂ W (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'))) ≅ E' ≫ srcAt S Zn' :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (srcAcrossWL7 S Z W T) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E')) ≪≫ (srcBottomPast S E').symm

/-- **The W-source brick with letters**: the `W`-part un-nested by `E₀ : Wn ⟶ W ⊗ T` under `Z` before the crossing and the
strands re-nested by `E' : W ⊗ (Z ⊗ T) ⟶ Zn'` after it; the source `S` born before `Wn` (one strand deep) carried back across
`⟦Z ▷ W⟧` with the rest `T` (`srcAcrossCore` with `evZ = U_Z`, `evW = srcAt S W`). -/
def srcAcrossWLF₀ :
    ((((𝟙 Z ⊗ₘ E₀) ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ (assoc W Z T ≫ E')) ≫ srcAt S Zn' ≅
      (𝟙 Z ⊗ₘ srcAt S Wn) ≫
        ((((𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E₀)) ≫ srcNestInv z₁ z₂ W T)) ≫ assocInv Z (z₁ ⊗ (z₂ ⊗ W)) T) ≫
            (braid Z (z₁ ⊗ (z₂ ⊗ W)) ⊗ₘ 𝟙 T)) ≫
          (assoc (z₁ ⊗ (z₂ ⊗ W)) Z T ≫ (srcNest z₁ z₂ W (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'))))) :=
  srcAcrossCore (srcAcrossWL1F S Z W T E₀) (srcAcrossWL7F S Z W T E')

end Letters

/-- **The bare W-source brick with `W = W₁ ⊗ W₂` un-nested**: the engine's spelling when `W` is a two-strand bundle — the
crossing's letters `U_Z ⊗ a•_{W₁,W₂,T}` before and `a_{W₁,W₂,Z⊗T}` after re-nest the strands of `W`, the source is born before
`W₁ ⊗ (W₂ ⊗ T)` and ends at the top of `W₁ ⊗ (W₂ ⊗ (Z ⊗ T))` (`srcAcrossWLF₀` at `E₀ = a•`, `E' = a`). -/
def srcAcrossWL₀' {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ T : B) :
    ((((𝟙 Z ⊗ₘ assocInv W₁ W₂ T) ≫ assocInv Z (W₁ ⊗ W₂) T) ≫ (braid Z (W₁ ⊗ W₂) ⊗ₘ 𝟙 T)) ≫
        (assoc (W₁ ⊗ W₂) Z T ≫ assoc W₁ W₂ (Z ⊗ T))) ≫ srcAt S (W₁ ⊗ (W₂ ⊗ (Z ⊗ T))) ≅
      (𝟙 Z ⊗ₘ srcAt S (W₁ ⊗ (W₂ ⊗ T))) ≫
        ((((𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T)) ≫ srcNestInv z₁ z₂ (W₁ ⊗ W₂) T)) ≫
              assocInv Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T) ≫
            (braid Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) ⊗ₘ 𝟙 T)) ≫
          (assoc (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) Z T ≫
            (srcNest z₁ z₂ (W₁ ⊗ W₂) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T)))))) :=
  srcAcrossWLF₀ S Z (W₁ ⊗ W₂) T (assocInv W₁ W₂ T) (assoc W₁ W₂ (Z ⊗ T))

/-- `srcAcrossWL₀'` in the spelling of G4's engine (`g1eRASrcWAcross1`): the re-nesting letters before the crossing are written
`U_Z ⊗ ((U_{z₁} ⊗ ((U_{z₂} ⊗ a•) ⊙ a•)) ⊙ a•)` and the letters after it `a ⊙ (a ⊙ (U_{z₁} ⊗ (a ⊙ (U_{z₂} ⊗ a))))`, i.e. the
tensorator `tensorLeftComp z₁` applied once on each side of the crossing. -/
def srcAcrossWL₀'' {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z W₁ W₂ T : B) :
    ((((𝟙 Z ⊗ₘ assocInv W₁ W₂ T) ≫ assocInv Z (W₁ ⊗ W₂) T) ≫ (braid Z (W₁ ⊗ W₂) ⊗ₘ 𝟙 T)) ≫
        (assoc (W₁ ⊗ W₂) Z T ≫ assoc W₁ W₂ (Z ⊗ T))) ≫ srcAt S (W₁ ⊗ (W₂ ⊗ (Z ⊗ T))) ≅
    (𝟙 Z ⊗ₘ srcAt S (W₁ ⊗ (W₂ ⊗ T))) ≫
      ((((𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T) ≫ assocInv z₂ (W₁ ⊗ W₂) T)) ≫ assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T)) ≫
            assocInv Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T) ≫ (braid Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) ⊗ₘ 𝟙 T)) ≫
        (assoc (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) Z T ≫
          (assoc z₁ (z₂ ⊗ (W₁ ⊗ W₂)) (Z ⊗ T) ≫
            (𝟙 z₁ ⊗ₘ (assoc z₂ (W₁ ⊗ W₂) (Z ⊗ T) ≫ (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T))))))) :=
  srcAcrossWL₀' S Z W₁ W₂ T ≪≫
    whiskerLeftIso (𝟙 Z ⊗ₘ srcAt S (W₁ ⊗ (W₂ ⊗ T)))
      (whiskerRightIso
        (whiskerRightIso
          (whiskerRightIso
            (tlWhisk Z ((α_ _ _ _).symm ≪≫
              whiskerRightIso (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ assocInv W₁ W₂ T) (assocInv z₂ (W₁ ⊗ W₂) T))
                (assocInv z₁ (z₂ ⊗ (W₁ ⊗ W₂)) T)))
            (assocInv Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) T))
          (braid Z (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) ⊗ₘ 𝟙 T))
        (assoc (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) Z T ≫
          (srcNest z₁ z₂ (W₁ ⊗ W₂) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T))))) ≪≫
      whiskerLeftIso _
        (whiskerLeftIso (assoc (z₁ ⊗ (z₂ ⊗ (W₁ ⊗ W₂))) Z T)
          (α_ _ _ _ ≪≫
            whiskerLeftIso (assoc z₁ (z₂ ⊗ (W₁ ⊗ W₂)) (Z ⊗ T))
              (tensorLeftComp z₁ (assoc z₂ (W₁ ⊗ W₂) (Z ⊗ T)) (𝟙 z₂ ⊗ₘ assoc W₁ W₂ (Z ⊗ T))))))

end

end BraidedMonoidalBicategory

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `(U_Z ⊗ f) ⊙ (U_Z ⊗ g) ≅ U` from `f ⊙ g ≅ U`: the tensorator `tensorLeftComp`, the cancellation whiskered, the unit
constraint of `⊗`. -/
noncomputable def tlCancel (Z : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g ≅ 𝟙 X) :
    (𝟙 Z ⊗ₘ f) ≫ (𝟙 Z ⊗ₘ g) ≅ 𝟙 (Z ⊗ X) :=
  tlComp₂₁ Z h ≪≫ (tensorFun B).mapId (Z, X)

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- `blockSylPair X (W₁ ⊗ W₂) T` with the bundle `Y = W₁ ⊗ W₂` written nested, as G4's engine writes the cancelling pair of
block crossings `⟦X ▷ (W₁ W₂)⟧ ⊙ ⟦(W₁ W₂) ▷ X⟧` (`g1eRASylCancel1`): the re-nesting letters `U_X ⊗ a•` / `a` of the first
crossing and `a•` / `U_X ⊗ a` of the second; the inner pair `a ⊙ a•` cancels by the unit of `a`, the crossings by
`blockSylPair`, the outer pair `(U_X ⊗ a•) ⊙ (U_X ⊗ a)` by the tensorator, the counit of `a` and the unit constraint of `⊗`. -/
noncomputable def blockSylPairNest (X W₁ W₂ T : B) :
    ((((𝟙 X ⊗ₘ assocInv W₁ W₂ T) ≫ assocInv X (W₁ ⊗ W₂) T) ≫ (braid X (W₁ ⊗ W₂) ⊗ₘ 𝟙 T)) ≫
        (assoc (W₁ ⊗ W₂) X T ≫ assoc W₁ W₂ (X ⊗ T))) ≫
      (((assocInv W₁ W₂ (X ⊗ T) ≫ assocInv (W₁ ⊗ W₂) X T) ≫ (braid (W₁ ⊗ W₂) X ⊗ₘ 𝟙 T)) ≫
        (assoc X (W₁ ⊗ W₂) T ≫ (𝟙 X ⊗ₘ assoc W₁ W₂ T))) ≅
    𝟙 (X ⊗ (W₁ ⊗ (W₂ ⊗ T))) :=
  (Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv W₁ W₂ T) ≫
        ((assocInv X (W₁ ⊗ W₂) T ≫ (braid X (W₁ ⊗ W₂) ⊗ₘ 𝟙 T)) ≫ assoc (W₁ ⊗ W₂) X T))
      (whiskerRightIso (assocUnit W₁ W₂ (X ⊗ T)).symm
        (((assocInv (W₁ ⊗ W₂) X T ≫ (braid (W₁ ⊗ W₂) X ⊗ₘ 𝟙 T)) ≫ assoc X (W₁ ⊗ W₂) T) ≫
          (𝟙 X ⊗ₘ assoc W₁ W₂ T))) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ assocInv W₁ W₂ T)
      (whiskerRightIso (blockSylPair X (W₁ ⊗ W₂) T) (𝟙 X ⊗ₘ assoc W₁ W₂ T)) ≪⊗≫
    tlComp₂₁ X (assocCounit W₁ W₂ T)) ≪≫ (tensorFun B).mapId (X, W₁ ⊗ (W₂ ⊗ T))

end BraidedMonoidalBicategory
end Cattrace
