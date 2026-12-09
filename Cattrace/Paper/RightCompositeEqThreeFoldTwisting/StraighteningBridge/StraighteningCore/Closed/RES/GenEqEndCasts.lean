import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEqErase
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core2

/-!
# (GEN_eq) step (C), the END whole cell: two named `IsCast` facts about landed cells, and the END cast

Node `lem_rcg_gen_eq_landed`, maintainer's ruling 2026-11-17 22:0xZ (stop-rule case 1 → the two facts as named side lemmas, RES's count 2 of
≤ ≈29, written MECHANICALLY with the cast kit's `kit_closure` in the shape of the Core2 facts; G4 reviews as the cells' author).

* `isCast_pentRFrameBOpen`: `pentRFrameBOpen Z : (pentRFrameB).obj Z ≅ pentRnBWord0 Z` is `eqToIso (pentRFrameB_obj) ≪⊗≫ Iso.refl _`
  (CompareThreeShadowsPentagonRightBraid.lean l. 44) — a cast (`eqToIso`, the coherence iso of `≪⊗≫`, `Iso.refl`).
* `isCast_pentREB`: `pentREB : (pentRFrameB).obj (𝟙 X) ≅ pentRB4` (CompareThreeShadowsPentagonRightWords.lean l. 115) is
  `whiskerLeftIso (pentRB3left) (whiskerRightIso (whiskerLeftIso (assocInv …) (whiskerRightIso ((tensorFun B).mapId (X, X)) (assoc …)) ≪⊗≫
  assocCounit A d.dual (A ⊗ d.dual)) (pentRB3right)) ≪⊗≫ Iso.refl _` — whiskers of casts (`isCast_mapId` = the unit constraint, SP 2.26 (3);
  `isCast_assocCounit`), the coherence isos of `≪⊗≫`, `Iso.refl`.

`rcgWhole_end` is then bookkeeping (`IsCastIso.eq_eqToIso`, `IsCast.eq_eqToHom`, `eqToHom_trans`): the landed closing
`(pentRFrameBOpen (𝟙 X))⁻¹ ≫ pentREB : pentRnBWord0 (𝟙 X) ⟶ pentRB4` is the slot erasure of `pentRnBWord0` (`GenEqErase.lean`), the
hypothesis `hEnd` of `GenEqHead.lean`. Both 1-cell words: `(pentRFrameB).obj (𝟙 X)` (the `B'`-frame at the unit slot) and `pentRnBWord0 (𝟙 X)`
(`Cc, E8, Z, M, Eb, N, G2a, G2b, G1, E6, Ey, Ed, P, C2, Ca`), target `pentRB4 = GENWord64`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory RcrRES

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- the frame opened: `pentRFrameBOpen Z = eqToIso (pentRFrameB_obj d M N P Z) ≪⊗≫ Iso.refl _` is a cast (CAST_WHOLE). Engine kinds: frame open. -/
theorem isCast_pentRFrameBOpen (d : TwoDualizableData A) (M N P : A ⟶ A) (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) :
    IsCastIso (pentRFrameBOpen d M N P Z) := by
  unfold pentRFrameBOpen
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso]
  kit_closure

/-- the frame closed at the unit slot: `pentREB` (the unit constraint `(tensorFun B).mapId`, the counit of the associator, whiskered and
coherence-composed) is a cast (CAST_WHOLE). Engine kinds: frame close. -/
theorem isCast_pentREB (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (pentREB d M N P) := by
  unfold pentREB
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.left_iso]
  kit_closure

/-- **END**: the landed closing `(pentRFrameBOpen (𝟙 X))⁻¹ ≫ pentREB` is the slot erasure of `pentRnBWord0` (the hypothesis `hEnd` of
`GenEqHead.lean`): the two casts composed. -/
theorem rcgWhole_end (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRFrameBOpen d M N P (𝟙 (A ⊗ d.dual))).inv ≫ (pentREB d M N P).hom = eqToHom (rcgEraseB0 d M N P) := by
  rw [IsCastIso.eq_eqToIso (isCast_pentRFrameBOpen d M N P (𝟙 (A ⊗ d.dual))) (isCast_pentRFrameBOpen d M N P (𝟙 (A ⊗ d.dual))).choose,
    IsCast.eq_eqToHom (isCast_pentREB d M N P), eqToIso.inv, eqToHom_trans]

end TwoDualizableData

end Cattrace
