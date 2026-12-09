import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SplitGenericCellsFlat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.LowerCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# The box-moving cells of `kappaBot` at the composite box, decomposed (S2 of `lem_three_block_openings_sort_bot`)

(G4 hand SB.) `kappaBot = kappaLower dR dS M G` moves the composite box `G = N ⊙ (T_P ⊙ Q)` through the closing word of `S` at once,
by `k9 dR G`, `k10 dR dS G`, `k11 dR dS G`, `k12 dR dS G` (`ShadowRearrangement`). The sorting needs these cells at the seven FACTORS
of `G`: `k9_at_box` … `k12_at_box` write each as the splitting of `G ⊗ 1` along the pair word `pairWord dP N Q` (`SplitGenericCellsFlat`),
the seven generic cells at the factors pasted (`BoxMoveGenericCellsFlat.k*FlatB`, here `k*FlatPair`), and the merging on the other side
— the rfl bridges `k*_eq_k*Gen` (`LowerCellsComp`) and `k*Gen_eval_hom` (`BoxMoveGenericCellsFlat`), with every boundary written out
(`triFiveRR`, `triFiveRRR`, `splitPairRR`, `splitPairRRR`, `k*FlatPair`), for the reason given in `SplitGenericCellsFlat`. `k13_at_box`
does the same for the join k13 = `unitBlockMerge (G ⊗ U_{S'}) (M ⊗ U_{R'})`: the join at `N` (the cell of bc's `boxMoveN`) with the rest
of `G` carried along, by the naturality of the join in its first block (`TensoratorCellsNatural.unitBlockMerge_natural_left`) and
`UnitBlockMergeComp.unitBlockMerge_comp_left`.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The five factors of the closing word of `Y` carried as `(− ⊗ 𝟙 V) ⊗ 𝟙 W`. -/
abbrev triFiveRR (V W : B) {Y : B} (dY : ShadowDatum .lower Y) : (Y ⊗ V) ⊗ W ⟶ (Y ⊗ V) ⊗ W :=
  ((lunitInv Y ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ (((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ ((assoc Y dY.dual Y ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫
    (((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ ((runit Y ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W)

/-- The five factors carried as `((− ⊗ 𝟙 A') ⊗ 𝟙 A) ⊗ 𝟙 W`. -/
abbrev triFiveRRR (A' A W : B) {Y : B} (dY : ShadowDatum .lower Y) : ((Y ⊗ A') ⊗ A) ⊗ W ⟶ ((Y ⊗ A') ⊗ A) ⊗ W :=
  (((lunitInv Y ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫
    (((assoc Y dY.dual Y ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ ((((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫
    (((runit Y ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)

/-- `splitRR` at the pair word, boundary written out. -/
abbrev splitPairRR (V W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (((M ≫ (dY.T ≫ N)) ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≅ ((M ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ (triFiveRR V W dY ≫ ((N ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W)) :=
  splitRR V W (pairWord dY M N)

/-- `splitRRR` at the pair word, boundary written out. -/
abbrev splitPairRRR (A' A W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((((M ≫ (dY.T ≫ N)) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≅
      (((M ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (triFiveRRR A' A W dY ≫ (((N ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W)) :=
  splitRRR A' A W (pairWord dY M N)

/-- `k9FlatB` at the pair word: the seven cells `k9Gen` at the factors, pasted; boundary written out. -/
abbrev k9FlatPair (W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (((M ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W) ≫ (triFiveRR (unitObj B) W dY ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 W))) ≫ (runit Z ⊗ₘ 𝟙 W) ≅
      (runit X ⊗ₘ 𝟙 W) ≫ ((M ⊗ₘ 𝟙 W) ≫ (triFive W dY ≫ (N ⊗ₘ 𝟙 W))) :=
  k9FlatB W (pairWord dY M N)

abbrev k10FlatPair {V V' : B} (E : V ⟶ V') (W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (((M ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ (triFiveRR V W dY ≫ ((N ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W))) ≫ ((𝟙 Z ⊗ₘ E) ⊗ₘ 𝟙 W) ≅
      ((𝟙 X ⊗ₘ E) ⊗ₘ 𝟙 W) ≫ (((M ⊗ₘ 𝟙 V') ⊗ₘ 𝟙 W) ≫ (triFiveRR V' W dY ≫ ((N ⊗ₘ 𝟙 V') ⊗ₘ 𝟙 W))) :=
  k10FlatB E (pairWord dY M N) W

abbrev k11FlatPair (A' A W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((((M ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (triFiveRRR A' A W dY ≫ (((N ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W))) ≫ (assoc Z A' A ⊗ₘ 𝟙 W) ≅
      (assoc X A' A ⊗ₘ 𝟙 W) ≫ (((M ⊗ₘ 𝟙 (A' ⊗ A)) ⊗ₘ 𝟙 W) ≫ (triFiveRR (A' ⊗ A) W dY ≫ ((N ⊗ₘ 𝟙 (A' ⊗ A)) ⊗ₘ 𝟙 W))) :=
  k11FlatB A' A (pairWord dY M N) W

abbrev k12FlatPair (A' A W : B) {X Y Z : B} (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    (((M ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 (A ⊗ W)) ≫ (triFiveRR A' (A ⊗ W) dY ≫ ((N ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 (A ⊗ W)))) ≫ assocInv (Z ⊗ A') A W ≅
      assocInv (X ⊗ A') A W ≫ ((((M ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ (triFiveRRR A' A W dY ≫ (((N ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W))) :=
  k12FlatB A' A (pairWord dY M N) W

variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- S2 (k9): `k9 dR G` at the composite box `G = N ⊙ (T_P ⊙ Q)` is the seven `k9Gen` at the factors of `G`, between the splittings. -/
theorem k9_at_box :
    (k9 dR (N ≫ (dP.T ≫ Q))).hom =
      (runit S ⊗ₘ 𝟙 dR.dual) ◁ (splitPairW dR.dual dP N Q).hom ≫ (k9FlatPair dR.dual dP N Q).inv ≫
        (splitPairRR (unitObj B) dR.dual dP N Q).inv ▷ (runit R ⊗ₘ 𝟙 dR.dual) := by
  rw [k9_eq_k9Gen]
  exact k9Gen_eval_hom (pairWord dP N Q) dR.dual

theorem k10_at_box :
    (k10 dR dS (N ≫ (dP.T ≫ Q))).hom =
      ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (splitPairRR (unitObj B) dR.dual dP N Q).hom ≫
        (k10FlatPair dS.ev dR.dual dP N Q).inv ≫
        (splitPairRR (dS.dual ⊗ S) dR.dual dP N Q).inv ▷ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) := by
  rw [k10_eq_k10Gen]
  exact k10Gen_eval_hom dS.ev (pairWord dP N Q) dR.dual

theorem k11_at_box :
    (k11 dR dS (N ≫ (dP.T ≫ Q))).hom =
      (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (splitPairRR (dS.dual ⊗ S) dR.dual dP N Q).hom ≫
        (k11FlatPair dS.dual S dR.dual dP N Q).inv ≫
        (splitPairRRR dS.dual S dR.dual dP N Q).inv ▷ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) := by
  rw [k11_eq_k11Gen]
  exact k11Gen_eval_hom dS.dual S (pairWord dP N Q) dR.dual

theorem k12_at_box :
    (k12 dR dS (N ≫ (dP.T ≫ Q))).hom =
      assocInv (S ⊗ dS.dual) S dR.dual ◁ (splitPairRRR dS.dual S dR.dual dP N Q).hom ≫
        (k12FlatPair dS.dual S dR.dual dP N Q).inv ≫
        (splitPairRR dS.dual (S ⊗ dR.dual) dP N Q).inv ▷ assocInv (R ⊗ dS.dual) S dR.dual := by
  rw [k12_eq_k12Gen]
  exact k12Gen_eval_hom dS.dual S (pairWord dP N Q) dR.dual

/-- S2 (k13): the join `unitBlockMerge (G ⊗ U_{S'}) (M ⊗ U_{R'})` at the composite box `G = N ⊙ (T_P ⊙ Q)` is the join at `N`
(bc's `boxMoveN` cell) with the rest of `G` carried along: the tensorator splitting `G ⊗ U_{S'}` at `N`, the naturality of the join
in its first block (`unitBlockMerge_natural_left`), `unitBlockMerge_comp_left`. -/
theorem k13_at_box :
    (unitBlockMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom =
      (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁
          (tensorFun B).map₂ ((tensorRightComp N (dP.T ≫ Q) dS.dual).inv ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual)) : (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ 𝟙 (S ⊗ dR.dual)) ⟶ (((N ⊗ₘ 𝟙 dS.dual) ≫ ((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual)) ×ₘ 𝟙 (S ⊗ dR.dual))) ≫
        (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁
          (tensorRightComp (N ⊗ₘ 𝟙 dS.dual) ((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual) (S ⊗ dR.dual)).inv ≫
        (α_ _ _ _).inv ≫
        (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ (((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        (compTensorRightId (M ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dS.dual) ((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual)).hom ≫
        (tensorFun B).map₂ ((tensorRightComp N (dP.T ≫ Q) dS.dual).hom ×ₘ 𝟙 (M ⊗ₘ 𝟙 dR.dual) : (((N ⊗ₘ 𝟙 dS.dual) ≫ ((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual)) ×ₘ (M ⊗ₘ 𝟙 dR.dual)) ⟶ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ (M ⊗ₘ 𝟙 dR.dual))) := by
  have h := unitBlockMerge_natural_left (tensorRightComp N (dP.T ≫ Q) dS.dual).inv (M ⊗ₘ 𝟙 dR.dual)
  rw [unitBlockMerge_comp_left] at h
  have hinv : (tensorFun B).map₂ ((tensorRightComp N (dP.T ≫ Q) dS.dual).inv ×ₘ 𝟙 (M ⊗ₘ 𝟙 dR.dual) : (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ (M ⊗ₘ 𝟙 dR.dual)) ⟶ (((N ⊗ₘ 𝟙 dS.dual) ≫ ((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual)) ×ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
      (tensorFun B).map₂ ((tensorRightComp N (dP.T ≫ Q) dS.dual).hom ×ₘ 𝟙 (M ⊗ₘ 𝟙 dR.dual) : (((N ⊗ₘ 𝟙 dS.dual) ≫ ((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual)) ×ₘ (M ⊗ₘ 𝟙 dR.dual)) ⟶ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ (M ⊗ₘ 𝟙 dR.dual))) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp]
    have e : ((tensorRightComp N (dP.T ≫ Q) dS.dual).inv ×ₘ 𝟙 (M ⊗ₘ 𝟙 dR.dual) : (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ (M ⊗ₘ 𝟙 dR.dual)) ⟶ (((N ⊗ₘ 𝟙 dS.dual) ≫ ((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual)) ×ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ ((tensorRightComp N (dP.T ≫ Q) dS.dual).hom ×ₘ 𝟙 (M ⊗ₘ 𝟙 dR.dual) : (((N ⊗ₘ 𝟙 dS.dual) ≫ ((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual)) ×ₘ (M ⊗ₘ 𝟙 dR.dual)) ⟶ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ (M ⊗ₘ 𝟙 dR.dual))) = 𝟙 _ := Prod.ext (by simp) (by simp)
    rw [e, PrelaxFunctor.map₂_id]
  calc (unitBlockMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom
      = (unitBlockMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ≫
          (tensorFun B).map₂ ((tensorRightComp N (dP.T ≫ Q) dS.dual).inv ×ₘ 𝟙 (M ⊗ₘ 𝟙 dR.dual) : (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ (M ⊗ₘ 𝟙 dR.dual)) ⟶ (((N ⊗ₘ 𝟙 dS.dual) ≫ ((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual)) ×ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
          (tensorFun B).map₂ ((tensorRightComp N (dP.T ≫ Q) dS.dual).hom ×ₘ 𝟙 (M ⊗ₘ 𝟙 dR.dual) : (((N ⊗ₘ 𝟙 dS.dual) ≫ ((dP.T ≫ Q) ⊗ₘ 𝟙 dS.dual)) ×ₘ (M ⊗ₘ 𝟙 dR.dual)) ⟶ (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ×ₘ (M ⊗ₘ 𝟙 dR.dual))) := by
        rw [hinv, Category.comp_id]
    _ = _ := by
        rw [← reassoc_of% h]

end Cattrace.ShadowDatum
