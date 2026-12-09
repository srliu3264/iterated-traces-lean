import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.StrongTransWhisker
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeTrans

/-!
# S2° per-cell corollaries for the UPPER openings (the cells of `kappaMirror` at a composite box)

For the upper residue twin (`lem_shadow_three_block_openings_agree_upper_weak`, steps S2°; the sorting lemmas
`lem_three_block_openings_sort_top_upper` / `_sort_bot_upper`): the cells of `κ°` (`ShadowRearrangementUpper`) that act on
the box in the slot `1_{R'} ⊗ (−)` are the images under the pseudofunctor `tensorLeft dR.dual` (`TensorWith`) of
pseudonaturality squares — `k2Mirror dR M = (R•_{(M)})` in the slot, `k9Mirror dR N = (L_{(N)})⁻¹` in the slot — i.e. the
pseudonaturality cells of the WHISKERED transformations `(runitEquiv B).inv.postcomp (tensorLeft dR.dual)`,
`(lunitEquiv B).hom.postcomp (tensorLeft dR.dual)` (`Cattrace.Pseudofunctor.StrongTrans.postcomp`, `StrongTransWhisker`).
Step S2° at the composite box `F = M ⊙ (T_S ⊙ N)` (resp. `G`) is then `StrongTrans.naturality_comp` of the whiskered
transformation (`postcomp_naturality_comp`), with the constraints read through `rightUnitSource_mapComp`,
`leftUnitSource_mapComp` (`UnitNatComp`) and `tensorLeft_mapComp_eq` (`TensorWith`); `k8Mirror` is `assocNat` itself, and
its S2° is `assocNat_id_comp_id_hom` (`AssocSlotComp`). Generic in the cell at the second factor: `k2Mirror dR g` makes
sense only for `g : R ⟶ _`, so the cell at the factor `g : Y ⟶ S` is written as the whiskered transformation's cell
`postcompNaturality (runitEquiv B).inv (tensorLeft dR.dual) g` (`k2Mirror_eq_postcompNaturality` identifies the two when
`Y = R`). Over the fully weak class; every cell genuine. Design: lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md v3.3 §3
step 2, §5; UPPER_NOTES.md §1-§3.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory Cattrace.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)

/-- `k2Mirror dR M` (the pseudonaturality 2-cell `R•_{(M)}` in the slot `1_{R'} ⊗ (−)`) is the pseudonaturality cell at
`M` of the transformation `R• = (runitEquiv B).inv : 1 ⟶ (− ⊗ I)` whiskered by the pseudofunctor `tensorLeft dR.dual`
(`Cattrace.Pseudofunctor.StrongTrans.postcompNaturality`; `tensorLeft_mapComp_eq`). -/
theorem k2Mirror_eq_postcompNaturality (M : R ⟶ S) :
    k2Mirror dR M = postcompNaturality (runitEquiv B).inv (tensorLeft dR.dual) M := by
  ext
  simp only [k2Mirror, postcompNaturality, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, tensorLeft_mapComp_eq, Iso.symm_inv, tensorLeft_map₂]
  rfl

/-- `k9Mirror dR N` (`L_{(N)}⁻¹` in the slot) is the inverse of the pseudonaturality cell at `N` of `L = (lunitEquiv B).hom :
(I ⊗ −) ⟶ 1` whiskered by `tensorLeft dR.dual`. -/
theorem k9Mirror_symm_eq_postcompNaturality (N : S ⟶ R) :
    (k9Mirror dR N).symm = postcompNaturality (lunitEquiv B).hom (tensorLeft dR.dual) N := by
  ext
  simp only [k9Mirror, postcompNaturality, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_inv, Iso.refl_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, tensorLeft_mapComp_eq, tensorLeft_map₂,
    Iso.symm_symm_eq, Category.assoc]
  rfl

/-- `(k9Mirror dR N).inv` is the hom of the whiskered `L`'s cell at `N`. -/
theorem k9Mirror_inv_eq (N : S ⟶ R) :
    (k9Mirror dR N).inv = (postcompNaturality (lunitEquiv B).hom (tensorLeft dR.dual) N).hom := by
  rw [← Iso.symm_hom, k9Mirror_symm_eq_postcompNaturality]

/-- S2° for `k2Mirror` at a composite box `f ≫ g` (the (a) side's `κ°_{R,P}(F, Q)` at `F = M ⊙ (T_S ⊙ N)`): the cell at
`f ≫ g`, followed by the constraint of the target `(− ⊗ I)` in the slot, is the pasting of the cells at `g` and at `f`
with the tensorator `tensorLeftComp dR.dual f g` in front — `StrongTrans.naturality_comp` of the whiskered `R•`
(`postcomp_naturality_comp`), the constraints of `1` (identity) and of `− ⊗ I` (`rightUnitSource_mapComp`:
`tensorRightComp f g I`) read through `tensorLeft dR.dual` (`tensorLeft_mapComp_eq`). The cell at `g : Y ⟶ S` is the
whiskered transformation's cell (= `k2Mirror` when `Y = R`). -/
theorem k2Mirror_comp_hom {Y : B} (f : R ⟶ Y) (g : Y ⟶ S) :
    (k2Mirror dR (f ≫ g)).hom ≫
        (𝟙 dR.dual ⊗ₘ runitInv R) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp f g (unitObj B)).inv) ≫
          (tensorLeftComp dR.dual (f ⊗ₘ 𝟙 (unitObj B)) (g ⊗ₘ 𝟙 (unitObj B))).inv) =
      (tensorLeftComp dR.dual f g).inv ▷ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (α_ _ _ _).hom ≫
        (𝟙 dR.dual ⊗ₘ f) ◁ (postcompNaturality (runitEquiv B).inv (tensorLeft dR.dual) g).hom ≫ (α_ _ _ _).inv ≫
        (k2Mirror dR f).hom ▷ (𝟙 dR.dual ⊗ₘ (g ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom := by
  rw [k2Mirror_eq_postcompNaturality, k2Mirror_eq_postcompNaturality]
  have h := postcomp_naturality_comp (runitEquiv B).inv (tensorLeft dR.dual) f g
  simp only [postcompNaturality, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, tensorLeft_mapComp_eq,
    Iso.symm_inv, rightUnitSource_mapComp, Pseudofunctor.id_mapComp, Iso.refl_hom, tensorLeft_map₂]
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv, rightUnitSource_mapComp, Pseudofunctor.id_mapComp,
    Iso.refl_hom, tensorLeft_map₂] at h
  erw [PrelaxFunctor.map₂_id, Category.id_comp] at h
  exact h

/-- S2° for `k9Mirror` at a composite box `f ≫ g` (the (b) side's `κ°_{R,S}(M, G)` at `G = N ⊙ (T_P ⊙ Q)`), in the `.inv`
form (`k9Mirror` is the inverse of the whiskered `L`'s cell): `StrongTrans.naturality_comp` of the whiskered `L`, the
constraint of `I ⊗ −` (`leftUnitSource_mapComp`: `tensorLeftComp I f g`) read through `tensorLeft dR.dual`. Here the cell at
the SECOND factor `g : Y ⟶ R` is `k9Mirror dR g` (its target is `dR`'s object) and the cell at `f : S ⟶ Y` is the whiskered
transformation's cell. -/
theorem k9Mirror_comp_inv {Y : B} (f : S ⟶ Y) (g : Y ⟶ R) :
    (k9Mirror dR (f ≫ g)).inv ≫ (𝟙 dR.dual ⊗ₘ lunit S) ◁ (tensorLeftComp dR.dual f g).inv =
      ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp (unitObj B) f g).inv) ≫
          (tensorLeftComp dR.dual (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g)).inv) ▷ (𝟙 dR.dual ⊗ₘ lunit R) ≫
        (α_ _ _ _).hom ≫
        (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ f)) ◁ (k9Mirror dR g).inv ≫ (α_ _ _ _).inv ≫
        (postcompNaturality (lunitEquiv B).hom (tensorLeft dR.dual) f).hom ▷ (𝟙 dR.dual ⊗ₘ g) ≫ (α_ _ _ _).hom := by
  rw [k9Mirror_inv_eq, k9Mirror_inv_eq]
  have h := postcomp_naturality_comp (lunitEquiv B).hom (tensorLeft dR.dual) f g
  simp only [postcompNaturality, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, tensorLeft_mapComp_eq,
    Iso.symm_inv, leftUnitSource_mapComp, Pseudofunctor.id_mapComp, Iso.refl_hom, tensorLeft_map₂]
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv, leftUnitSource_mapComp, Pseudofunctor.id_mapComp,
    Iso.refl_hom, tensorLeft_map₂] at h
  erw [PrelaxFunctor.map₂_id, Category.id_comp] at h
  exact h

/-- S2° for `k8Mirror` at a composite box `f ≫ g` (`k8Mirror dR dS M = (assocNat (𝟙 R') M (𝟙 (S' ⊗ S)))⁻¹`): the
`.inv` of the cell at `f ≫ g` is `assocNat_id_comp_id_hom` (`AssocSlotComp`); both factors' cells are the bare
`assocNat (𝟙 R') f (𝟙 (S' ⊗ S))`, `assocNat (𝟙 R') g (𝟙 (S' ⊗ S))` (`k8Mirror dR dS` fixes both endpoints `R`, `S`, so neither
factor's cell is a `k8Mirror`). -/
theorem k8Mirror_comp_inv {Y : B} (f : R ⟶ Y) (g : Y ⟶ S) :
    (k8Mirror dR dS (f ≫ g)).inv =
      ((tensorFun B).map₂ ((tensorLeftComp dR.dual f g).inv ×ₘ 𝟙 (𝟙 (dS.dual ⊗ S))) ≫
          (tensorRightComp (𝟙 dR.dual ⊗ₘ f) (𝟙 dR.dual ⊗ₘ g) (dS.dual ⊗ S)).inv) ▷ assoc dR.dual S (dS.dual ⊗ S) ≫
        (α_ _ _ _).hom ≫ ((𝟙 dR.dual ⊗ₘ f) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assocNat (𝟙 dR.dual) g (𝟙 (dS.dual ⊗ S))).hom ≫
        (α_ _ _ _).inv ≫ (assocNat (𝟙 dR.dual) f (𝟙 (dS.dual ⊗ S))).hom ▷ (𝟙 dR.dual ⊗ₘ (g ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
        (α_ _ _ _).hom ≫
        assoc dR.dual R (dS.dual ⊗ S) ◁ ((tensorLeftComp dR.dual (f ⊗ₘ 𝟙 (dS.dual ⊗ S)) (g ⊗ₘ 𝟙 (dS.dual ⊗ S))).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorRightComp f g (dS.dual ⊗ S)).hom)) := by
  simp only [k8Mirror, Iso.symm_inv]
  exact assocNat_id_comp_id_hom f g

/-- `k10Mirror dR dS N` (`blockInterchange dS.ev N` in the slot, inverted) is the inverse of the pseudonaturality cell at `N` of
`blockInterchangeTrans dS.ev : (S ⊗ S') ⊗ − ⟶ I ⊗ −` whiskered by `tensorLeft dR.dual`. -/
theorem k10Mirror_symm_eq_postcompNaturality (N : S ⟶ R) :
    (k10Mirror dR dS N).symm = postcompNaturality (blockInterchangeTrans dS.ev) (tensorLeft dR.dual) N := by
  ext
  show (k10Mirror dR dS N).inv =
    ((tensorLeft dR.dual).mapComp (𝟙 (S ⊗ dS.dual) ⊗ₘ N) (dS.ev ⊗ₘ 𝟙 R)).inv ≫
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (blockInterchange dS.ev N).hom) ≫
        ((tensorLeft dR.dual).mapComp (dS.ev ⊗ₘ 𝟙 S) (𝟙 (unitObj B) ⊗ₘ N)).hom
  rw [tensorLeft_mapComp_eq, tensorLeft_mapComp_eq, Iso.symm_inv, Iso.symm_hom]
  simp only [k10Mirror, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Iso.symm_symm_eq, Category.assoc]
  rfl

/-- `(k10Mirror dR dS N).inv` is the hom of the whiskered interchange transformation's cell at `N`. -/
theorem k10Mirror_inv_eq (N : S ⟶ R) :
    (k10Mirror dR dS N).inv = (postcompNaturality (blockInterchangeTrans dS.ev) (tensorLeft dR.dual) N).hom := by
  rw [← Iso.symm_hom, k10Mirror_symm_eq_postcompNaturality]

/-- S2° for `k10Mirror` at a composite box `f ≫ g` (the (b) side's `κ°_{R,S}(M, G)` at `G`), in the `.inv` form:
`StrongTrans.naturality_comp` of the whiskered `blockInterchangeTrans dS.ev`, the constraints of `(S ⊗ S') ⊗ −` and `I ⊗ −`
(`tensorLeftComp (S ⊗ S') f g`, `tensorLeftComp I f g`) read through `tensorLeft dR.dual`; `k10Mirror dR dS` fixes BOTH endpoints
(`S`, `R`), so both factors' cells are the whiskered transformation's cells (= `k10Mirror` only when the factor runs from `S` to `R`). -/
theorem k10Mirror_comp_inv {Y : B} (f : S ⟶ Y) (g : Y ⟶ R) :
    (k10Mirror dR dS (f ≫ g)).inv ≫
        (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp (unitObj B) f g).inv) ≫
          (tensorLeftComp dR.dual (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g)).inv) =
      ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (tensorLeftComp (S ⊗ dS.dual) f g).inv) ≫
          (tensorLeftComp dR.dual (𝟙 (S ⊗ dS.dual) ⊗ₘ f) (𝟙 (S ⊗ dS.dual) ⊗ₘ g)).inv) ▷ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫
        (α_ _ _ _).hom ≫
        (𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ f)) ◁ (postcompNaturality (blockInterchangeTrans dS.ev) (tensorLeft dR.dual) g).hom ≫
        (α_ _ _ _).inv ≫
        (postcompNaturality (blockInterchangeTrans dS.ev) (tensorLeft dR.dual) f).hom ▷ (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g)) ≫
        (α_ _ _ _).hom := by
  rw [k10Mirror_inv_eq]
  have h : (postcompNaturality (blockInterchangeTrans dS.ev) (tensorLeft dR.dual) (f ≫ g)).hom ≫
      (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ◁
        ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ ((tensorLeft (unitObj B)).mapComp f g).hom) ≫
          ((tensorLeft dR.dual).mapComp (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g)).hom) =
      ((tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ ((tensorLeft (S ⊗ dS.dual)).mapComp f g).hom) ≫
          ((tensorLeft dR.dual).mapComp (𝟙 (S ⊗ dS.dual) ⊗ₘ f) (𝟙 (S ⊗ dS.dual) ⊗ₘ g)).hom) ▷
          (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (α_ _ _ _).hom ≫
        (𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ f)) ◁ (postcompNaturality (blockInterchangeTrans dS.ev) (tensorLeft dR.dual) g).hom ≫
        (α_ _ _ _).inv ≫
        (postcompNaturality (blockInterchangeTrans dS.ev) (tensorLeft dR.dual) f).hom ▷ (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g)) ≫
        (α_ _ _ _).hom :=
    postcomp_naturality_comp (blockInterchangeTrans dS.ev) (tensorLeft dR.dual) f g
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  exact h

/-! ### The generic (data-free in the second factor) forms: the `w`-cells of `ShadowThreeBlockOpeningCellsUpper` -/

/-- `k9Mirror dR N` is the inner-opening cell `w9Mirror dR N` (same text). -/
theorem k9Mirror_eq_w9Mirror (N : S ⟶ R) : k9Mirror dR N = w9Mirror dR N := rfl

/-- `k10Mirror dR dS N` is the inner-opening cell `w10Mirror dR dS N` (same text). -/
theorem k10Mirror_eq_w10Mirror (N : S ⟶ R) : k10Mirror dR dS N = w10Mirror dR dS N := rfl

variable {X Y Z : B} (dX : ShadowDatum .upper X) (dY : ShadowDatum .upper Y)

/-- `(w9Mirror dX N).symm` (`L_{(N)}` in the slot `1_{X'} ⊗ (−)`, any `N : Y ⟶ Z`) is the whiskered `L`'s cell at `N`. -/
theorem w9Mirror_symm_eq_postcompNaturality (N : Y ⟶ Z) :
    (w9Mirror dX N).symm = postcompNaturality (lunitEquiv B).hom (tensorLeft dX.dual) N := by
  ext
  simp only [w9Mirror, postcompNaturality, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_inv, Iso.refl_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, tensorLeft_mapComp_eq, tensorLeft_map₂,
    Iso.symm_symm_eq, Category.assoc]
  rfl

/-- `(w9Mirror dX N).inv` is the hom of the whiskered `L`'s cell at `N`. -/
theorem w9Mirror_inv_eq (N : Y ⟶ Z) :
    (w9Mirror dX N).inv = (postcompNaturality (lunitEquiv B).hom (tensorLeft dX.dual) N).hom := by
  rw [← Iso.symm_hom, w9Mirror_symm_eq_postcompNaturality]

/-- `(w10Mirror dX dY N).inv` (`blockInterchange dY.ev N` in the slot, any `N : Y ⟶ Z`) is the hom of the whiskered
`blockInterchangeTrans dY.ev`'s cell at `N`. -/
theorem w10Mirror_inv_eq (N : Y ⟶ Z) :
    (w10Mirror dX dY N).inv = (postcompNaturality (blockInterchangeTrans dY.ev) (tensorLeft dX.dual) N).hom := by
  show (w10Mirror dX dY N).inv =
    ((tensorLeft dX.dual).mapComp (𝟙 (Y ⊗ dY.dual) ⊗ₘ N) (dY.ev ⊗ₘ 𝟙 Z)).inv ≫
      (tensorFun B).map₂ (𝟙 (𝟙 dX.dual) ×ₘ (blockInterchange dY.ev N).hom) ≫
        ((tensorLeft dX.dual).mapComp (dY.ev ⊗ₘ 𝟙 Y) (𝟙 (unitObj B) ⊗ₘ N)).hom
  rw [tensorLeft_mapComp_eq, tensorLeft_mapComp_eq, Iso.symm_inv, Iso.symm_hom]
  simp only [w10Mirror, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Iso.symm_symm_eq, Category.assoc]
  rfl

/-- S2° for the inner-opening cell `w9Mirror` at a composite `f ≫ g` (generic in all data: both factors' cells are
`w9Mirror`s): `StrongTrans.naturality_comp` of the whiskered `L`, constraints `leftUnitSource_mapComp`, `tensorLeft_mapComp_eq`. -/
theorem w9Mirror_comp_inv {Y₁ : B} (f : Y ⟶ Y₁) (g : Y₁ ⟶ Z) :
    (w9Mirror dX (f ≫ g)).inv ≫ (𝟙 dX.dual ⊗ₘ lunit Y) ◁ (tensorLeftComp dX.dual f g).inv =
      ((tensorFun B).map₂ (𝟙 (𝟙 dX.dual) ×ₘ (tensorLeftComp (unitObj B) f g).inv) ≫
          (tensorLeftComp dX.dual (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g)).inv) ▷ (𝟙 dX.dual ⊗ₘ lunit Z) ≫
        (α_ _ _ _).hom ≫ (𝟙 dX.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ f)) ◁ (w9Mirror dX g).inv ≫ (α_ _ _ _).inv ≫
        (w9Mirror dX f).inv ▷ (𝟙 dX.dual ⊗ₘ g) ≫ (α_ _ _ _).hom := by
  rw [w9Mirror_inv_eq, w9Mirror_inv_eq, w9Mirror_inv_eq]
  have h := postcomp_naturality_comp (lunitEquiv B).hom (tensorLeft dX.dual) f g
  simp only [postcompNaturality, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, tensorLeft_mapComp_eq,
    Iso.symm_inv, leftUnitSource_mapComp, Pseudofunctor.id_mapComp, Iso.refl_hom, tensorLeft_map₂]
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv, leftUnitSource_mapComp, Pseudofunctor.id_mapComp,
    Iso.refl_hom, tensorLeft_map₂] at h
  erw [PrelaxFunctor.map₂_id, Category.id_comp] at h
  exact h

/-- S2° for the inner-opening cell `w10Mirror` at a composite `f ≫ g` (`f` out of `dY`'s object): the first factor's cell
is `w10Mirror dX dY f`, the second factor's (at `g : Y₁ ⟶ Z`, whose source is not `dY`'s object) is the generic whiskered
cell `postcompNaturality (blockInterchangeTrans dY.ev) (tensorLeft dX.dual) g` — `StrongTrans.naturality_comp` of the
whiskered `blockInterchangeTrans dY.ev`. -/
theorem w10Mirror_comp_inv {Y₁ : B} (f : Y ⟶ Y₁) (g : Y₁ ⟶ Z) :
    (w10Mirror dX dY (f ≫ g)).inv ≫
        (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 dX.dual) ×ₘ (tensorLeftComp (unitObj B) f g).inv) ≫
          (tensorLeftComp dX.dual (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g)).inv) =
      ((tensorFun B).map₂ (𝟙 (𝟙 dX.dual) ×ₘ (tensorLeftComp (Y ⊗ dY.dual) f g).inv) ≫
          (tensorLeftComp dX.dual (𝟙 (Y ⊗ dY.dual) ⊗ₘ f) (𝟙 (Y ⊗ dY.dual) ⊗ₘ g)).inv) ▷ (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Z)) ≫
        (α_ _ _ _).hom ≫ (𝟙 dX.dual ⊗ₘ (𝟙 (Y ⊗ dY.dual) ⊗ₘ f)) ◁
          (postcompNaturality (blockInterchangeTrans dY.ev) (tensorLeft dX.dual) g).hom ≫ (α_ _ _ _).inv ≫
        (w10Mirror dX dY f).inv ▷ (𝟙 dX.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g)) ≫ (α_ _ _ _).hom := by
  rw [w10Mirror_inv_eq, w10Mirror_inv_eq]
  have h : (postcompNaturality (blockInterchangeTrans dY.ev) (tensorLeft dX.dual) (f ≫ g)).hom ≫
      (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ◁
        ((tensorFun B).map₂ (𝟙 (𝟙 dX.dual) ×ₘ ((tensorLeft (unitObj B)).mapComp f g).hom) ≫
          ((tensorLeft dX.dual).mapComp (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g)).hom) =
      ((tensorFun B).map₂ (𝟙 (𝟙 dX.dual) ×ₘ ((tensorLeft (Y ⊗ dY.dual)).mapComp f g).hom) ≫
          ((tensorLeft dX.dual).mapComp (𝟙 (Y ⊗ dY.dual) ⊗ₘ f) (𝟙 (Y ⊗ dY.dual) ⊗ₘ g)).hom) ▷
          (𝟙 dX.dual ⊗ₘ (dY.ev ⊗ₘ 𝟙 Z)) ≫ (α_ _ _ _).hom ≫
        (𝟙 dX.dual ⊗ₘ (𝟙 (Y ⊗ dY.dual) ⊗ₘ f)) ◁ (postcompNaturality (blockInterchangeTrans dY.ev) (tensorLeft dX.dual) g).hom ≫
        (α_ _ _ _).inv ≫
        (postcompNaturality (blockInterchangeTrans dY.ev) (tensorLeft dX.dual) f).hom ▷ (𝟙 dX.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ g)) ≫
        (α_ _ _ _).hom :=
    postcomp_naturality_comp (blockInterchangeTrans dY.ev) (tensorLeft dX.dual) f g
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  exact h

end Cattrace.ShadowDatum
