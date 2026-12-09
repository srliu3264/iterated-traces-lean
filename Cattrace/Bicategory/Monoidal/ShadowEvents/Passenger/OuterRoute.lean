import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells

/-!
# The route of the OUTER sink passenger through the box-moving cells of `κ`

Twelve cells and five theorems, proved, no `sorry`; typed over and bound to `SymmetricMonoidalBicategoryWeak` (typed and proved by
SHEAF G4 hand PK, 2026-12-02). Two data `dR : ShadowEvents R`, `dS : ShadowEvents S`, two boxes `M : R ⟶ S`, `N : S ⟶ R`, a passenger `z : R ⟶ R`.

For the proposition `KappaPassOuterSnk dR dS M N z` (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst`): the passenger `z` sits in
the sink
`(U_{R'} ⊗ z) ⊙ E'_R` of the first datum (`R'` its dual `dR.dual`, `E'_R` its sink `dR.ev`) and joins the box `N`. (k9)–(k14) are the
cells 9 to 14 of `κ` (`kappaLower`); (k9)–(k13) move the box. Before the cell (k14) the word of `κ` ends with `b_{R,R'} ⊙ E'_R`, and the
passenger reaches the box letter by crossing

* the braiding: `kpoCross₉` (the pseudonaturality square of `b` at `(z, U_{R'})`, `braidNat`);
* then one more letter after each of the cells (k9)–(k12), by that cell's generic form at `z`: `R_R ⊗ U` by `k9Gen`,
  `(U_R ⊗ E'_S) ⊗ U` by `k10Gen`, `a_{R,S',S} ⊗ U` by `k11Gen`, `a•_{R⊗S',S,R'}` by `k12Gen`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells`): `kpoCross₁₀`, …, `kpoCross₁₃`, each `Passenger.passCross`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore`) of the one before; `kpoTail₁₄` is the route of the passenger in the word before
  (k14), in the
  bracketing of that word.

The MERGES `kpoMerge₉`, …, `kpoMerge₁₄` join the passenger letter to the box letter of the word before the cell (k9), …, (k14): the
tensorators of the box slot; `kpoMerge₁₄` is the merge in front of the tail. The composition lemmas `k9_pass_comp`, …,
`k12_pass_comp`, `k13_pass_comp` say that the cell at the composite box `N ≫ z` is the merge inverted, the cell at `N`, the generic
cell at `z` and the next merge: each is a landed composition lemma — `k9Gen_comp`, `k10Gen_comp`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells`), `k11Gen_comp`, `k12Gen_comp`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsComp`),
`unitBlockMerge_comp_left` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitBlockMergeComp`) with `unitBlockMerge_natural_left`
(`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`) — re-bracketed into one shape, the one the passenger squares of these cells
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.OuterMoves`) take.

**Source.** No document states it; one of the passenger squares of the direct route for the weak big square.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (z : R ⟶ R)

/-! ### The crossings -/

/-- The passenger leaves the sink through the braiding: `b_{R,R'} ⊙ ((U ⊗ z) ⊙ E') ≅ (z ⊗ U) ⊙ (b_{R,R'} ⊙ E')`. -/
def kpoCross₉ :
    braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev) ≅ (z ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev) :=
  (α_ (braid R dR.dual) (𝟙 dR.dual ⊗ₘ z) dR.ev).symm ≪≫
    whiskerRightIso (braidNat z (𝟙 dR.dual)).symm dR.ev ≪≫ α_ (z ⊗ₘ 𝟙 dR.dual) (braid R dR.dual) dR.ev

/-- … and crosses `(R_R ⊗ U)` by `k9Gen z`. -/
def kpoCross₁₀ :
    (runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) ≅
      ((z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) :=
  Passenger.passCross (runit R ⊗ₘ 𝟙 dR.dual) (k9Gen z dR.dual) (kpoCross₉ dR z)

/-- … and crosses `((U_R ⊗ E'_S) ⊗ U)` by `k10Gen E'_S z`. -/
def kpoCross₁₁ :
    ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))) ≅
      ((z ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫
        (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) :=
  Passenger.passCross ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (k10Gen dS.ev z dR.dual) (kpoCross₁₀ dR z)

/-- … and crosses `(a_{R,S',S} ⊗ U)` by `k11Gen S' S z`. -/
def kpoCross₁₂ :
    (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
        (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)))) ≅
      (((z ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
        ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)))) :=
  Passenger.passCross (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) (k11Gen dS.dual S z dR.dual) (kpoCross₁₁ dR dS z)

/-- … and crosses `a•_{R⊗S',S,R'}` by `k12Gen S' S z`: the route of the passenger in the word before (k13) and (k14). -/
def kpoCross₁₃ :
    assocInv (R ⊗ dS.dual) S dR.dual ≫
        ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev))))) ≅
      ((z ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        (assocInv (R ⊗ dS.dual) S dR.dual ≫
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
            (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))))) :=
  Passenger.passCross (assocInv (R ⊗ dS.dual) S dR.dual) (k12Gen dS.dual S z dR.dual) (kpoCross₁₂ dR dS z)

/-! ### The merges -/

variable (M : R ⟶ S) (N : S ⟶ R)

/-- The passenger letter joins the box letter `(N ⊗ U_{R'})` (the words before (k9)). -/
def kpoMerge₉ : (N ⊗ₘ 𝟙 dR.dual) ≫ (z ⊗ₘ 𝟙 dR.dual) ≅ (N ≫ z) ⊗ₘ 𝟙 dR.dual :=
  tensorRightComp N z dR.dual

/-- The passenger letter joins the box letter `((N ⊗ U_I) ⊗ U_{R'})` (the word before (k10)). -/
def kpoMerge₁₀ :
    ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫ ((z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≅
      ((N ≫ z) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual :=
  tensorRightComp (N ⊗ₘ 𝟙 (unitObj B)) (z ⊗ₘ 𝟙 (unitObj B)) dR.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (tensorRightComp N z (unitObj B)) (Iso.refl (𝟙 dR.dual)))

/-- The passenger letter joins the box letter `((N ⊗ U_{S'⊗S}) ⊗ U_{R'})` (the word before (k11)). -/
def kpoMerge₁₁ :
    ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((z ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≅
      ((N ≫ z) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual :=
  tensorRightComp (N ⊗ₘ 𝟙 (dS.dual ⊗ S)) (z ⊗ₘ 𝟙 (dS.dual ⊗ S)) dR.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (tensorRightComp N z (dS.dual ⊗ S)) (Iso.refl (𝟙 dR.dual)))

/-- The passenger letter joins the box letter `(((N ⊗ U_{S'}) ⊗ U_S) ⊗ U_{R'})` (the word before (k12)). -/
def kpoMerge₁₂ :
    (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (((z ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≅
      (((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual :=
  tensorRightComp ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ((z ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) dR.dual ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod
        (tensorRightComp (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dS.dual) S ≪≫
          (tensorFun B).map₂Iso (Iso.prod (tensorRightComp N z dS.dual) (Iso.refl (𝟙 S))))
        (Iso.refl (𝟙 dR.dual)))

/-- The passenger letter joins the box letter `((N ⊗ U_{S'}) ⊗ U_{S⊗R'})` (the word before (k13)). -/
def kpoMerge₁₃ :
    ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ ((z ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≅
      ((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual) :=
  tensorRightComp (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dS.dual) (S ⊗ dR.dual) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (tensorRightComp N z dS.dual) (Iso.refl (𝟙 (S ⊗ dR.dual))))

/-- The passenger letter joins the box letter `((N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'}))` of the necklace (the words from (k14) on): the box merge of
`neckPassSnkOut`. -/
def kpoMerge₁₄ :
    ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ ((z ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≅
      ((N ≫ z) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual) :=
  compTensorRightId (M ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dS.dual) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (tensorRightComp N z dS.dual) (Iso.refl (M ⊗ₘ 𝟙 dR.dual)))

/-! ### The landed composition lemmas, in the shape of `Passenger.passCore_move` -/

/-- (k9) at the box with its passenger: `k9Gen_comp`. -/
theorem k9_pass_comp :
    (k9 dR (N ≫ z)).hom =
      (runit S ⊗ₘ 𝟙 dR.dual) ◁ (kpoMerge₉ dR z N).inv ≫ (α_ _ _ _).inv ≫ (k9 dR N).hom ▷ (z ⊗ₘ 𝟙 dR.dual) ≫
        (α_ _ _ _).hom ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ◁ (k9Gen z dR.dual).hom ≫ (α_ _ _ _).inv ≫
        (kpoMerge₁₀ dR z N).hom ▷ (runit R ⊗ₘ 𝟙 dR.dual) := by
  have h := k9Gen_comp N z dR.dual
  simp only [kpoMerge₉, kpoMerge₁₀, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight]
  exact h

/-- (k10) at the box with its passenger: `k10Gen_comp`. -/
theorem k10_pass_comp :
    (k10 dR dS (N ≫ z)).hom =
      ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ◁ (kpoMerge₁₀ dR z N).inv ≫ (α_ _ _ _).inv ≫
        (k10 dR dS N).hom ▷ ((z ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫
        (α_ _ _ _).hom ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ◁ (k10Gen dS.ev z dR.dual).hom ≫ (α_ _ _ _).inv ≫
        (kpoMerge₁₁ dR dS z N).hom ▷ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) := by
  have h := k10Gen_comp dS.ev N z dR.dual
  simp only [kpoMerge₁₀, kpoMerge₁₁, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  exact h

/-- (k11) at the box with its passenger: `k11Gen_comp`. -/
theorem k11_pass_comp :
    (k11 dR dS (N ≫ z)).hom =
      (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁ (kpoMerge₁₁ dR dS z N).inv ≫ (α_ _ _ _).inv ≫
        (k11 dR dS N).hom ▷ ((z ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫
        (α_ _ _ _).hom ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ◁ (k11Gen dS.dual S z dR.dual).hom ≫ (α_ _ _ _).inv ≫
        (kpoMerge₁₂ dR dS z N).hom ▷ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) := by
  have h := k11Gen_comp dS.dual S N z dR.dual
  simp only [kpoMerge₁₁, kpoMerge₁₂, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  exact h

/-- (k12) at the box with its passenger: `k12Gen_comp` (its front split is the inverse of `kpoMerge₁₂`, the two slot tensorators
composed inside `⊗`). -/
theorem k12_pass_comp :
    (k12 dR dS (N ≫ z)).hom =
      assocInv (S ⊗ dS.dual) S dR.dual ◁ (kpoMerge₁₂ dR dS z N).inv ≫ (α_ _ _ _).inv ≫
        (k12 dR dS N).hom ▷ (((z ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
        (α_ _ _ _).hom ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (k12Gen dS.dual S z dR.dual).hom ≫ (α_ _ _ _).inv ≫
        (kpoMerge₁₃ dR dS z N).hom ▷ assocInv (R ⊗ dS.dual) S dR.dual := by
  have h := k12Gen_comp dS.dual S N z dR.dual
  have e : (kpoMerge₁₂ dR dS z N).inv =
      (tensorFun B).map₂ ((tensorFun B).map₂ ((tensorRightComp N z dS.dual).inv ×ₘ 𝟙 (𝟙 S)) ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorFun B).map₂ ((tensorRightComp (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dS.dual) S).inv ×ₘ 𝟙 (𝟙 dR.dual)) ≫
        (tensorRightComp ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ((z ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) dR.dual).inv := by
    simp only [kpoMerge₁₂, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext rfl (by simp)
  rw [e]
  simp only [kpoMerge₁₃, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact h

/-- (k13) at the box with its passenger: `unitBlockMerge_comp_left` at `(N ⊗ U_{S'}) ⊙ (z ⊗ U_{S'})`, carried to the box
`(N ⊙ z) ⊗ U_{S'}` by the naturality of the merge in its first block (`unitBlockMerge_natural_left`). -/
theorem k13_pass_comp :
    (unitBlockMerge ((N ≫ z) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom =
      (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (kpoMerge₁₃ dR dS z N).inv ≫ (α_ _ _ _).inv ≫
        (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷ ((z ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        (kpoMerge₁₄ dR dS z M N).hom := by
  have h1 := unitBlockMerge_comp_left (N ⊗ₘ 𝟙 dS.dual) (z ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)
  have h2 := unitBlockMerge_natural_left (tensorRightComp N z dS.dual).hom (M ⊗ₘ 𝟙 dR.dual)
  have e0 : ((tensorRightComp N z dS.dual).inv ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual)) :
        (((N ≫ z) ⊗ₘ 𝟙 dS.dual) ×ₘ 𝟙 (S ⊗ dR.dual)) ⟶ (((N ⊗ₘ 𝟙 dS.dual) ≫ (z ⊗ₘ 𝟙 dS.dual)) ×ₘ 𝟙 (S ⊗ dR.dual))) ≫
      ((tensorRightComp N z dS.dual).hom ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual))) = 𝟙 _ :=
    Prod.ext (by simp) (by simp)
  have h3 : (unitBlockMerge ((N ≫ z) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom =
      (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁
          (tensorFun B).map₂ ((tensorRightComp N z dS.dual).inv ×ₘ 𝟙 (𝟙 (S ⊗ dR.dual))) ≫
        (unitBlockMerge ((N ⊗ₘ 𝟙 dS.dual) ≫ (z ⊗ₘ 𝟙 dS.dual)) (M ⊗ₘ 𝟙 dR.dual)).hom ≫
        (tensorFun B).map₂ ((tensorRightComp N z dS.dual).hom ×ₘ 𝟙 (M ⊗ₘ 𝟙 dR.dual)) := by
    rw [← h2, ← whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp, e0, PrelaxFunctor.map₂_id, whiskerLeft_id,
      Category.id_comp]
  simp only [kpoMerge₁₃, kpoMerge₁₄, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeft_comp, Category.assoc]
  rw [h3, h1]
  simp only [Category.assoc]

/-- The route of the passenger in the word before (k14), in the bracketing of that word. -/
def kpoTail₁₄ :
    assocInv (R ⊗ dS.dual) S dR.dual ≫
        (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫
          ((𝟙 dR.dual ⊗ₘ z) ≫ dR.ev)) ≅
      ((z ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
        (assocInv (R ⊗ dS.dual) S dR.dual ≫
          (((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual) ≫
            dR.ev)) :=
  Iso.refl _ ≪⊗≫ kpoCross₁₃ dR dS z ≪⊗≫ Iso.refl _

end Cattrace.ShadowEvents
