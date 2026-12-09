import Cattrace.Paper.UmbraSquareBWeak.Leaves.PassLoSnkComp
import Cattrace.Paper.UmbraSquareBWeak.Leaves.MidTargetFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorIdLeftComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle

/-!
# The passenger of the lower zigzag at a composite box, and the target frames `MidTargetFrame`

Four theorems, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02).

* `Cattrace.ZigzagBraided.passLoSnk_comp f g c e : Cattrace.ZigzagBraided.PassLoSnkComp f g c e` — the proposition of
  `Cattrace.Paper.UmbraSquareBWeak.Leaves.PassLoSnkComp`, unchanged, for all events `c`, `e` and all boxes `f`, `g`.
* `TwoDualizableData.midTargetFrame d M N P μK : MidTargetFrame d M N P μK`, for every conversion `μK` —
  `midTargetFrame_of_passLoSnkComp` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.MidTargetFrame`) at
  `Cattrace.ZigzagBraided.passLoSnk_comp P (bigSqEvK d).T d.coev d.ev`.
* `passLoSnk_comp_abs` — a formal lemma over an arbitrary bicategory (Mathlib only): the passenger at a composite box, from the composition
  axioms of its three pseudonaturality cells (`hn`, `hb`, `hz`), the tensorator identity `hT` and the texts of the passengers. Three
  interchanges (the cells of `f` against the cells of `g`); the tensorators `τI`, `τY` cancel.
* `zpAssocIdLeft_comp_abs` — a formal lemma over an arbitrary bicategory: the associator cell at a composite next to two identities, with the unit
  constraints, from its composition axiom `haN` and the composition law `hE` of the unit constraint. One interchange.

**The class.** The two statements about the monoidal bicategory bind `SymmetricMonoidalBicategoryWeak`.

**Proof of `passLoSnk_comp`.** The passenger is the paste of three pseudonaturality cells — of `L•` (`lunitInvNaturality`), of the
interchange with the source (`blockInterchange c`), of the associator next to two identities (`zpAssocIdLeft`) — and a tensorator.
`passLoSnk_comp_abs` takes their composition axioms from the landed `lunitInvNat_comp_hom`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp`), `blockInterchange_comp_right`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp`) and `assocNat_id_id_comp`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp2`) with `tensorIdLeft_comp_tensorLeftComp`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorIdLeftComp`) through `zpAssocIdLeft_comp_abs`, and the tensorator identity from the landed
`tensorLeft_map₂_associator_inv` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft`).

**Source.** No document states it; `midTargetFrame` is used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.MuK`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- The passenger at a composite box (any bicategory): from the composition axioms of the three pseudonaturality cells (`hn`, `hb`, `hz`),
the tensorator identity `hT` and the texts of the passengers. Three interchanges (the cells of `f` against the cells of `g`), the
tensorators `τI`, `τY` cancel. -/
theorem passLoSnk_comp_abs {B' : Type u} [Bicategory.{w, v} B'] {x ia y w' xi : B'}
    {f g : x ⟶ x} {Li : x ⟶ ia} {c1 : ia ⟶ y} {a : y ⟶ w'} {e1 e1g e1fg' e1fg : w' ⟶ xi} {R : xi ⟶ x}
    {If Ig Ifg : ia ⟶ ia} {Yf Yg Yfg : y ⟶ y} {Wf Wg Wfg : w' ⟶ w'}
    (nf : f ≫ Li ⟶ Li ≫ If) (ng : g ≫ Li ⟶ Li ≫ Ig) (nfg : (f ≫ g) ≫ Li ⟶ Li ≫ Ifg)
    (bf : If ≫ c1 ⟶ c1 ≫ Yf) (bg : Ig ≫ c1 ⟶ c1 ≫ Yg) (bfg : Ifg ≫ c1 ⟶ c1 ≫ Yfg)
    (zf : Yf ≫ a ⟶ a ≫ Wf) (zg : Yg ≫ a ⟶ a ≫ Wg) (zfg : Yfg ≫ a ⟶ a ≫ Wfg)
    (t_g : Wg ≫ e1 ⟶ e1g) (t_f : Wf ≫ e1g ⟶ e1fg') (t_fg : Wfg ≫ e1 ⟶ e1fg)
    (τI : If ≫ Ig ≅ Ifg) (τY : Yf ≫ Yg ≅ Yfg) (τW : Wf ≫ Wg ⟶ Wfg) (σ : e1fg' ⟶ e1fg)
    (PLfg : (f ≫ g) ≫ (Li ≫ (c1 ≫ (a ≫ (e1 ≫ R)))) ≅ Li ≫ (c1 ≫ (a ≫ (e1fg ≫ R))))
    (PLg : g ≫ (Li ≫ (c1 ≫ (a ≫ (e1 ≫ R)))) ≅ Li ≫ (c1 ≫ (a ≫ (e1g ≫ R))))
    (PLf : f ≫ (Li ≫ (c1 ≫ (a ≫ (e1g ≫ R)))) ≅ Li ≫ (c1 ≫ (a ≫ (e1fg' ≫ R))))
    (ZB : Li ≫ (c1 ≫ (a ≫ (e1fg' ≫ R))) ≅ Li ≫ (c1 ≫ (a ≫ (e1fg ≫ R))))
    (hn : nfg = (α_ f g Li).hom ≫ f ◁ ng ≫ (α_ f Li Ig).inv ≫ nf ▷ Ig ≫ (α_ Li If Ig).hom ≫ Li ◁ τI.hom)
    (hb : bfg = τI.inv ▷ c1 ≫ (α_ If Ig c1).hom ≫ If ◁ bg ≫ (α_ If c1 Yg).inv ≫ bf ▷ Yg ≫ (α_ c1 Yf Yg).hom ≫ c1 ◁ τY.hom)
    (hz : zfg = τY.inv ▷ a ≫ (α_ Yf Yg a).hom ≫ Yf ◁ zg ≫ (α_ Yf a Wg).inv ≫ zf ▷ Wg ≫ (α_ a Wf Wg).hom ≫ a ◁ τW)
    (hT : τW ▷ e1 ≫ t_fg = (α_ Wf Wg e1).hom ≫ Wf ◁ t_g ≫ t_f ≫ σ)
    (hPLfg : PLfg.hom = 𝟙 _ ⊗≫ nfg ▷ (c1 ≫ (a ≫ (e1 ≫ R))) ⊗≫ Li ◁ (bfg ▷ (a ≫ (e1 ≫ R))) ⊗≫
        (Li ≫ c1) ◁ (zfg ▷ (e1 ≫ R)) ⊗≫ (Li ≫ (c1 ≫ a)) ◁ (t_fg ▷ R) ⊗≫ 𝟙 (Li ≫ (c1 ≫ (a ≫ (e1fg ≫ R)))))
    (hPLg : PLg.hom = 𝟙 _ ⊗≫ ng ▷ (c1 ≫ (a ≫ (e1 ≫ R))) ⊗≫ Li ◁ (bg ▷ (a ≫ (e1 ≫ R))) ⊗≫
        (Li ≫ c1) ◁ (zg ▷ (e1 ≫ R)) ⊗≫ (Li ≫ (c1 ≫ a)) ◁ (t_g ▷ R) ⊗≫ 𝟙 (Li ≫ (c1 ≫ (a ≫ (e1g ≫ R)))))
    (hPLf : PLf.hom = 𝟙 _ ⊗≫ nf ▷ (c1 ≫ (a ≫ (e1g ≫ R))) ⊗≫ Li ◁ (bf ▷ (a ≫ (e1g ≫ R))) ⊗≫
        (Li ≫ c1) ◁ (zf ▷ (e1g ≫ R)) ⊗≫ (Li ≫ (c1 ≫ a)) ◁ (t_f ▷ R) ⊗≫ 𝟙 (Li ≫ (c1 ≫ (a ≫ (e1fg' ≫ R)))))
    (hZB : ZB.hom = Li ◁ (c1 ◁ (a ◁ (σ ▷ R)))) :
    PLfg.hom = (α_ f g (Li ≫ (c1 ≫ (a ≫ (e1 ≫ R))))).hom ≫ f ◁ PLg.hom ≫ PLf.hom ≫ ZB.hom := by
  rw [hPLfg, hn, hb, hz, hPLg, hPLf, hZB]
  calc _ = 𝟙 _ ⊗≫ f ◁ (ng ▷ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫ nf ▷ (Ig ≫ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫
          Li ◁ ((τI.hom ≫ τI.inv) ▷ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫ Li ◁ (If ◁ (bg ▷ (a ≫ (e1 ≫ R)))) ⊗≫
          Li ◁ (bf ▷ (Yg ≫ (a ≫ (e1 ≫ R)))) ⊗≫ (Li ≫ c1) ◁ ((τY.hom ≫ τY.inv) ▷ (a ≫ (e1 ≫ R))) ⊗≫
          (Li ≫ c1) ◁ (Yf ◁ (zg ▷ (e1 ≫ R))) ⊗≫ (Li ≫ c1) ◁ (zf ▷ (Wg ≫ (e1 ≫ R))) ⊗≫
          (Li ≫ (c1 ≫ a)) ◁ ((τW ▷ e1 ≫ t_fg) ▷ R) ⊗≫ 𝟙 (Li ≫ (c1 ≫ (a ≫ (e1fg ≫ R)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (ng ▷ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫ nf ▷ (Ig ≫ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫
          Li ◁ (If ◁ (bg ▷ (a ≫ (e1 ≫ R)))) ⊗≫ Li ◁ (bf ▷ (Yg ≫ (a ≫ (e1 ≫ R)))) ⊗≫
          (Li ≫ c1) ◁ (Yf ◁ (zg ▷ (e1 ≫ R))) ⊗≫
          (Li ≫ c1) ◁ (zf ▷ ((Wg ≫ e1) ≫ R) ≫ (a ≫ Wf) ◁ (t_g ▷ R)) ⊗≫
          (Li ≫ (c1 ≫ a)) ◁ (t_f ▷ R) ⊗≫ Li ◁ (c1 ◁ (a ◁ (σ ▷ R))) := by
        rw [Iso.hom_inv_id, Iso.hom_inv_id, hT]
        bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (ng ▷ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫ nf ▷ (Ig ≫ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫
          Li ◁ (If ◁ (bg ▷ (a ≫ (e1 ≫ R)))) ⊗≫ Li ◁ (bf ▷ (Yg ≫ (a ≫ (e1 ≫ R)))) ⊗≫
          (Li ≫ c1) ◁ (Yf ◁ (zg ▷ (e1 ≫ R))) ⊗≫
          (Li ≫ c1) ◁ ((Yf ≫ a) ◁ (t_g ▷ R) ≫ zf ▷ (e1g ≫ R)) ⊗≫
          (Li ≫ (c1 ≫ a)) ◁ (t_f ▷ R) ⊗≫ Li ◁ (c1 ◁ (a ◁ (σ ▷ R))) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ f ◁ (ng ▷ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫ nf ▷ (Ig ≫ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫
          Li ◁ (If ◁ (bg ▷ (a ≫ (e1 ≫ R)))) ⊗≫
          Li ◁ (bf ▷ (Yg ≫ (a ≫ (e1 ≫ R))) ≫
            (c1 ≫ Yf) ◁ (𝟙 (Yg ≫ (a ≫ (e1 ≫ R))) ⊗≫ zg ▷ (e1 ≫ R) ⊗≫ a ◁ (t_g ▷ R) ⊗≫ 𝟙 (a ≫ (e1g ≫ R)))) ⊗≫
          (Li ≫ c1) ◁ (zf ▷ (e1g ≫ R)) ⊗≫
          (Li ≫ (c1 ≫ a)) ◁ (t_f ▷ R) ⊗≫ Li ◁ (c1 ◁ (a ◁ (σ ▷ R))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (ng ▷ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫ nf ▷ (Ig ≫ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫
          Li ◁ (If ◁ (bg ▷ (a ≫ (e1 ≫ R)))) ⊗≫
          Li ◁ ((If ≫ c1) ◁ (𝟙 (Yg ≫ (a ≫ (e1 ≫ R))) ⊗≫ zg ▷ (e1 ≫ R) ⊗≫ a ◁ (t_g ▷ R) ⊗≫ 𝟙 (a ≫ (e1g ≫ R))) ≫
            bf ▷ (a ≫ (e1g ≫ R))) ⊗≫
          (Li ≫ c1) ◁ (zf ▷ (e1g ≫ R)) ⊗≫
          (Li ≫ (c1 ≫ a)) ◁ (t_f ▷ R) ⊗≫ Li ◁ (c1 ◁ (a ◁ (σ ▷ R))) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ f ◁ (ng ▷ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫
          (nf ▷ (Ig ≫ (c1 ≫ (a ≫ (e1 ≫ R)))) ≫
            (Li ≫ If) ◁ (𝟙 (Ig ≫ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫ bg ▷ (a ≫ (e1 ≫ R)) ⊗≫
              c1 ◁ (𝟙 (Yg ≫ (a ≫ (e1 ≫ R))) ⊗≫ zg ▷ (e1 ≫ R) ⊗≫ a ◁ (t_g ▷ R) ⊗≫ 𝟙 (a ≫ (e1g ≫ R))))) ⊗≫
          Li ◁ (bf ▷ (a ≫ (e1g ≫ R))) ⊗≫ (Li ≫ c1) ◁ (zf ▷ (e1g ≫ R)) ⊗≫
          (Li ≫ (c1 ≫ a)) ◁ (t_f ▷ R) ⊗≫ Li ◁ (c1 ◁ (a ◁ (σ ▷ R))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (ng ▷ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫
          ((f ≫ Li) ◁ (𝟙 (Ig ≫ (c1 ≫ (a ≫ (e1 ≫ R)))) ⊗≫ bg ▷ (a ≫ (e1 ≫ R)) ⊗≫
              c1 ◁ (𝟙 (Yg ≫ (a ≫ (e1 ≫ R))) ⊗≫ zg ▷ (e1 ≫ R) ⊗≫ a ◁ (t_g ▷ R) ⊗≫ 𝟙 (a ≫ (e1g ≫ R)))) ≫
            nf ▷ (c1 ≫ (a ≫ (e1g ≫ R)))) ⊗≫
          Li ◁ (bf ▷ (a ≫ (e1g ≫ R))) ⊗≫ (Li ≫ c1) ◁ (zf ▷ (e1g ≫ R)) ⊗≫
          (Li ≫ (c1 ≫ a)) ◁ (t_f ▷ R) ⊗≫ Li ◁ (c1 ◁ (a ◁ (σ ▷ R))) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- `a` at a composite next to two identities, with the unit constraints (any bicategory): from the composition axiom `haN` of the
associator cell and the composition law `hE` of the unit constraint `t`. One interchange. -/
theorem zpAssocIdLeft_comp_abs {B' : Type u} [Bicategory.{w, v} B'] {y w' : B'} {a : y ⟶ w'}
    {Y'f Y'g Y'fg Yf Yg Yfg : y ⟶ y} {Wf Wg Wfg : w' ⟶ w'}
    (tf : Y'f ≅ Yf) (tg : Y'g ≅ Yg) (tfg : Y'fg ≅ Yfg)
    (aNf : Y'f ≫ a ⟶ a ≫ Wf) (aNg : Y'g ≫ a ⟶ a ≫ Wg) (aNfg : Y'fg ≫ a ⟶ a ≫ Wfg)
    (PRE : Y'fg ⟶ Y'f ≫ Y'g) (τY : Yf ≫ Yg ≅ Yfg) (τW : Wf ≫ Wg ⟶ Wfg)
    (hE : tfg.inv ≫ PRE = τY.inv ≫ tf.inv ▷ Yg ≫ Y'f ◁ tg.inv)
    (haN : aNfg = PRE ▷ a ≫ (α_ Y'f Y'g a).hom ≫ Y'f ◁ aNg ≫ (α_ Y'f a Wg).inv ≫ aNf ▷ Wg ≫ (α_ a Wf Wg).hom ≫ a ◁ τW) :
    tfg.inv ▷ a ≫ aNfg =
      τY.inv ▷ a ≫ (α_ Yf Yg a).hom ≫ Yf ◁ (tg.inv ▷ a ≫ aNg) ≫ (α_ Yf a Wg).inv ≫ (tf.inv ▷ a ≫ aNf) ▷ Wg ≫
        (α_ a Wf Wg).hom ≫ a ◁ τW := by
  rw [haN]
  calc _ = (tfg.inv ≫ PRE) ▷ a ⊗≫ Y'f ◁ aNg ⊗≫ aNf ▷ Wg ⊗≫ a ◁ τW := by
        bicategory
    _ = (τY.inv ≫ tf.inv ▷ Yg ≫ Y'f ◁ tg.inv) ▷ a ⊗≫ Y'f ◁ aNg ⊗≫ aNf ▷ Wg ⊗≫ a ◁ τW := by
        rw [hE]
    _ = τY.inv ▷ a ⊗≫ (tf.inv ▷ (Yg ≫ a) ≫ Y'f ◁ (tg.inv ▷ a ≫ aNg)) ⊗≫ aNf ▷ Wg ⊗≫ a ◁ τW := by
        bicategory
    _ = τY.inv ▷ a ⊗≫ (Yf ◁ (tg.inv ▷ a ≫ aNg) ≫ tf.inv ▷ (a ≫ Wg)) ⊗≫ aNf ▷ Wg ⊗≫ a ◁ τW := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

end TwoDualizableData

end Cattrace

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A A' : B}

/-- **The passenger at a composite box**: `PassLoSnkComp f g c e` holds for all raw events `c`, `e` and boxes `f`, `g`. Steps: `passLoSnk_comp_abs` with
`lunitInvNat_comp_hom`, the weak `blockInterchange_comp_right`, `assocNat_id_id_comp` + `tensorIdLeft_comp_tensorLeftComp`
(`zpAssocIdLeft_comp_abs`), `tensorLeft_map₂_associator_inv` + `tensorLeftComp_natural_left`. -/
theorem passLoSnk_comp (f g : A ⟶ A) (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) : PassLoSnkComp f g c e := by
  have hn : (lunitInvNaturality (f ≫ g)).hom =
      (α_ f g (lunitInv A)).hom ≫ f ◁ (lunitInvNaturality g).hom ≫ (α_ f (lunitInv A) (𝟙 (unitObj B) ⊗ₘ g)).inv ≫
        (lunitInvNaturality f).hom ▷ (𝟙 (unitObj B) ⊗ₘ g) ≫
        (α_ (lunitInv A) (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g)).hom ≫
        lunitInv A ◁ (tensorLeftComp (unitObj B) f g).hom :=
    MonoidalBicategory.lunitInvNat_comp_hom f g
  have hb : (blockInterchange c (f ≫ g)).hom =
      (tensorLeftComp (unitObj B) f g).inv ▷ (c ⊗ₘ 𝟙 A) ≫
        (α_ (𝟙 (unitObj B) ⊗ₘ f) (𝟙 (unitObj B) ⊗ₘ g) (c ⊗ₘ 𝟙 A)).hom ≫
        (𝟙 (unitObj B) ⊗ₘ f) ◁ (blockInterchange c g).hom ≫
        (α_ (𝟙 (unitObj B) ⊗ₘ f) (c ⊗ₘ 𝟙 A) (𝟙 (A ⊗ A') ⊗ₘ g)).inv ≫
        (blockInterchange c f).hom ▷ (𝟙 (A ⊗ A') ⊗ₘ g) ≫
        (α_ (c ⊗ₘ 𝟙 A) (𝟙 (A ⊗ A') ⊗ₘ f) (𝟙 (A ⊗ A') ⊗ₘ g)).hom ≫
        (c ⊗ₘ 𝟙 A) ◁ (tensorLeftComp (A ⊗ A') f g).hom :=
    MonoidalBicategory.blockInterchange_comp_right c f g
  have hz : (zpAssocIdLeft A A' (f ≫ g)).hom =
      (tensorLeftComp (A ⊗ A') f g).inv ▷ assoc A A' A ≫
        (α_ (𝟙 (A ⊗ A') ⊗ₘ f) (𝟙 (A ⊗ A') ⊗ₘ g) (assoc A A' A)).hom ≫
        (𝟙 (A ⊗ A') ⊗ₘ f) ◁ (zpAssocIdLeft A A' g).hom ≫
        (α_ (𝟙 (A ⊗ A') ⊗ₘ f) (assoc A A' A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ g))).inv ≫
        (zpAssocIdLeft A A' f).hom ▷ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ g)) ≫
        (α_ (assoc A A' A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ g))).hom ≫
        assoc A A' A ◁ ((tensorLeftComp A (𝟙 A' ⊗ₘ f) (𝟙 A' ⊗ₘ g)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp A' f g).hom)) := by
    refine TwoDualizableData.zpAssocIdLeft_comp_abs (tensorIdLeft A A' f) (tensorIdLeft A A' g) (tensorIdLeft A A' (f ≫ g)) _ _ _ _
      (tensorLeftComp (A ⊗ A') f g) _ ?hE (MonoidalBicategory.assocNat_id_id_comp f g)
    have h := congrArg Iso.inv (MonoidalBicategory.tensorIdLeft_comp_tensorLeftComp A A' f g)
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] at h
    exact h
  have hT : ((tensorLeftComp A (𝟙 A' ⊗ₘ f) (𝟙 A' ⊗ₘ g)).hom ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp A' f g).hom)) ▷ (𝟙 A ⊗ₘ e) ≫
        (tensorLeftComp A (𝟙 A' ⊗ₘ (f ≫ g)) e).hom =
      (α_ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ g)) (𝟙 A ⊗ₘ e)).hom ≫
        (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)) ◁ (tensorLeftComp A (𝟙 A' ⊗ₘ g) e).hom ≫
        (tensorLeftComp A (𝟙 A' ⊗ₘ f) ((𝟙 A' ⊗ₘ g) ≫ e)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ ((α_ (𝟙 A' ⊗ₘ f) (𝟙 A' ⊗ₘ g) e).inv ≫ (tensorLeftComp A' f g).hom ▷ e)) := by
    rw [← map₂_id_mkHom_comp, tensorLeft_map₂_associator_inv, Bicategory.comp_whiskerRight, Category.assoc,
      MonoidalBicategory.DualPair.tensorLeftComp_natural_left]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Bicategory.whiskerLeft_hom_inv_assoc]
  refine Iso.ext ?_
  refine TwoDualizableData.passLoSnk_comp_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (passLoSnk (f ≫ g) c e) (passLoSnk g c e) (passLoSnk f c ((𝟙 A' ⊗ₘ g) ≫ e))
    (zbLoMapSnkIso c ((α_ (𝟙 A' ⊗ₘ f) (𝟙 A' ⊗ₘ g) e).symm ≪≫ whiskerRightIso (tensorLeftComp A' f g) e))
    hn hb hz hT ?hPLfg ?hPLg ?hPLf ?hZB
  case hPLfg =>
    simp only [passLoSnk, passLoHead, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom]
    bicategory
  case hPLg =>
    simp only [passLoSnk, passLoHead, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom]
    bicategory
  case hPLf =>
    simp only [passLoSnk, passLoHead, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom]
    bicategory
  case hZB =>
    rfl

end Cattrace.ZigzagBraided

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)
  (μK : braid d.dual A ≫ d.coevDual ≅ (𝟙 d.dual ⊗ₘ (bigSqEvK d).T) ≫ d.ev)

/-- **The target frames agree** — `MidTargetFrame d M N P μK` holds for every conversion `μK`:
`midTargetFrame_of_passLoSnkComp` (`…Leaves.MidTargetFrame`) at `Cattrace.ZigzagBraided.passLoSnk_comp P K̂ C E`. -/
theorem midTargetFrame : MidTargetFrame d M N P μK :=
  midTargetFrame_of_passLoSnkComp d M N P μK (Cattrace.ZigzagBraided.passLoSnk_comp P (bigSqEvK d).T d.coev d.ev)

end TwoDualizableData

end Cattrace
