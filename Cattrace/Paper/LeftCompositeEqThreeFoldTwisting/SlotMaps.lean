import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Frames

/-!
# The frames of `lem_left_composite_eq_3_fold_twisting` on 2-cells of the slot

`twistC1SlotMap`, `twistBSlotMap`, `twistC4SlotMap`, `twistC5SlotMap`: the functors `twistC1SlotF`, `twistBSlotF`, `twistC4SlotF`,
`twistC5SlotF` of the `Frames` part on a 2-cell `π` of the slot, typed on the words `twistC1Slot`, `twistBSlot`, `twistC4Slot`,
`twistC5Slot` (so that composites with the generated cells typecheck syntactically), with the two cancellation lemmas the chase
uses. Below the naturality modules `Gamma1SlotNatural`, `Gamma2SlotNatural` and `Bridges`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `C1^π`: the frame `twistC1SlotF` on a 2-cell of the slot, typed on the words (so that composites with the generated cells
typecheck syntactically). -/
def twistC1SlotMap {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (π : Z ⟶ Z') : twistC1Slot d M N P Z ⟶ twistC1Slot d M N P Z' :=
  (twistC1SlotF d M N P).map π

/-- `B^π`: the frame `twistBSlotF` on a 2-cell of the slot, typed on the words. -/
def twistBSlotMap {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (π : Z ⟶ Z') : twistBSlot d M N P Z ⟶ twistBSlot d M N P Z' :=
  (twistBSlotF d M N P).map π

/-- `C4^π`: the frame `twistC4SlotF` on a 2-cell of the box, typed on the words. -/
def twistC4SlotMap {Z Z' : A ⟶ A} (π : Z ⟶ Z') : twistC4Slot d M N P Z ⟶ twistC4Slot d M N P Z' :=
  (twistC4SlotF d M N P).map π

/-- `C5^π`: the frame `twistC5SlotF` on a 2-cell of the box, typed on the words. -/
def twistC5SlotMap {Z Z' : A ⟶ A} (π : Z ⟶ Z') : twistC5Slot d M N P Z ⟶ twistC5Slot d M N P Z' :=
  (twistC5SlotF d M N P).map π

/-- The frame maps compose (`Functor.map_comp`, typed on the words). -/
theorem twistC1SlotMap_inv_hom {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (e : Z ≅ Z') :
    twistC1SlotMap d M N P e.inv ≫ twistC1SlotMap d M N P e.hom = 𝟙 _ := by
  show (twistC1SlotF d M N P).map e.inv ≫ (twistC1SlotF d M N P).map e.hom = 𝟙 _
  rw [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]

/-- `B^e ; B^{e⁻¹} = 1` for an isomorphism `e` of slot contents. -/
theorem twistBSlotMap_hom_inv {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (e : Z ≅ Z') :
    twistBSlotMap d M N P e.hom ≫ twistBSlotMap d M N P e.inv = 𝟙 _ := by
  show (twistBSlotF d M N P).map e.hom ≫ (twistBSlotF d M N P).map e.inv = 𝟙 _
  rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

end TwoDualizableData

end Cattrace
