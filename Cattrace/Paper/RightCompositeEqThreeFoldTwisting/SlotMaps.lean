import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Frames

/-!
# The frames of `lem_right_composite_eq_3_fold_twisting` on 2-cells of the slot

`twistC1SlotRMap`, `twistBSlotRMap`, `twistC4SlotRMap`, `twistC5SlotRMap`: the functors `twistC1SlotRF`, `twistBSlotRF`, `twistC4SlotRF`,
`twistC5SlotRF` of the `Frames` part on a 2-cell `π` of the slot, typed on the words `twistC1SlotR`, `twistBSlotR`, `twistC4SlotR`,
`twistC5SlotR` (so that composites with the generated cells typecheck syntactically), with the two cancellation lemmas the chase uses.
Below the naturality modules `Gamma1SlotRNatural`, `Gamma2SlotRNatural` and `Bridges` (the mirror of
`Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.SlotMaps`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `C1'^π`: the frame `twistC1SlotRF` on a 2-cell of the slot, typed on the words (so that composites with the generated cells
typecheck syntactically). -/
def twistC1SlotRMap {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (π : Z ⟶ Z') : twistC1SlotR d M N P Z ⟶ twistC1SlotR d M N P Z' :=
  (twistC1SlotRF d M N P).map π

/-- `B'^π`: the frame `twistBSlotRF` on a 2-cell of the slot, typed on the words. -/
def twistBSlotRMap {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (π : Z ⟶ Z') : twistBSlotR d M N P Z ⟶ twistBSlotR d M N P Z' :=
  (twistBSlotRF d M N P).map π

/-- `C4^π`: the frame `twistC4SlotRF` on a 2-cell of the box, typed on the words. -/
def twistC4SlotRMap {Z Z' : A ⟶ A} (π : Z ⟶ Z') : twistC4SlotR d M N P Z ⟶ twistC4SlotR d M N P Z' :=
  (twistC4SlotRF d M N P).map π

/-- `C5^π`: the frame `twistC5SlotRF` on a 2-cell of the box, typed on the words. -/
def twistC5SlotRMap {Z Z' : A ⟶ A} (π : Z ⟶ Z') : twistC5SlotR d M N P Z ⟶ twistC5SlotR d M N P Z' :=
  (twistC5SlotRF d M N P).map π

/-- The frame maps compose (`Functor.map_comp`, typed on the words). -/
theorem twistC1SlotRMap_inv_hom {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (e : Z ≅ Z') :
    twistC1SlotRMap d M N P e.inv ≫ twistC1SlotRMap d M N P e.hom = 𝟙 _ := by
  show (twistC1SlotRF d M N P).map e.inv ≫ (twistC1SlotRF d M N P).map e.hom = 𝟙 _
  rw [← Functor.map_comp, Iso.inv_hom_id, Functor.map_id]

/-- `B'^e ; B'^{e⁻¹} = 1` for an isomorphism `e` of slot contents. -/
theorem twistBSlotRMap_hom_inv {Z Z' : A ⊗ d.dual ⟶ A ⊗ d.dual} (e : Z ≅ Z') :
    twistBSlotRMap d M N P e.hom ≫ twistBSlotRMap d M N P e.inv = 𝟙 _ := by
  show (twistBSlotRF d M N P).map e.hom ≫ (twistBSlotRF d M N P).map e.inv = 𝟙 _
  rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]

end TwoDualizableData

end Cattrace
