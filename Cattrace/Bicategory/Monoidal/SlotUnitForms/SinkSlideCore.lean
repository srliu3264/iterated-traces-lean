import Cattrace.Bicategory.Monoidal.BraidingUnitUTensor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideHelpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-!
# The sink-slide core

The generic core of the hand-stage lemmas that slide a sink `E : Y₁ ⊗ Y₂ ⟶ I` over a bundle `W₁ ⊗ W₂` (G4's
`hsGen_sinksAbsorbCross`, (B)(6) of `lem_left_composite_straightening_core`, and the `L2a` piece of the
`hsOM_22_1` stations), isolated so that both consumers import one proof.

* `sinkSlideCore`: under `a•_{Y₁,Y₂,W₁⊗W₂}`, the slide `sinkSlideUp E (W₁ ⊗ W₂)` of `E` over the bundle equals the
  engine of the necklace calculus: the slide over `W₁` (`slideOverT E W₁ W₂`, with `U_{W₁⊗W₂}` split by the unit
  constraint), the slide over `W₂` under `U_{W₁}` (`tlComp₁₂ W₁ (slideOverTop E W₂)`), the two (E3) bookkeeping
  cells `unslideCellA`, `unslideCellB` around the hexagon merge `hexRVar₁⁻¹`, and the `ρ`-bookkeeping of the
  dictionary. The proof: `braidUnitU_tensor` splits `u_{W₁⊗W₂}`, `braidNat_id_tensor_hom` and
  `hexRVar₁_exchange_inv` move the unit constraint and the hexagon, four whisker exchanges reorder the unit cells
  against the chain, `assocInvNat_inv_counit_eq` gives the mate of `a•_{(U,U,E)}` against the counits, and the
  `W₂`-segment is `sinkSlideEngineW₂`.
* `sinkSlideEngineW₂`: the engine's `W₂`-segment (the unit `a ⊙ a•` inserted under `U_{W₁}`, the slide under
  `U_{W₁} ⊗ a•`, the unit removed again) is the direct slide under `U_{W₁}`.
* `assocInvNat_counit_mate`, `map₂_id_prod_leftUnitor_hom_mapId`, `trWhisk_symm_eq`: the small facts the two use.
* `unslideCellA`, `unslideCellB` and their evaluations `unslideIsoA`, `unslideIsoB`: the two bookkeeping cells, as
  explicit `Cell`s (so that a consumer's `rebr` is identified with them by `rebr_eq_cell`).

Footprint: `braidUnitU_tensor` (`BraidingUnitUTensor`, blocked on `coord/HUMAN.md` question 1); everything else
is proved.
-/

universe u v w

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- (E3) bookkeeping cell A of the unslide: the associator `(a•₀ ⊙ b) ⊙ a ≅ a•₀ ⊙ (b ⊙ a)` on the words
`a•₀ = a•_{Y₁,Y₂,W₁⊗W₂}`, `b = b_{Y₁⊗Y₂,W₁⊗W₂}`, `a = a_{W₁,W₂,Y₁⊗Y₂}`. -/
noncomputable def unslideCellA (Y₁ Y₂ W₁ W₂ : B) : Cell (Word.comp (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂)))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.comp (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))) :=
  Cell.compAssoc (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))

/-- (E3) bookkeeping cell B of the unslide: rebracket, cancel `a•_{W₁,W₂,Y} ⊙ a_{W₁,W₂,Y}` (counit),
insert `a_{Y₁,Y₂,W₂} ⊙ a•_{Y₁,Y₂,W₂}` under `W₁` (unit), split the whisker (tensorator), rebracket. -/
noncomputable def unslideCellB (Y₁ Y₂ W₁ W₂ : B) :
    Cell (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.comp (Word.comp (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.comp (Word.whiskerL (Obj.atom W₁) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))) (Word.assocInv (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))))
      (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂))) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.whiskerL (Obj.atom W₁) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂))))) (Word.whiskerL (Obj.atom W₁) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))))) :=
  Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.compAssoc (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.comp (Word.whiskerL (Obj.atom W₁) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))) (Word.assocInv (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))))
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Cell.compAssoc (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.comp (Word.whiskerL (Obj.atom W₁) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))) (Word.assocInv (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))))
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Cell.compAssoc (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.comp (Word.whiskerL (Obj.atom W₁) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))) (Word.assocInv (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)))))))
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Cell.compL (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Cell.compAssoc (Word.whiskerL (Obj.atom W₁) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))) (Word.assocInv (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))) (Word.assoc (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))))))
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Cell.compL (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Cell.compL (Word.whiskerL (Obj.atom W₁) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)))
      (Cell.assocCounit (Obj.atom W₁) (Obj.atom W₂) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂))))))))
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Cell.compL (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Cell.compId (Word.whiskerL (Obj.atom W₁) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))))))))
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Cell.compL (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Cell.whiskerL (Obj.atom W₁)
      (Cell.trans (Cell.symm (Cell.idComp (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))))
      (Cell.trans (Cell.compR (Cell.assocUnit (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)))
        (Cell.compAssoc (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))))))))))
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Cell.compL (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))
      (Cell.symm (Cell.whiskerLComp (Obj.atom W₁) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)))))))))
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Cell.compL (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Cell.symm (Cell.compAssoc (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.whiskerL (Obj.atom W₁) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂))) (Word.whiskerL (Obj.atom W₁) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)))))))))
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.compL (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.whiskerL (Obj.atom W₁) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)))) (Word.whiskerL (Obj.atom W₁) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))))))))
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Cell.symm (Cell.compAssoc (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.whiskerL (Obj.atom W₁) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂))))) (Word.whiskerL (Obj.atom W₁) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)))))))
  (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.comp (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.whiskerL (Obj.atom W₁) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)))))) (Word.whiskerL (Obj.atom W₁) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂))))))
  (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂)) (Word.comp (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.whiskerL (Obj.atom W₁) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂))))))) (Word.whiskerL (Obj.atom W₁) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)))))
    (Cell.compR (Cell.symm (Cell.compAssoc (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.tensor (Obj.atom W₁) (Obj.atom W₂))) (Word.assocInv (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁) (Obj.atom W₂))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₁)) (Obj.atom W₂)) (Word.comp (Word.assoc (Obj.atom W₁) (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)) (Word.whiskerL (Obj.atom W₁) (Word.assoc (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)))))) (Word.whiskerL (Obj.atom W₁) (Word.comp (Word.assocInv (Obj.atom Y₁) (Obj.atom Y₂) (Obj.atom W₂)) (Word.braid (Obj.tensor (Obj.atom Y₁) (Obj.atom Y₂)) (Obj.atom W₂)))))))))))))))))

/-- The 2-isomorphism of `unslideCellA`: the associator of `B`. -/
noncomputable def unslideIsoA (Y₁ Y₂ W₁ W₂ : B) :=
  α_ (assocInv Y₁ Y₂ (W₁ ⊗ W₂)) (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) (assoc W₁ W₂ (Y₁ ⊗ Y₂))

/-- `unslideCellA` evaluates to `unslideIsoA` (definitional). -/
theorem unslideCellA_eval (Y₁ Y₂ W₁ W₂ : B) : (unslideCellA Y₁ Y₂ W₁ W₂).eval = unslideIsoA Y₁ Y₂ W₁ W₂ := rfl

/-- The 2-isomorphism of `unslideCellB`, written out as a chain of structure isomorphisms of `B` (so that the `Iso`
simp lemmas apply to it; the direct evaluation `Cell.eval` leaves the `Word.eval` forms in the implicit arguments). -/
noncomputable def unslideIsoB (Y₁ Y₂ W₁ W₂ : B) :=
  assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ α_ (assocInv (Y₁ ⊗ Y₂) W₁ W₂) ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ assocInv W₁ W₂ (Y₁ ⊗ Y₂)) (assoc W₁ W₂ (Y₁ ⊗ Y₂)) ≪≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ᵢ α_ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) (assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ assocInv W₁ W₂ (Y₁ ⊗ Y₂)) (assoc W₁ W₂ (Y₁ ⊗ Y₂)) ≪≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ᵢ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ᵢ α_ (assoc W₁ (Y₁ ⊗ Y₂) W₂) ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ assocInv W₁ W₂ (Y₁ ⊗ Y₂)) (assoc W₁ W₂ (Y₁ ⊗ Y₂)) ≪≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ᵢ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ᵢ assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ᵢ α_ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) (assocInv W₁ W₂ (Y₁ ⊗ Y₂)) (assoc W₁ W₂ (Y₁ ⊗ Y₂)) ≪≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ᵢ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ᵢ assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ᵢ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ᵢ assocCounit W₁ W₂ (Y₁ ⊗ Y₂) ≪≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ᵢ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ᵢ assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ᵢ ρ_ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≪≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ᵢ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ᵢ assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ᵢ tlWhisk W₁ ((λ_ (braid (Y₁ ⊗ Y₂) W₂)).symm ≪≫ assocUnit Y₁ Y₂ W₂ ▷ᵢ braid (Y₁ ⊗ Y₂) W₂ ≪≫ α_ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂)) ≪≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ᵢ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ᵢ assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ᵢ (tensorLeftComp W₁ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂)).symm ≪≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ᵢ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ᵢ (α_ (assoc W₁ (Y₁ ⊗ Y₂) W₂) (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂) (𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂)).symm ≪≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ᵢ (α_ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) (assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂)) (𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂)).symm ≪≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ᵢ (α_ (assocInv (Y₁ ⊗ Y₂) W₁ W₂) ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂)) (𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂)).symm ≪≫ (α_ (assocInv Y₁ Y₂ (W₁ ⊗ W₂)) (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂)) (𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂)).symm ≪≫ (α_ (assocInv Y₁ Y₂ (W₁ ⊗ W₂)) (assocInv (Y₁ ⊗ Y₂) W₁ W₂) ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂))).symm ▷ᵢ (𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂) ≪≫ (α_ (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ assocInv (Y₁ ⊗ Y₂) W₁ W₂) (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) (assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂))).symm ▷ᵢ (𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂)

/-- `unslideCellB` evaluates to `unslideIsoB` (definitional). -/
theorem unslideCellB_eval (Y₁ Y₂ W₁ W₂ : B) : (unslideCellB Y₁ Y₂ W₁ W₂).eval = unslideIsoB Y₁ Y₂ W₁ W₂ := rfl

/-- The hom form of the left-unitor distributor of `U_W ⊗ −`, with the unit constraint written as
`(tensorFun B).mapId (W, Y)` (from the landed inverse form `map₂_id_prod_leftUnitor_inv`). -/
theorem map₂_id_prod_leftUnitor_hom_mapId (W : B) {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).hom) =
      (tensorLeftComp W (𝟙 Y) f).inv ≫ ((tensorFun B).mapId (W, Y)).hom ▷ (𝟙 W ⊗ₘ f) ≫ (λ_ (𝟙 W ⊗ₘ f)).hom := by
  have h : (tlWhisk W (λ_ f)).inv =
      (λ_ (𝟙 W ⊗ₘ f)).inv ≫ ((tensorFun B).mapId (W, Y)).inv ▷ (𝟙 W ⊗ₘ f) ≫ (tensorLeftComp W (𝟙 Y) f).hom :=
    map₂_id_prod_leftUnitor_inv W f
  show (tlWhisk W (λ_ f)).hom = _
  rw [← cancel_mono (tlWhisk W (λ_ f)).inv, Iso.hom_inv_id, h]
  simp

set_option maxHeartbeats 1000000 in
/-- The engine's `W₂`-segment: the unit `a ⊙ a•` inserted under `U_{W₁}` (in `slideOverT`), the slide under
`U_{W₁} ⊗ a•`, and the unit removed again (in the bookkeeping cell), is the direct slide under `U_{W₁}`. -/
theorem sinkSlideEngineW₂ (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) :
    ((tensorLeftComp W₁ (E ⊗ₘ 𝟙 W₂) (lunit W₂)).hom ⊗≫ (tlWhisk W₁ ((λ_ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂)).symm ≪≫ whiskerRightIso (assocUnit Y₁ Y₂ W₂) ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂) ≪≫ α_ _ _ _)).hom ⊗≫
      (tensorLeftComp W₁ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂ ≫ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂))).inv ⊗≫
      (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂) ◁ (tensorLeftComp₃ W₁ (assocInv Y₁ Y₂ W₂) (E ⊗ₘ 𝟙 W₂) (lunit W₂)).inv ⊗≫
      (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂) ◁ ((𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂) ◁ ((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv) ⊗≫ (whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (𝟙 W₁ ⊗ₘ runit W₂) ⊗≫ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂)).hom ⊗≫ 𝟙 _ : (𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ≫ (𝟙 W₁ ⊗ₘ lunit W₂) ⟶ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)))) ⊗≫
      (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂) ◁ ((tensorLeftComp W₁ (assocInv Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂)).hom ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))) ⊗≫
      (tensorLeftComp W₁ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂)).hom ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ⊗≫
      (tlWhisk W₁ ((λ_ (braid (Y₁ ⊗ Y₂) W₂)).symm ≪≫ whiskerRightIso (assocUnit Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂) ≪≫ α_ _ _ _)).inv ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ⊗≫ 𝟙 _ : (𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ≫ (𝟙 W₁ ⊗ₘ lunit W₂) ⟶ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))) = 𝟙 _ ⊗≫ ((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv) ⊗≫ (whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (𝟙 W₁ ⊗ₘ runit W₂) ⊗≫ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂)).hom ⊗≫ 𝟙 _ : (𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ≫ (𝟙 W₁ ⊗ₘ lunit W₂) ⟶ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))) ⊗≫ 𝟙 _ := by
  -- (S0) the slide under `U_{W₁}` is `map₂ (𝟙 ×ₘ sinkSlideUp)` conjugated by the tensorators
  have hS0 : ((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv) ⊗≫ (whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (𝟙 W₁ ⊗ₘ runit W₂) ⊗≫ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂)).hom ⊗≫ 𝟙 _ : (𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ≫ (𝟙 W₁ ⊗ₘ lunit W₂) ⟶ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))) = (tensorLeftComp W₁ (E ⊗ₘ 𝟙 W₂) (lunit W₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W₁) ×ₘ (sinkSlideUp E W₂).hom) ≫ (tensorLeftComp W₁ (braid (Y₁ ⊗ Y₂) W₂) ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)).inv := by
    simp only [sinkSlideUp, tlWhisk, whiskerNatLeft_id_hom, bicategoricalComp, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight,
    whiskerLeft_id]
    repeat rw [map₂_id_prod_comp]
    rw [map₂_id_prod_whiskerLeft, map₂_id_prod_associator_inv, map₂_id_prod_whiskerRight, map₂_id_prod_associator_hom]
    simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_hom_inv, whiskerLeft_inv_hom, hom_inv_whiskerRight,
    inv_hom_whiskerRight, Category.comp_id, Category.id_comp]
  -- the `W₂`-world identity: the unit inserted, the slide under it, the unit removed, is the slide (one exchange)
  have hΦ : ((λ_ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂)).inv ≫ (assocUnit Y₁ Y₂ W₂).hom ▷ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂) ≫ (α_ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂) ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂)).hom ≫ assoc Y₁ Y₂ W₂ ◁ (assocInv Y₁ Y₂ W₂ ◁ (sinkSlideUp E W₂).hom) ≫
      assoc Y₁ Y₂ W₂ ◁ (α_ (assocInv Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂) ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)).inv ≫ (α_ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂) ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)).inv ≫
      ((α_ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂)).inv ≫ (assocUnit Y₁ Y₂ W₂).inv ▷ (braid (Y₁ ⊗ Y₂) W₂) ≫ (λ_ (braid (Y₁ ⊗ Y₂) W₂)).hom) ▷ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) = (sinkSlideUp E W₂).hom := by
    trans ((λ_ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂)).inv ≫ ((assocUnit Y₁ Y₂ W₂).hom ▷ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂) ≫ (assoc Y₁ Y₂ W₂ ≫ assocInv Y₁ Y₂ W₂) ◁ (sinkSlideUp E W₂).hom) ≫ (assocUnit Y₁ Y₂ W₂).inv ▷ (braid (Y₁ ⊗ Y₂) W₂ ≫ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ≫
      (λ_ (braid (Y₁ ⊗ Y₂) W₂ ≫ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))).hom)
    · bicategory
    rw [← whisker_exchange]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  -- the engine's segment is `map₂ (𝟙 ×ₘ Φ)` conjugated by the tensorators
  have h1 : ((tensorLeftComp W₁ (E ⊗ₘ 𝟙 W₂) (lunit W₂)).hom ⊗≫ (tlWhisk W₁ ((λ_ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂)).symm ≪≫ whiskerRightIso (assocUnit Y₁ Y₂ W₂) ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂) ≪≫ α_ _ _ _)).hom ⊗≫
      (tensorLeftComp W₁ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂ ≫ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂))).inv ⊗≫
      (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂) ◁ (tensorLeftComp₃ W₁ (assocInv Y₁ Y₂ W₂) (E ⊗ₘ 𝟙 W₂) (lunit W₂)).inv ⊗≫
      (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂) ◁ ((𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂) ◁ ((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv) ⊗≫ (whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (𝟙 W₁ ⊗ₘ runit W₂) ⊗≫ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂)).hom ⊗≫ 𝟙 _ : (𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ≫ (𝟙 W₁ ⊗ₘ lunit W₂) ⟶ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)))) ⊗≫
      (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂) ◁ ((tensorLeftComp W₁ (assocInv Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂)).hom ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))) ⊗≫
      (tensorLeftComp W₁ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂)).hom ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ⊗≫
      (tlWhisk W₁ ((λ_ (braid (Y₁ ⊗ Y₂) W₂)).symm ≪≫ whiskerRightIso (assocUnit Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂) ≪≫ α_ _ _ _)).inv ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ⊗≫ 𝟙 _ : (𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ≫ (𝟙 W₁ ⊗ₘ lunit W₂) ⟶ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))) =
      (tensorLeftComp W₁ (E ⊗ₘ 𝟙 W₂) (lunit W₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W₁) ×ₘ ((λ_ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂)).inv ≫ (assocUnit Y₁ Y₂ W₂).hom ▷ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂) ≫ (α_ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂) ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂)).hom ≫ assoc Y₁ Y₂ W₂ ◁ (assocInv Y₁ Y₂ W₂ ◁ (sinkSlideUp E W₂).hom) ≫
      assoc Y₁ Y₂ W₂ ◁ (α_ (assocInv Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂) ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)).inv ≫ (α_ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂) ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)).inv ≫
      ((α_ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂)).inv ≫ (assocUnit Y₁ Y₂ W₂).inv ▷ (braid (Y₁ ⊗ Y₂) W₂) ≫ (λ_ (braid (Y₁ ⊗ Y₂) W₂)).hom) ▷ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))) ≫ (tensorLeftComp W₁ (braid (Y₁ ⊗ Y₂) W₂) ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)).inv := by
    rw [hS0]
    simp only [tlWhisk, tensorLeftComp₃, bicategoricalComp, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight,
    whiskerLeft_id]
    repeat rw [map₂_id_prod_comp]
    rw [map₂_id_prod_leftUnitor_inv]
    repeat rw [map₂_id_prod_whiskerRight]
    repeat rw [map₂_id_prod_whiskerLeft]
    repeat rw [map₂_id_prod_associator_hom]
    repeat rw [map₂_id_prod_associator_inv]
    rw [map₂_id_prod_leftUnitor_hom_mapId]
    simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc,
    Iso.hom_inv_id, Iso.inv_hom_id, whiskerLeft_hom_inv, whiskerLeft_inv_hom, hom_inv_whiskerRight,
    inv_hom_whiskerRight, Category.comp_id, Category.id_comp]
    simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id,
      Category.id_comp, Category.comp_id, whiskerLeft_id]
  rw [h1, hΦ, ← hS0]
  bicategory

/-- The mate `(assocInvNat 𝟙 𝟙 E)` against the two counits, in the form the core needs (from `assocInvNat_inv_counit_eq`). -/
theorem assocInvNat_counit_mate (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) :
    (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E)) ◁ (assocCounit W₁ W₂ (unitObj B)).inv ≫ (α_ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E)) (assocInv W₁ W₂ (unitObj B)) (assoc W₁ W₂ (unitObj B))).inv ≫ (assocInvNat (𝟙 W₁) (𝟙 W₂) E).hom ▷ assoc W₁ W₂ (unitObj B) =
      (ρ_ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E))).hom ≫ (λ_ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E))).inv ≫ (assocCounit W₁ W₂ (Y₁ ⊗ Y₂)).inv ▷ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E)) ≫ (α_ (assocInv W₁ W₂ (Y₁ ⊗ Y₂)) (assoc W₁ W₂ (Y₁ ⊗ Y₂)) (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E))).hom ≫
        assocInv W₁ W₂ (Y₁ ⊗ Y₂) ◁ (assocNat (𝟙 W₁) (𝟙 W₂) E).inv ≫ (α_ (assocInv W₁ W₂ (Y₁ ⊗ Y₂)) ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) (assoc W₁ W₂ (unitObj B))).inv := by
  rw [← Category.assoc, assocInvNat_inv_counit_eq]
  simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]

end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section TrWhiskSymm

/-- `trWhisk` of an inverse (definitional, as `tlWhisk_symm`). -/
theorem trWhisk_symm_eq {X Y : B} {f g : X ⟶ Y} (h : f ≅ g) (W : B) : trWhisk h.symm W = (trWhisk h W).symm :=
  Iso.ext rfl

end TrWhiskSymm

end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]


set_option maxHeartbeats 1000000 in
/-- **The sink-slide core.** The slide of `E` over the bundle `W₁ ⊗ W₂` (under `a•`) is the engine's two slides and the
hexagon merge, with the dictionary's `ρ`-bookkeeping. -/
theorem sinkSlideCore (Y₁ Y₂ W₁ W₂ : B) (E : Y₁ ⊗ Y₂ ⟶ unitObj B) :
    whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂)) (sinkSlideUp E (W₁ ⊗ W₂)) =
      Iso.refl _ ≪⊗≫ slideOverT E W₁ W₂ ≪⊗≫
        whiskerLeftIso (((assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ assocInv (Y₁ ⊗ Y₂) W₁ W₂) ≫ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂)) ≫ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂))) (tlComp₁₂ W₁ (slideOverTop E W₂)) ≪⊗≫
        whiskerRightIso ((unslideIsoB Y₁ Y₂ W₁ W₂).symm ≪≫
          whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂)) (whiskerRightIso (hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).symm (assoc W₁ W₂ (Y₁ ⊗ Y₂))) ≪≫
          (unslideIsoA Y₁ Y₂ W₁ W₂).symm) (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ≪⊗≫
        whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Y₁ ⊗ Y₂)) (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂)).symm ≪⊗≫
        whiskerLeftIso (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) (whiskerRightIso (tensorIdLeft W₁ W₂ E).symm (runit (W₁ ⊗ W₂)) ≪≫ whiskerLeftIso ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) (rightTwoUnitor W₁ W₂) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 W₁) (𝟙 W₂) E) (𝟙 W₁ ⊗ₘ runit W₂) ≪≫ α_ _ _ _).symm ≪⊗≫ Iso.refl _ := by
  ext
  -- C0/C1: the unit constraint of `braidNat E (𝟙 W)` moved to the front, past `u_W⁻¹`
  have hL : (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (sinkSlideUp E (W₁ ⊗ W₂)).hom : _ ⟶ _) =
      𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ lunit (W₁ ⊗ W₂)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ (braidUnitUIso (W₁ ⊗ W₂)).inv) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((braidNat E (𝟙 W₁ ⊗ₘ 𝟙 W₂)).hom ▷ runit (W₁ ⊗ W₂)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ (tensorIdLeft W₁ W₂ E).hom) ▷ runit (W₁ ⊗ W₂)) ⊗≫ 𝟙 _ := by
    simp only [sinkSlideUp, braidNat_id_tensor_hom, bicategoricalComp, bicategoricalIsoComp,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight]
    trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ 𝟙 (W₁ ⊗ W₂)) ◁ (braidUnitUIso (W₁ ⊗ W₂)).inv ≫ (tensorIdRight E W₁ W₂).inv ▷ (braid (unitObj B) (W₁ ⊗ W₂) ≫ runit (W₁ ⊗ W₂))) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((braidNat E (𝟙 W₁ ⊗ₘ 𝟙 W₂)).hom ▷ runit (W₁ ⊗ W₂)) ⊗≫
        assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ (tensorIdLeft W₁ W₂ E).hom) ▷ runit (W₁ ⊗ W₂)) ⊗≫ 𝟙 _
    · bicategory
    rw [whisker_exchange]
    bicategory
  rw [whiskerLeftIso_hom, hL, braidUnitU_tensor]
  -- C2: the hexagon of the unit meets `braidNat E (𝟙 ⊗ 𝟙)` (hex_exchange)
  trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ lunit (W₁ ⊗ W₂)) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ (whiskerLeftIso (assocInv (unitObj B) W₁ W₂ ≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂)) (rightTwoUnitorAssocInv W₁ W₂) ≪⊗≫
            whiskerLeftIso (assocInv (unitObj B) W₁ W₂ ≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂) (tlComp₂₁ W₁ (braidUnitUIso W₂)) ≪⊗≫
            whiskerLeftIso (assocInv (unitObj B) W₁ W₂ ≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂)) (middleTwoUnitor W₁ W₂).symm ≪⊗≫
            whiskerLeftIso (assocInv (unitObj B) W₁ W₂) (trComp₂₁ (braidUnitUIso W₁) W₂) ≪⊗≫
            varTgtFirst (assocCounit (unitObj B) W₁ W₂) (leftTwoUnitor W₁ W₂)).inv) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ (hexRVar₁ (unitObj B) W₁ W₂).inv ≫ (braidNat E (𝟙 W₁ ⊗ₘ 𝟙 W₂)).hom) ▷ runit (W₁ ⊗ W₂)) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ (tensorIdLeft W₁ W₂ E).hom) ▷ runit (W₁ ⊗ W₂)) ⊗≫ 𝟙 _
  · simp only [braidUnitUSplit, bicategoricalComp, bicategoricalIsoComp,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  rw [hexRVar₁_exchange_inv]
  -- Step A: `assocInvNat E 𝟙 𝟙` to the front, past the `u`-cells (one exchange)
  simp only [varTgtFirst, rightTwoUnitorAssocInv, tlComp₂₁, trComp₂₁, compNat_hom, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    id_whiskerRight]
  trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ ((λ_ (lunit (W₁ ⊗ W₂))).inv ≫ (assocCounit (unitObj B) W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ≫ assocInv (unitObj B) W₁ W₂) ◁ (𝟙 _ ⊗≫ (leftTwoUnitor W₁ W₂).inv ⊗≫ ((trWhisk (braidUnitUIso W₁) W₂).inv ≫ (tensorRightComp (braid (unitObj B) W₁) (runit W₁) W₂).inv) ⊗≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ◁ (middleTwoUnitor W₁ W₂).hom ⊗≫
          ((braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv) ⊗≫
          ((braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂)) ◁ ((λ_ (𝟙 W₁ ⊗ₘ runit W₂)).inv ≫ (assocCounit W₁ W₂ (unitObj B)).inv ▷ (𝟙 W₁ ⊗ₘ runit W₂) ≫ (α_ _ _ _).hom ≫ assocInv W₁ W₂ (unitObj B) ◁ (rightTwoUnitor W₁ W₂).inv) ⊗≫ 𝟙 _ :
          assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)) ⟶ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂) ≫ assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂))) ≫ (assocInvNat E (𝟙 W₁) (𝟙 W₂)).hom ▷ ((braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂) ≫ assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((whiskerNatRight (braidNat E (𝟙 W₁)) (𝟙 W₂)).hom ▷ (assoc W₁ (unitObj B) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂) ≫ assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂))))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ ((assocNat (𝟙 W₁) E (𝟙 W₂)).hom ▷ ((𝟙 W₁ ⊗ₘ braid (unitObj B) W₂) ≫ assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂)))))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂))))))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ ((assocInvNat (𝟙 W₁) (𝟙 W₂) E).hom ▷ (runit (W₁ ⊗ W₂))))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).inv ▷ (((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) ≫ (runit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ ((tensorIdLeft W₁ W₂ E).hom ▷ (runit (W₁ ⊗ W₂)))) ⊗≫ 𝟙 _
  · bicategory
  rw [whisker_exchange]
  -- Step B: `whiskerNatRight (braidNat E 𝟙W₁) 𝟙W₂` past `μ`, `u_{W₂}⁻¹`, `ρ'⁻¹`
  trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ ((λ_ (lunit (W₁ ⊗ W₂))).inv ≫ (assocCounit (unitObj B) W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInvNat E (𝟙 W₁) (𝟙 W₂)).hom ▷ (assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ ((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂)) ◁ ((leftTwoUnitor W₁ W₂).inv ⊗≫ ((trWhisk (braidUnitUIso W₁) W₂).inv ≫ (tensorRightComp (braid (unitObj B) W₁) (runit W₁) W₂).inv) ⊗≫ 𝟙 _ : assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)) ⟶ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂) ≫ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂)) ◁ (𝟙 _ ⊗≫ (middleTwoUnitor W₁ W₂).hom ⊗≫ assoc W₁ (unitObj B) W₂ ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv) ⊗≫ (assoc W₁ (unitObj B) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂)) ◁ ((λ_ (𝟙 W₁ ⊗ₘ runit W₂)).inv ≫ (assocCounit W₁ W₂ (unitObj B)).inv ▷ (𝟙 W₁ ⊗ₘ runit W₂) ≫ (α_ _ _ _).hom ≫ assocInv W₁ W₂ (unitObj B) ◁ (rightTwoUnitor W₁ W₂).inv) ⊗≫ 𝟙 _ : (runit W₁ ⊗ₘ 𝟙 W₂) ⟶ assoc W₁ (unitObj B) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂) ≫ assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂))) ≫ (whiskerNatRight (braidNat E (𝟙 W₁)) (𝟙 W₂)).hom ▷ (assoc W₁ (unitObj B) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂) ≫ assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ ((assocNat (𝟙 W₁) E (𝟙 W₂)).hom ▷ ((𝟙 W₁ ⊗ₘ braid (unitObj B) W₂) ≫ assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂)))))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂))))))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ ((assocInvNat (𝟙 W₁) (𝟙 W₂) E).hom ▷ (runit (W₁ ⊗ W₂))))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).inv ▷ (((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) ≫ (runit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ ((tensorIdLeft W₁ W₂ E).hom ▷ (runit (W₁ ⊗ W₂)))) ⊗≫ 𝟙 _
  · bicategory
  rw [whisker_exchange]
  -- Step C: `assocNat 𝟙 E 𝟙` past `u_{W₂}⁻¹`, `ρ'⁻¹`
  trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ ((λ_ (lunit (W₁ ⊗ W₂))).inv ≫ (assocCounit (unitObj B) W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInvNat E (𝟙 W₁) (𝟙 W₂)).hom ▷ (assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ ((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂)) ◁ ((leftTwoUnitor W₁ W₂).inv ⊗≫ ((trWhisk (braidUnitUIso W₁) W₂).inv ≫ (tensorRightComp (braid (unitObj B) W₁) (runit W₁) W₂).inv) ⊗≫ 𝟙 _ : assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)) ⟶ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((whiskerNatRight (braidNat E (𝟙 W₁)) (𝟙 W₂)).hom ▷ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ (((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ ((𝟙 W₁ ⊗ₘ E) ⊗ₘ 𝟙 W₂)) ◁ (middleTwoUnitor W₁ W₂).hom)) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ ((((𝟙 W₁ ⊗ₘ E) ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (unitObj B) W₂) ◁ (𝟙 _ ⊗≫ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv) ⊗≫ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂) ◁ ((λ_ (𝟙 W₁ ⊗ₘ runit W₂)).inv ≫ (assocCounit W₁ W₂ (unitObj B)).inv ▷ (𝟙 W₁ ⊗ₘ runit W₂) ≫ (α_ _ _ _).hom ≫ assocInv W₁ W₂ (unitObj B) ◁ (rightTwoUnitor W₁ W₂).inv) ⊗≫ 𝟙 _ : (𝟙 W₁ ⊗ₘ lunit W₂) ⟶ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂) ≫ assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂))) ≫ (assocNat (𝟙 W₁) E (𝟙 W₂)).hom ▷ ((𝟙 W₁ ⊗ₘ braid (unitObj B) W₂) ≫ assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂)))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂))))))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ ((assocInvNat (𝟙 W₁) (𝟙 W₂) E).hom ▷ (runit (W₁ ⊗ W₂))))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).inv ▷ (((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) ≫ (runit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ ((tensorIdLeft W₁ W₂ E).hom ▷ (runit (W₁ ⊗ W₂)))) ⊗≫ 𝟙 _
  · bicategory
  rw [whisker_exchange]
  -- Step D: `whiskerNatLeft 𝟙W₁ (braidNat E 𝟙W₂)` past `ρ'⁻¹`
  trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ ((λ_ (lunit (W₁ ⊗ W₂))).inv ≫ (assocCounit (unitObj B) W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInvNat E (𝟙 W₁) (𝟙 W₂)).hom ▷ (assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ ((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂)) ◁ ((leftTwoUnitor W₁ W₂).inv ⊗≫ ((trWhisk (braidUnitUIso W₁) W₂).inv ≫ (tensorRightComp (braid (unitObj B) W₁) (runit W₁) W₂).inv) ⊗≫ 𝟙 _ : assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)) ⟶ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((whiskerNatRight (braidNat E (𝟙 W₁)) (𝟙 W₂)).hom ▷ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ (((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ ((𝟙 W₁ ⊗ₘ E) ⊗ₘ 𝟙 W₂)) ◁ (middleTwoUnitor W₁ W₂).hom)) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ ((assocNat (𝟙 W₁) E (𝟙 W₂)).hom ▷ (𝟙 W₁ ⊗ₘ lunit W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ (((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ≫ (𝟙 W₁ ⊗ₘ braid (unitObj B) W₂)) ◁ (((λ_ (𝟙 W₁ ⊗ₘ runit W₂)).inv ≫ (assocCounit W₁ W₂ (unitObj B)).inv ▷ (𝟙 W₁ ⊗ₘ runit W₂) ≫ (α_ _ _ _).hom ≫ assocInv W₁ W₂ (unitObj B) ◁ (rightTwoUnitor W₁ W₂).inv) : (𝟙 W₁ ⊗ₘ runit W₂) ⟶ assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂))) ≫ (whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (assocInv W₁ W₂ (unitObj B) ≫ (runit (W₁ ⊗ W₂))))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ ((assocInvNat (𝟙 W₁) (𝟙 W₂) E).hom ▷ (runit (W₁ ⊗ W₂))))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).inv ▷ (((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) ≫ (runit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ ((tensorIdLeft W₁ W₂ E).hom ▷ (runit (W₁ ⊗ W₂)))) ⊗≫ 𝟙 _
  · bicategory
  rw [whisker_exchange]
  -- Step E: `assocInvNat 𝟙 𝟙 E` past `ρ⁻¹`
  trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ ((λ_ (lunit (W₁ ⊗ W₂))).inv ≫ (assocCounit (unitObj B) W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInvNat E (𝟙 W₁) (𝟙 W₂)).hom ▷ (assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ ((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂)) ◁ ((leftTwoUnitor W₁ W₂).inv ⊗≫ ((trWhisk (braidUnitUIso W₁) W₂).inv ≫ (tensorRightComp (braid (unitObj B) W₁) (runit W₁) W₂).inv) ⊗≫ 𝟙 _ : assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)) ⟶ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((whiskerNatRight (braidNat E (𝟙 W₁)) (𝟙 W₂)).hom ▷ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ (((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ ((𝟙 W₁ ⊗ₘ E) ⊗ₘ 𝟙 W₂)) ◁ (middleTwoUnitor W₁ W₂).hom)) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ ((assocNat (𝟙 W₁) E (𝟙 W₂)).hom ▷ (𝟙 W₁ ⊗ₘ lunit W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (𝟙 W₁ ⊗ₘ runit W₂))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ ((𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E)) ◁ ((λ_ (𝟙 W₁ ⊗ₘ runit W₂)).inv ≫ (assocCounit W₁ W₂ (unitObj B)).inv ▷ (𝟙 W₁ ⊗ₘ runit W₂) ≫ (α_ (assocInv W₁ W₂ (unitObj B)) (assoc W₁ W₂ (unitObj B)) (𝟙 W₁ ⊗ₘ runit W₂)).hom)))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ (((𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E)) ≫ assocInv W₁ W₂ (unitObj B)) ◁ (rightTwoUnitor W₁ W₂).inv ≫ (assocInvNat (𝟙 W₁) (𝟙 W₂) E).hom ▷ (runit (W₁ ⊗ W₂))))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).inv ▷ (((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) ≫ (runit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ ((tensorIdLeft W₁ W₂ E).hom ▷ (runit (W₁ ⊗ W₂)))) ⊗≫ 𝟙 _
  · bicategory
  rw [whisker_exchange]
  -- the mate: `assocInvNat 𝟙 𝟙 E` against the counit `(W₁,W₂,I)` is `assocNat⁻¹` against the counit `(W₁,W₂,Y)`
  trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ ((λ_ (lunit (W₁ ⊗ W₂))).inv ≫ (assocCounit (unitObj B) W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInvNat E (𝟙 W₁) (𝟙 W₂)).hom ▷ (assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ ((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂)) ◁ ((leftTwoUnitor W₁ W₂).inv ⊗≫ ((trWhisk (braidUnitUIso W₁) W₂).inv ≫ (tensorRightComp (braid (unitObj B) W₁) (runit W₁) W₂).inv) ⊗≫ 𝟙 _ : assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)) ⟶ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((whiskerNatRight (braidNat E (𝟙 W₁)) (𝟙 W₂)).hom ▷ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ (((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ ((𝟙 W₁ ⊗ₘ E) ⊗ₘ 𝟙 W₂)) ◁ (middleTwoUnitor W₁ W₂).hom)) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ ((assocNat (𝟙 W₁) E (𝟙 W₂)).hom ▷ (𝟙 W₁ ⊗ₘ lunit W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (𝟙 W₁ ⊗ₘ runit W₂))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ (((𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E)) ◁ (assocCounit W₁ W₂ (unitObj B)).inv ≫ (α_ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E)) (assocInv W₁ W₂ (unitObj B)) (assoc W₁ W₂ (unitObj B))).inv ≫ (assocInvNat (𝟙 W₁) (𝟙 W₂) E).hom ▷ assoc W₁ W₂ (unitObj B)) ▷ (𝟙 W₁ ⊗ₘ runit W₂)))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ ((assocInv W₁ W₂ (Y₁ ⊗ Y₂) ≫ ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E)) ◁ (rightTwoUnitor W₁ W₂).inv))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).inv ▷ (((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) ≫ (runit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ ((tensorIdLeft W₁ W₂ E).hom ▷ (runit (W₁ ⊗ W₂)))) ⊗≫ 𝟙 _
  · bicategory
  rw [assocInvNat_counit_mate]
  -- Step F: the hexagon merge `hexRVar₁⁻¹` before `assocNat⁻¹` and `ρ⁻¹`
  trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ ((λ_ (lunit (W₁ ⊗ W₂))).inv ≫ (assocCounit (unitObj B) W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂)))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInvNat E (𝟙 W₁) (𝟙 W₂)).hom ▷ (assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ ((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂)) ◁ ((leftTwoUnitor W₁ W₂).inv ⊗≫ ((trWhisk (braidUnitUIso W₁) W₂).inv ≫ (tensorRightComp (braid (unitObj B) W₁) (runit W₁) W₂).inv) ⊗≫ 𝟙 _ : assoc (unitObj B) W₁ W₂ ≫ (lunit (W₁ ⊗ W₂)) ⟶ (braid (unitObj B) W₁ ⊗ₘ 𝟙 W₂) ≫ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((whiskerNatRight (braidNat E (𝟙 W₁)) (𝟙 W₂)).hom ▷ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ (((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ ((𝟙 W₁ ⊗ₘ E) ⊗ₘ 𝟙 W₂)) ◁ (middleTwoUnitor W₁ W₂).hom)) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ ((assocNat (𝟙 W₁) E (𝟙 W₂)).hom ▷ (𝟙 W₁ ⊗ₘ lunit W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (𝟙 W₁ ⊗ₘ runit W₂))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ ((assocCounit W₁ W₂ (Y₁ ⊗ Y₂)).inv ▷ ((𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ E)) ≫ (𝟙 W₁ ⊗ₘ runit W₂))))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ assocInv W₁ W₂ (Y₁ ⊗ Y₂)) ◁ ((assocNat (𝟙 W₁) (𝟙 W₂) E).inv ▷ (𝟙 W₁ ⊗ₘ runit W₂) ≫ (α_ ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) (assoc W₁ W₂ (unitObj B)) (𝟙 W₁ ⊗ₘ runit W₂)).hom ≫ ((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) ◁ (rightTwoUnitor W₁ W₂).inv) ≫ (hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).inv ▷ (((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) ≫ (runit (W₁ ⊗ W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ◁ ((tensorIdLeft W₁ W₂ E).hom ▷ (runit (W₁ ⊗ W₂)))) ⊗≫ 𝟙 _
  · bicategory
  rw [whisker_exchange]
  -- the engine side, unfolded to its atoms (the library's `trComp₂₃_sinkSlideUp`, our `tlComp₁₂_slideOverTop`, the
  -- explicit bookkeeping cells)
  symm
  conv_lhs => rw [tlComp₁₂_slideOverTop]
  -- the bookkeeping cells: unfold the cells first (homogeneous `Word.eval` forms), then evaluate the words by `dsimp`
  -- (everywhere, implicit arguments included), so that the goal stays type-correct for the simp lemmas below
  conv_lhs => rw [unslideIsoA, unslideIsoB]
  conv_lhs =>
    simp only [slideOverT, sinkSlideUpT, trComp₂₃_sinkSlideUp, tlIso_eq_tlWhisk, tlComp₁₂, tlComp₂₁, varSrcLast, trWhisk_symm_eq,
      bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id, braidPass_inv_eq,
      trComp₂₂_eq_whiskerNatRight]
  trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ (assocCounit (unitObj B) W₁ W₂).inv) ▷ (lunit (W₁ ⊗ W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (((assocInvNat E (𝟙 W₁) (𝟙 W₂)).hom ▷ assoc (unitObj B) W₁ W₂) ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ (((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂) ◁ (leftTwoUnitor W₁ W₂).inv)) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ (((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂) ◁ ((trWhisk (braidUnitUIso W₁) W₂).inv ≫ (tensorRightComp (braid (unitObj B) W₁) (runit W₁) W₂).inv))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((whiskerNatRight (braidNat E (𝟙 W₁)) (𝟙 W₂)).hom ▷ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (((𝟙 W₁ ⊗ₘ E) ⊗ₘ 𝟙 W₂) ◁ (middleTwoUnitor W₁ W₂).hom))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ ((assocNat (𝟙 W₁) E (𝟙 W₂)).hom ▷ (𝟙 W₁ ⊗ₘ lunit W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((tensorLeftComp W₁ (E ⊗ₘ 𝟙 W₂) (lunit W₂)).hom ⊗≫ (tlWhisk W₁ ((λ_ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂)).symm ≪≫ whiskerRightIso (assocUnit Y₁ Y₂ W₂) ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂) ≪≫ α_ _ _ _)).hom ⊗≫
      (tensorLeftComp W₁ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂ ≫ ((E ⊗ₘ 𝟙 W₂) ≫ lunit W₂))).inv ⊗≫
      (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂) ◁ (tensorLeftComp₃ W₁ (assocInv Y₁ Y₂ W₂) (E ⊗ₘ 𝟙 W₂) (lunit W₂)).inv ⊗≫
      (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂) ◁ ((𝟙 W₁ ⊗ₘ assocInv Y₁ Y₂ W₂) ◁ ((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv) ⊗≫ (whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (𝟙 W₁ ⊗ₘ runit W₂) ⊗≫ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂)).hom ⊗≫ 𝟙 _ : (𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ≫ (𝟙 W₁ ⊗ₘ lunit W₂) ⟶ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)))) ⊗≫
      (𝟙 W₁ ⊗ₘ assoc Y₁ Y₂ W₂) ◁ ((tensorLeftComp W₁ (assocInv Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂)).hom ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))) ⊗≫
      (tensorLeftComp W₁ (assoc Y₁ Y₂ W₂) (assocInv Y₁ Y₂ W₂ ≫ braid (Y₁ ⊗ Y₂) W₂)).hom ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ⊗≫
      (tlWhisk W₁ ((λ_ (braid (Y₁ ⊗ Y₂) W₂)).symm ≪≫ whiskerRightIso (assocUnit Y₁ Y₂ W₂) (braid (Y₁ ⊗ Y₂) W₂) ≪≫ α_ _ _ _)).inv ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)) ⊗≫ 𝟙 _ : (𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ≫ (𝟙 W₁ ⊗ₘ lunit W₂) ⟶ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ≫ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ (((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ (assocCounit W₁ W₂ (Y₁ ⊗ Y₂)).inv) ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂)))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (((hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).inv ▷ assoc W₁ W₂ (Y₁ ⊗ Y₂)) ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))) ⊗≫ (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Y₁ ⊗ Y₂)) ◁ (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂)).inv ⊗≫
      (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ ((assocNat (𝟙 W₁) (𝟙 W₂) E).inv ▷ (𝟙 W₁ ⊗ₘ runit W₂)) ⊗≫ (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ (((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) ◁ (rightTwoUnitor W₁ W₂).inv) ⊗≫
      (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ ((tensorIdLeft W₁ W₂ E).hom ▷ (runit (W₁ ⊗ W₂))) ⊗≫ 𝟙 _
  · bicategory
  rw [sinkSlideEngineW₂]
  -- the tail merged into `X` and split again, past the counit and the hexagon merge (one exchange)
  trans 𝟙 _ ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ ((tensorIdRight E W₁ W₂).inv ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (((E ⊗ₘ (𝟙 W₁ ⊗ₘ 𝟙 W₂)) ◁ (assocCounit (unitObj B) W₁ W₂).inv) ▷ (lunit (W₁ ⊗ W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (((assocInvNat E (𝟙 W₁) (𝟙 W₂)).hom ▷ assoc (unitObj B) W₁ W₂) ▷ (lunit (W₁ ⊗ W₂))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ (((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂) ◁ (leftTwoUnitor W₁ W₂).inv)) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ (((E ⊗ₘ 𝟙 W₁) ⊗ₘ 𝟙 W₂) ◁ ((trWhisk (braidUnitUIso W₁) W₂).inv ≫ (tensorRightComp (braid (unitObj B) W₁) (runit W₁) W₂).inv))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((whiskerNatRight (braidNat E (𝟙 W₁)) (𝟙 W₂)).hom ▷ (runit W₁ ⊗ₘ 𝟙 W₂))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (((𝟙 W₁ ⊗ₘ E) ⊗ₘ 𝟙 W₂) ◁ (middleTwoUnitor W₁ W₂).hom))) ⊗≫ assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ ((assocNat (𝟙 W₁) E (𝟙 W₂)).hom ▷ (𝟙 W₁ ⊗ₘ lunit W₂)))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((𝟙 W₁ ⊗ₘ (E ⊗ₘ 𝟙 W₂)) ◁ ((tlWhisk W₁ (braidUnitUIso W₂)).inv ≫ (tensorLeftComp W₁ (braid (unitObj B) W₂) (runit W₂)).inv))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ◁ ((braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ◁ (assoc W₁ (Y₁ ⊗ Y₂) W₂ ◁ ((whiskerNatLeft (𝟙 W₁) (braidNat E (𝟙 W₂))).hom ▷ (𝟙 W₁ ⊗ₘ runit W₂))))) ⊗≫
      assocInv Y₁ Y₂ (W₁ ⊗ W₂) ◁ (((assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂)) ◁ (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂)).hom ≫ (𝟙 _ ⊗≫ (assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (Y₁ ⊗ Y₂) W₂) ◁ ((𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ◁ (assocCounit W₁ W₂ (Y₁ ⊗ Y₂)).inv) ⊗≫ (hexRVar₁ (Y₁ ⊗ Y₂) W₁ W₂).inv ▷ assoc W₁ W₂ (Y₁ ⊗ Y₂) ⊗≫ 𝟙 _ : assocInv (Y₁ ⊗ Y₂) W₁ W₂ ≫ (braid (Y₁ ⊗ Y₂) W₁ ⊗ₘ 𝟙 W₂) ≫ assoc W₁ (Y₁ ⊗ Y₂) W₂ ≫ (𝟙 W₁ ⊗ₘ braid (Y₁ ⊗ Y₂) W₂) ⟶ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Y₁ ⊗ Y₂)) ▷ (𝟙 W₁ ⊗ₘ ((𝟙 W₂ ⊗ₘ E) ≫ runit W₂))) ≫ (braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (Y₁ ⊗ Y₂)) ◁ (tensorLeftComp W₁ (𝟙 W₂ ⊗ₘ E) (runit W₂)).inv) ⊗≫
      (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ ((assocNat (𝟙 W₁) (𝟙 W₂) E).inv ▷ (𝟙 W₁ ⊗ₘ runit W₂)) ⊗≫ (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ (((𝟙 W₁ ⊗ₘ 𝟙 W₂) ⊗ₘ E) ◁ (rightTwoUnitor W₁ W₂).inv) ⊗≫
      (assocInv Y₁ Y₂ (W₁ ⊗ W₂) ≫ braid (Y₁ ⊗ Y₂) (W₁ ⊗ W₂)) ◁ ((tensorIdLeft W₁ W₂ E).hom ▷ (runit (W₁ ⊗ W₂))) ⊗≫ 𝟙 _
  · bicategory
  rw [whisker_exchange]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_hom_inv, Category.comp_id]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
