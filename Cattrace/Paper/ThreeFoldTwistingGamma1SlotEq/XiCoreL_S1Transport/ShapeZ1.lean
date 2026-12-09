import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxAcrossCross

/-! # `XiCoreL_S1Transport.ShapeZ1`: the Z shape (piece A), part 1 — the middle of the brick as a transport along the sink

G1 worker (Z taker), 2026-10-27. Prefix `xcLS1_tz_`. No `sorry`. Pieces of `Shapes_stmt.xcLS1_t_Z_sq`.

The three middle squares of `sinkAcrossZF F Z W T E E'` (`a•`, `b ▷ T`, `a` at the sink `sinkAtF F Z = a• ⊙ ((F ⊗ U_Z) ⊙ L_Z)` in the FIRST
argument) are `Word.transport (sinkAtF F Z)` of the three letters of the block template with the bundle as the hole (`rfl`). Along the sink's
three factors the transport splits (`Word.transport_comp`) into the `a•`-transport (bookkeeping), the `(F ⊗ U_Z)`-transport and the
`L_Z`-transport, through the composition constraints `Obj.homComp`; the hole's 1-cell is conjugated by an iso on the hole with
`Word.transport_natural` (`F ⊗ U_Z ≅ F ⊗ eZ`, `L_Z ≅ (U_I ⊗ eZ) ⊙ L_Z`), and the idle rest `U_T` is made `eT` square by square
(`assocInvNat_natural`, `whiskerNatRight_conj_strand`, `assocNat_natural`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

/-! ### The hole-words of the middle -/

/-- The hole: the bundle's position, carrying the sink. -/
abbrev xcLS1_tz_h : Obj (Option B) := Obj.atom (none : Option B)

/-- A 0-cell of `B` as a hole-free atom. -/
abbrev xcLS1_tz_z (X : B) : Obj (Option B) := Obj.atom (some X)

section Letters
variable (W : B) (T : Obj B)

/-- `a•(h, W, T)`. -/
abbrev xcLS1_tz_ℓ₃ := Word.assocInv (xcLS1_tz_h (B := B)) (xcLS1_tz_z W) (xcLS1_tz_z T.eval)
/-- `b(h, W) ▷ T`. -/
abbrev xcLS1_tz_ℓ₄ := Word.whiskerR (Word.braid (xcLS1_tz_h (B := B)) (xcLS1_tz_z W)) (xcLS1_tz_z T.eval)
/-- `a(W, h, T)`. -/
abbrev xcLS1_tz_ℓ₅ := Word.assoc (xcLS1_tz_z W) (xcLS1_tz_h (B := B)) (xcLS1_tz_z T.eval)

end Letters

section Transport
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : Obj B)

/-- The three middle squares of the brick are the transports of the three letters along the sink (by definition). -/
theorem xcLS1_tz_mid₃ (W : B) (T : Obj B) :
    assocInvNat (sinkAtF F Z.eval) (𝟙 W) (𝟙 T.eval) = Word.transport (sinkAtF F Z.eval) (xcLS1_tz_ℓ₃ W T) := rfl
theorem xcLS1_tz_mid₄ (W : B) (T : Obj B) :
    whiskerNatRight (braidNat (sinkAtF F Z.eval) (𝟙 W)) (𝟙 T.eval) = Word.transport (sinkAtF F Z.eval) (xcLS1_tz_ℓ₄ W T) := rfl
theorem xcLS1_tz_mid₅ (W : B) (T : Obj B) :
    assocNat (𝟙 W) (sinkAtF F Z.eval) (𝟙 T.eval) = Word.transport (sinkAtF F Z.eval) (xcLS1_tz_ℓ₅ W T) := rfl

/-- **The transport along the sink splits in three rows**: the `a•`-transport (bookkeeping), the `(F ⊗ U_Z)`-transport and the
`L_Z`-transport, between the composition constraints (`Word.transport_comp` twice). -/
theorem xcLS1_tz_transport_sink {s t : Obj (Option B)} (w : Word s t) :
    Word.transport (sinkAtF F Z.eval) w =
      whiskerRightIso (Obj.homComp (assocInv y₁ y₂ Z.eval) ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) s) _ ≪≫
        squarePaste (Word.transport (assocInv y₁ y₂ Z.eval) w)
          (whiskerRightIso (Obj.homComp (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) s) _ ≪≫
            squarePaste (Word.transport (F ⊗ₘ 𝟙 Z.eval) w) (Word.transport (lunit Z.eval) w) ≪≫
            whiskerLeftIso _ (Obj.homComp (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) t).symm) ≪≫
        whiskerLeftIso _ (Obj.homComp (assocInv y₁ y₂ Z.eval) ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) t).symm := by
  show Word.transport (assocInv y₁ y₂ Z.eval ≫ ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval)) w = _
  rw [Word.transport_comp, Word.transport_comp]

/-- The transport along `f'` is the transport along `f` conjugated on the strands by an iso `f ≅ f'` on the hole
(`Word.transport_natural`). -/
theorem xcLS1_tz_transport_conj {X X' : B} {f f' : X ⟶ X'} (e : f ≅ f') {s t : Obj (Option B)} (w : Word s t) :
    Word.transport f' w =
      whiskerRightIso (Obj.homMapIso e s).symm _ ≪≫ Word.transport f w ≪≫ whiskerLeftIso _ (Obj.homMapIso e t) := by
  have h := Word.transport_natural e.hom w
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_epi ((Obj.homMapIso e s).hom ▷ (w.fill X').eval)]
  rw [show (Obj.homMapIso e s).hom ▷ (w.fill X').eval ≫ (Word.transport f' w).hom = _ from h]
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rfl

end Transport

end

end TwoDualizableData

end Cattrace
