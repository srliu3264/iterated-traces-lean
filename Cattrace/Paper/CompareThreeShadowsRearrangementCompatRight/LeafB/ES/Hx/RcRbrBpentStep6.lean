import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.LeafB.ES.KC.P33
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BridgeB.PentStage
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafCasts2
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcR_sideB_leaf: the bridged κ-square of the cast step `rcRbrBpentStep6` (G3 RESIDUES for G4's designer; BRIDGE_SPECS_rcR_sideB_leaf.md,
G3_rcR_sideB_hex_bridges.md §rcRbrBpentStep6)

The step carries the sink `C7` across the crossing `G2b` (`sinkAcrossCrossBottom`, a cast). κ(w) = `kL23` is EMPTY (κ fixes the word before the
step: `C7` is blocked behind `G2b`, `G1`); κ(w′) = `kL24` carries `C7` across `G1` (step 1, a cast) and then past `E6` (step 2, the Σ `Σ(E6, C7)`,
`sinkBottomPast` backwards). The two κ-ends differ by that one Σ, so no `castEnd` exists. The bridge is the two casts — the step (`isCast_rcRbrBpentStep6`, XiLeafCasts2, landed) and κ(w′)'s
step 1 (`kL24Step1_isCast`, KC) — as one `eqToIso` (the step's cast carried to the κ-position, `rcRbrBpentStep6_aux_hW : kL23Word0 = kL24Word1`) followed by κ(w′)'s Σ
`kL24Step2`; the hex square `step ≫ κ(w′) = κ(w) ≫ Bridge` is then the cast equation `step ≫ κ(w′)₁ = eqToHom hW` (`IsCast.ext`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcRSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The step's cast carried to the κ-position: κ(w)'s end word (κ fixes `w`) equals κ(w′)'s word after its first step (`C7` across `G1`, a cast:
`kL24Step1_isCast`). -/
theorem rcRbrBpentStep6_aux_hW (d : TwoDualizableData A) (M N P : A ⟶ A) : kL23Word0 d M N P = kL24Word1 d M N P :=
  (isCast_rcRbrBpentStep6 d M N P).choose.trans (kL24Step1_isCast d M N P).choose

/-- **The bridge of `rcRbrBpentStep6`**: the two casts (the step; `C7` across `G1`) as one `eqToIso`, then κ(w′)'s Σ `Σ(E6, C7)` (its step 2). -/
noncomputable def Bridge_rcRbrBpentStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL23Word0 d M N P ≅ kL24Word2 d M N P :=
  eqToIso (rcRbrBpentStep6_aux_hW d M N P) ≪≫ kL24Step2 d M N P

/-- **The bridged κ-square of `rcRbrBpentStep6`**: the step followed by κ(w′) equals κ(w) (empty) followed by the bridge — the cast equation
`step ≫ κ(w′)₁ = eqToHom hW` under the common Σ `kL24Step2`. -/
@[reassoc] theorem hex_rcRbrBpentStep6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrBpentStep6 d M N P).hom ≫ (kL24C d M N P).hom = (kL23C d M N P).hom ≫ (Bridge_rcRbrBpentStep6 d M N P).hom := by
  simp only [kL24C, kL23C, Bridge_rcRbrBpentStep6, Iso.trans_hom, Iso.refl_hom, eqToIso.hom, Category.id_comp, ← Category.assoc]
  congr 1
  exact IsCast.ext (IsCast.comp (isCast_rcRbrBpentStep6 d M N P) (kL24Step1_isCast d M N P)) (IsCast.eqToHom _)

end

end RcRSideBLeaf

end TwoDualizableData

end Cattrace
