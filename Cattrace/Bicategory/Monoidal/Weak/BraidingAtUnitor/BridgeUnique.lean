import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.BridgeForms
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor.UnitFaithful

/-!
# The bridge of the weak unit leaves, regions (U-L), (U-R): at a unit object the bridge determines one of its two cells

Part module of the family of the weak unit leaves (owner of the bridge: G3 hand KT; this module: G3 hand TT, 2026-12-02; statements
typed by KT, `lean/.sandbox/G3/unit_leaves_KT/scratch/P1Cut.lean` 1f3dab6d). Nodes `lem_braiding_naturality_unitor_bridge_weak`,
`lem_braiding_naturality_unitor_lunit_first_weak`, `lem_braiding_naturality_runit_weak`.

`UnitBridge X Z W n m` (`BridgeForms`) relates a candidate `n` for `b_{(R_X,U_W)}` and a candidate `m` for `b_{(L_Z,U_W)}`. At
`X = I` it determines `m` (`unitBridge_lunit_unique`), at `Z = I` it determines `n` (`unitBridge_runit_unique`): these are the two
cancellations by which the outputs of the family follow from the bridge.

**Proof.** In `UnitBridge` the candidate `m` enters once, as `whiskerNatLeft (𝟙 X) m` whiskered by `a_{X,I⊗Z,W}` on the left and by
`a•_{X,W,Z} ⊙ (b_{X,W} ⊗ U_Z) ⊙ a_{W,X,Z}` on the right, inside `braidNatFstLeftForm`, between 2-isomorphisms; `n` enters once, as
`whiskerNatRight n (𝟙 Z)` under `a•_{X,I,Z} ⊗ U_W` and then under three left whiskerings and one right whiskering by associators and a
tensored braiding, inside `braidNatFstRightForm`. The 2-isomorphisms in front and behind cancel (`cancel_epi`, `cancel_mono`); a
whiskering by an equivalence is injective on 2-cells (landed `whiskerLeft_injective_of_counit`, `whiskerRight_injective_of_counit`,
with the counits of `a`, of `b` and of their tensors and composites); and at the unit object `U_I ⊗ −`, `− ⊗ U_I` are injective on
squares (KT's `whiskerNatLeft_unit_injective`, `whiskerNatRight_unit_injective`, module `UnitFaithful`).

**The class.** `BraidedMonoidalBicategoryHexStructWeak`, the class of the two forms: no axiom of the braiding is used.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- REGION (U-L): at `X = I` the bridge determines `m` (every other cell of `braidNatFstLeftForm` is invertible; then (C-L)). -/
theorem unitBridge_lunit_unique {Z W : B} {n : _} {m m' : _} (h : UnitBridge (unitObj B) Z W n m) (h' : UnitBridge (unitObj B) Z W n m') :
    m = m' := by
  -- the two right sides of the bridge agree; the cells in front of and behind the form are isomorphisms
  have e := Eq.trans (Eq.symm h) h'
  have e₁ := (cancel_mono _).mp ((cancel_epi _).mp e)
  -- inside the form: the cells in front of and behind the step of `m` are isomorphisms
  simp only [braidNatFstLeftForm, bicategoricalComp, cancel_epi] at e₁
  have e₂ := (cancel_mono _).mp e₁
  -- whiskering by `a_{I,I⊗Z,W}` on the left and by `a•_{I,W,Z} ⊙ (b_{I,W} ⊗ U_Z) ⊙ a_{W,I,Z}` on the right is injective
  have e₃ := whiskerLeft_injective_of_counit (assocCounit (unitObj B) (unitObj B ⊗ Z) W) e₂
  have e₄ := whiskerRight_injective_of_counit
    (compCounit₂ (compCounit₂ (assocUnit W (unitObj B) Z).symm (whiskerRightEquivCounit (braidUnit (unitObj B) W).symm Z))
      (assocCounit (unitObj B) W Z)) e₃
  -- `U_I ⊗ −` is injective on squares
  exact whiskerNatLeft_unit_injective e₄

/-- REGION (U-R): at `Z = I` the bridge determines `n` (every other cell of `braidNatFstRightForm` is invertible; then (C-R)). -/
theorem unitBridge_runit_unique {X W : B} {n n' : _} {m : _} (h : UnitBridge X (unitObj B) W n m) (h' : UnitBridge X (unitObj B) W n' m) :
    n = n' := by
  -- the two left sides of the bridge agree; the cells in front of and behind the form are isomorphisms
  have e := Eq.trans h (Eq.symm h')
  simp only [cancel_epi] at e
  have e₁ := (cancel_mono _).mp e
  -- whiskering by `a•_{X,I,I} ⊗ U_W` on the left is injective
  have e₂ := whiskerLeft_injective_of_counit (whiskerRightEquivCounit (assocUnit X (unitObj B) (unitObj B)).symm W) e₁
  -- inside the form: the cells in front of and behind the step of `n` are isomorphisms
  simp only [braidNatFstRightForm, bicategoricalComp, cancel_epi] at e₂
  have e₃ := (cancel_mono _).mp e₂
  -- the three left whiskerings (`a_{X⊗I,I,W}`, `U_{X⊗I} ⊗ b_{I,W}`, `a•_{X⊗I,W,I}`) and the right whiskering by `a_{W,X,I}` are injective
  have e₄ := whiskerLeft_injective_of_counit (assocCounit (X ⊗ unitObj B) (unitObj B) W) e₃
  have e₅ := whiskerLeft_injective_of_counit (whiskerLeftEquivCounit (X ⊗ unitObj B) (braidCounit (unitObj B) W)) e₄
  have e₆ := whiskerLeft_injective_of_counit (assocUnit (X ⊗ unitObj B) W (unitObj B)).symm e₅
  have e₇ := whiskerRight_injective_of_counit (assocUnit W X (unitObj B)).symm e₆
  -- `− ⊗ U_I` is injective on squares
  exact whiskerNatRight_unit_injective e₇

end Cattrace.BraidedMonoidalBicategory
