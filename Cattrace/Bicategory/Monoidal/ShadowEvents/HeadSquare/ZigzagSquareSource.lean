import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# The source slide `Cattrace.ZigzagBraided.zbSrcSnk Y −` and the tensorator at a composite source

Three definitions and two theorems, proved, no `sorry` (proved by SHEAF G3 hand TT for G4, 2026-12-02). No event relation, no
syllepsis. `I` is the unit 0-cell, `U_Y` the identity 1-cell, `b` the braiding, `L•_Y`, `R•_Y` the adjoint inverses of the unitors.
`IsModif n n' θ θ'` (`Cattrace.Bicategory.ComponentModification`) is the modification axiom at one 1-cell, `x ◁ θ ≫ n'.hom = n.hom ≫ θ' ▷ y`,
for squares `n : x ≫ s ≅ t ≫ y`, `n' : x ≫ s' ≅ t' ≫ y`; `compNat` pastes two squares; `idNat` is the square of an identity.

For a source `c : I ⟶ Z` and a 1-cell `g : Z ⟶ Z₁` (in the zigzag square of the head square: `g = U_{S'} ⊗ N`, the box read into the
source), along the identity of the strand `Y` on the left and `g ⊗ U_Y` on the right:

* `zbSrcNat Y c g : U_{Y⊗I} ⊙ (U_Y ⊗ (c ⊙ g)) ≅ (U_Y ⊗ c) ⊙ (U_Y ⊗ g)` and
  `zbSrcSnkNat Y c g : U_{I⊗Y} ⊙ ((c ⊙ g) ⊗ U_Y) ≅ (c ⊗ U_Y) ⊙ (g ⊗ U_Y)` — the squares of the two letters that hold the source: a left
  unitor and the inverse of the tensorator (`tensorLeftComp Y c g`, `tensorRightComp c g Y`);
* **`zbSrcSnk_isModif Y c g`** — the source slide `zbSrcSnk Y c : R•_Y ⊙ ((U_Y ⊗ c) ⊙ b_{Y,Z}) ≅ L•_Y ⊙ (c ⊗ U_Y)`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) at the composite source `c ≫ g` against the slide at `c`:
  `IsModif` from the pasting of the squares of `R•_Y`, of `U_Y ⊗ −` (`zbSrcNat`) and of the braiding (`braidNat (𝟙 Y) g`) to the pasting
  of the squares of `L•_Y` and of `− ⊗ U_Y` (`zbSrcSnkNat`). The unit cell `braidUnitInvZeta Y : R•_Y ⊙ b_{Y,I} ≅ L•_Y` is the same cell on
  both sides;
* `zbSrcBraidedNat Y c q : U_{I⊗Y} ⊙ (((c ⊙ g) ⊙ β₁) ⊗ U_Y) ≅ ((c ⊙ β) ⊗ U_Y) ⊙ (h ⊗ U_Y)`, for a square `q : g ≫ β₁ ≅ β ≫ h` — a left unitor, the
  2-isomorphism `α ; (c ◁ q) ; α⁻¹` under `− ⊗ U_Y`, and the inverse of the tensorator `tensorRightComp (c ≫ β) h Y`;
* **`zbSrcTensor_isModif Y c q`** — the tensorator `tensorRightComp (c ≫ g) β₁ Y` against `tensorRightComp c β Y`: `IsModif` from the
  pasting of `zbSrcSnkNat Y c g` and `whiskerNatRight q (𝟙 Y)` to `zbSrcBraidedNat Y c q`. In the zigzag square `q` is `braidNat (𝟙 S') N`,
  the box through the pair crossing.

**The class and the namespace.** Both theorems bind `SymmetricMonoidalBicategoryWeak`, the class over which `zbSrcSnk` is typed; the
facts used are the landed ones named below. Every declaration of the module is in the namespace `Cattrace.ZigzagBraided`.

**Proof.** `zbSrcSnk_isModif`: the pseudonaturality of the braiding at a composite, `braidNat_id_comp_weak`
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a`), unfolded by `squarePaste_hom`
(`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`); the unit cell `braidUnitInvZeta Y` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`)
satisfies the axiom between the squares of identities by coherence; the three factors of `zbSrcSnk` are composed by `IsModif.trans`,
`IsModif.whiskerLeft`, `IsModif.associator_inv`, `IsModif.whiskerRight`. `zbSrcTensor_isModif`: the coherence of the tensorators of
`− ⊗ U_Y` — `whiskerNatRight_id_eq_trWhisk`, `trWhisk_trans_weak`, `trWhisk_whiskerLeftIso_weak`, `trWhisk_symm_weak`,
`trWhisk_associator_weak` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1`) — and the naturality of the
left unitor.

**Source.** No document states them; they are the pseudonaturality of the braiding and the pseudofunctoriality of `− ⊗ U_Y` at a
composite, in the form of the modification calculus.

**The consumer.** `Cattrace.ZigzagBraided.zigzagBraidedSnkGen_isModif` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquareBox`).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {Z Z₁ : B} (Y : B) (c : unitObj B ⟶ Z) (g : Z ⟶ Z₁)

/-- The square of the source letter `U_Y ⊗ c` at a composite source: `U ⊙ (U_Y ⊗ (c ⊙ g)) ≅ (U_Y ⊗ c) ⊙ (U_Y ⊗ g)`. -/
def zbSrcNat : 𝟙 (Y ⊗ unitObj B) ≫ (𝟙 Y ⊗ₘ (c ≫ g)) ≅ (𝟙 Y ⊗ₘ c) ≫ (𝟙 Y ⊗ₘ g) :=
  λ_ _ ≪≫ (tensorLeftComp Y c g).symm

/-- The square of the source letter `c ⊗ U_Y` at a composite source: `U ⊙ ((c ⊙ g) ⊗ U_Y) ≅ (c ⊗ U_Y) ⊙ (g ⊗ U_Y)`. -/
def zbSrcSnkNat : 𝟙 (unitObj B ⊗ Y) ≫ ((c ≫ g) ⊗ₘ 𝟙 Y) ≅ (c ⊗ₘ 𝟙 Y) ≫ (g ⊗ₘ 𝟙 Y) :=
  λ_ _ ≪≫ (tensorRightComp c g Y).symm

/-- **The source slide at a composite source**: `zbSrcSnk Y (c ≫ g)` against `zbSrcSnk Y c`, between the squares of the letters
`R•_Y`, `U_Y ⊗ −`, `b_{Y,−}` and `L•_Y`, `− ⊗ U_Y`. -/
theorem zbSrcSnk_isModif :
    IsModif (compNat (idNat (runitInv Y)).symm (compNat (zbSrcNat Y c g) (braidNat (𝟙 Y) g)))
      (compNat (idNat (lunitInv Y)).symm (zbSrcSnkNat Y c g))
      (zbSrcSnk Y (c ≫ g)).hom (zbSrcSnk Y c).hom := by
  have h1 : IsModif (compNat (zbSrcNat Y c g) (braidNat (𝟙 Y) g))
      (compNat (idNat (braid Y (unitObj B))).symm (zbSrcSnkNat Y c g))
      (braidNat (𝟙 Y) (c ≫ g)).hom (braidNat (𝟙 Y) c).hom := by
    unfold IsModif zbSrcNat zbSrcSnkNat
    rw [← cancel_mono ((α_ _ _ _).hom ≫ braid Y (unitObj B) ◁ (tensorRightComp c g Y).hom), braidNat_id_comp_weak Y c g]
    simp only [compNat_hom, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, idNat_inv, Category.assoc, whiskerLeft_comp, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom,
      Category.comp_id]
    bicategory
  have h2 : IsModif (compNat (idNat (runitInv Y)).symm (idNat (braid Y (unitObj B))).symm) (idNat (lunitInv Y)).symm
      (braidUnitInvZeta Y).hom (braidUnitInvZeta Y).hom := by
    unfold IsModif
    simp only [compNat_hom, Iso.symm_hom, idNat_inv]
    bicategory
  unfold zbSrcSnk
  exact IsModif.trans (h1.whiskerLeft (idNat (runitInv Y)).symm)
    (IsModif.trans (IsModif.associator_inv _ _ _) (h2.whiskerRight (zbSrcSnkNat Y c g)))

variable {Y c g} {V V₁ : B} {β₁ : Z₁ ⟶ V₁} {β : Z ⟶ V} {h : V ⟶ V₁}

/-- The square of the letter `(c ⊙ β) ⊗ U_Y` at a composite source followed by a square `q : g ⊙ β₁ ≅ β ⊙ h`. -/
def zbSrcBraidedNat (Y : B) (c : unitObj B ⟶ Z) (q : g ≫ β₁ ≅ β ≫ h) :
    𝟙 (unitObj B ⊗ Y) ≫ (((c ≫ g) ≫ β₁) ⊗ₘ 𝟙 Y) ≅ ((c ≫ β) ⊗ₘ 𝟙 Y) ≫ (h ⊗ₘ 𝟙 Y) :=
  λ_ _ ≪≫ trWhisk (α_ c g β₁ ≪≫ whiskerLeftIso c q ≪≫ (α_ c β h).symm) Y ≪≫ (tensorRightComp (c ≫ β) h Y).symm

/-- **The tensorator at a composite source**: `tensorRightComp (c ≫ g) β₁ Y` against `tensorRightComp c β Y` along a square
`q : g ≫ β₁ ≅ β ≫ h` — the coherence of the tensorators of `− ⊗ U_Y`. -/
theorem zbSrcTensor_isModif (Y : B) (c : unitObj B ⟶ Z) (q : g ≫ β₁ ≅ β ≫ h) :
    IsModif (compNat (zbSrcSnkNat Y c g) (whiskerNatRight q (𝟙 Y))) (zbSrcBraidedNat Y c q)
      (tensorRightComp (c ≫ g) β₁ Y).hom (tensorRightComp c β Y).hom := by
  unfold IsModif zbSrcBraidedNat zbSrcSnkNat
  simp only [whiskerNatRight_id_eq_trWhisk, trWhisk_trans_weak, trWhisk_whiskerLeftIso_weak, trWhisk_symm_weak,
    trWhisk_associator_weak]
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]
  bicategory

end Cattrace.ZigzagBraided
