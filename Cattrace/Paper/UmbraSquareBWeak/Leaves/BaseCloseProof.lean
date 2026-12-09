import Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseClose
import Cattrace.Paper.UmbraSquareBWeak.TargetPassengersOfPassengers
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# The two readings of the target are the closing of the base word

Five theorems, proved, no `sorry` (proved by SHEAF G4 hand RF2, 2026-12-02): the two propositions of
`Cattrace.Paper.UmbraSquareBWeak.Leaves.BaseClose`, unchanged,

* `TwoDualizableData.tgtCloseSinkPass d X M : TgtCloseSinkPass d X M`,
* `TwoDualizableData.tgtCloseSourcePass d P g : TgtCloseSourcePass d P g`,

and three formal lemmas over an arbitrary bicategory (Mathlib only) of which they are instances:

* `syllepsis_crossings_cancel_abs` — for `ν : b ⊙ b' ≅ 𝟙`, `ν' : b' ⊙ b ≅ 𝟙`, crossing cells of a 1-cell `m` through `b` and through `b'`, their paste
  `S` (`hS`), the modification axiom of `ν` at `m` (`hsyl`) and the symmetry axiom relating `ν` and `ν'` (`hsym`): on `m ⊙ b ⊙ e`, "`m`
  through `b`, open `b' ⊙ b` by `ν'⁻¹`, `m` back through `b'`, close `b ⊙ b'` by `ν`" is the identity. One interchange.
* `tgtCloseSinkPass_abs` — `syllepsis_crossings_cancel_abs`, then the split `τ⁻¹` meets the merge `τ` with which the seam begins (`hseam`).
* `tgtCloseSourcePass_abs` — the split `τ⁻¹` meets the merge `τ` with which the seam begins; associators.

**The class.** The two theorems bind `SymmetricMonoidalBicategoryWeak`, the class of the statement module.

**Proof.** `tgtCloseSinkPass` is `tgtCloseSinkPass_abs` at `τ = tensorRightComp X M A*`, the two syllepses, the pseudonaturality cells
`braidNat M (𝟙 A*)`, `braidNat (𝟙 A*) M` of the braiding and `S = syllepsisSrcNat M (𝟙 A*)`
(`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`). Its hypotheses: `hS` holds by definition; `hsyl` is the class field
`syllepsis_naturality M (𝟙 A*)` of `SyllepticMonoidalBicategoryStructWeak`; `hsym` is the class field `syllepsis_symmetry A A*` of
`SymmetricMonoidalBicategoryWeak` (`Cattrace.Bicategory.Monoidal.Weak.Symmetric`); `hseam` — the seam `bigSqSeam` is the tensorator
merge followed by `bigSqBaseClose` — by the landed `tensorRightMerge_eq_tensorRightComp_hom`
(`Cattrace.Bicategory.Monoidal.TensorInterchange`) after unfolding the two cells. `tgtCloseSourcePass` is `tgtCloseSourcePass_abs` at
`τ = tensorRightComp P g A*`, with the same `hseam`.

**Source.** No document states them; they are used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.TargetPassengersTgt`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

/-! ### Formal lemmas (any bicategory) -/

/-- The cancellation behind `TgtCloseSinkPass` (any bicategory): with `S` the naturality cell of `b ⊙ b′` at `m` (`hS`), the
modification axiom of `ν` at `m` (`hsyl`) and the symmetry axiom relating `ν` and `ν′` (`hsym`), the composite "`m` through `b`, open
`b′ ⊙ b` by `ν′⁻¹`, `m` back through `b′`, close `b ⊙ b′` by `ν`" on `m ⊙ b ⊙ e` is the identity. One interchange. -/
theorem syllepsis_crossings_cancel_abs {B' : Type u} [Bicategory.{w, v} B'] {i x y : B'}
    {b' : y ⟶ x} {b : x ⟶ y} {e : y ⟶ i} {m : x ⟶ x} {lm : y ⟶ y}
    (ν : b ≫ b' ≅ 𝟙 x) (ν' : b' ≫ b ≅ 𝟙 y) (bnM : m ≫ b ≅ b ≫ lm) (bnM' : lm ≫ b' ≅ b' ≫ m)
    (S : m ≫ (b ≫ b') ≅ (b ≫ b') ≫ m)
    (hS : S.hom = (α_ m b b').inv ≫ bnM.hom ▷ b' ≫ (α_ b lm b').hom ≫ b ◁ bnM'.hom ≫ (α_ b b' m).inv)
    (hsyl : m ◁ ν.hom ≫ (ρ_ m).hom ≫ (λ_ m).inv = S.hom ≫ ν.hom ▷ m)
    (hsym : ν.hom ▷ b ≫ (λ_ b).hom = (α_ b b' b).hom ≫ b ◁ ν'.hom ≫ (ρ_ b).hom) :
    (α_ m b e).inv ≫ bnM.hom ▷ e ≫ (α_ b lm e).hom ≫
        b ◁ (lm ◁ ((λ_ e).inv ≫ ν'.inv ▷ e ≫ (α_ b' b e).hom) ≫ (α_ lm b' (b ≫ e)).inv ≫
          bnM'.hom ▷ (b ≫ e) ≫ (α_ b' m (b ≫ e)).hom) ≫
        (α_ b b' (m ≫ (b ≫ e))).inv ≫ ν.hom ▷ (m ≫ (b ≫ e)) ≫ (λ_ (m ≫ (b ≫ e))).hom =
      𝟙 (m ≫ (b ≫ e)) := by
  have hsym' : b ◁ ν'.inv ≫ (α_ b b' b).inv ≫ ν.hom ▷ b = (ρ_ b).hom ≫ (λ_ b).inv := by
    have h1 : (α_ b b' b).inv ≫ ν.hom ▷ b ≫ (λ_ b).hom = b ◁ ν'.hom ≫ (ρ_ b).hom := by
      rw [hsym, Iso.inv_hom_id_assoc]
    calc b ◁ ν'.inv ≫ (α_ b b' b).inv ≫ ν.hom ▷ b
        = b ◁ ν'.inv ≫ ((α_ b b' b).inv ≫ ν.hom ▷ b ≫ (λ_ b).hom) ≫ (λ_ b).inv := by simp
      _ = _ := by rw [h1]; simp
  calc _ = 𝟙 _ ⊗≫ (bnM.hom ▷ (𝟙 y ≫ e) ≫ (b ≫ lm) ◁ (ν'.inv ▷ e)) ⊗≫ b ◁ (bnM'.hom ▷ (b ≫ e)) ⊗≫
          ν.hom ▷ (m ≫ (b ≫ e)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((m ≫ b) ◁ (ν'.inv ▷ e) ≫ bnM.hom ▷ ((b' ≫ b) ≫ e)) ⊗≫ b ◁ (bnM'.hom ▷ (b ≫ e)) ⊗≫
          ν.hom ▷ (m ≫ (b ≫ e)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (m ≫ b) ◁ (ν'.inv ▷ e) ⊗≫
          (((α_ m b b').inv ≫ bnM.hom ▷ b' ≫ (α_ b lm b').hom ≫ b ◁ bnM'.hom ≫ (α_ b b' m).inv) ≫
            ν.hom ▷ m) ▷ (b ≫ e) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (m ≫ b) ◁ (ν'.inv ▷ e) ⊗≫ (m ◁ ν.hom ≫ (ρ_ m).hom ≫ (λ_ m).inv) ▷ (b ≫ e) ⊗≫ 𝟙 _ := by
        rw [← hS, ← hsyl]
    _ = 𝟙 _ ⊗≫ m ◁ ((b ◁ ν'.inv ≫ (α_ b b' b).inv ≫ ν.hom ▷ b) ▷ e) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hsym']; bicategory

/-- The formal content of `TgtCloseSinkPass` (any bicategory): `syllepsis_crossings_cancel_abs`, then the split `τ⁻¹` meets the merge `τ` of the
seam (`hseam`). -/
theorem tgtCloseSinkPass_abs {B' : Type u} [Bicategory.{w, v} B'] {i x y : B'}
    {es : i ⟶ y} {b' : y ⟶ x} {b : x ⟶ y} {e : y ⟶ i} {f m fm : x ⟶ x} {lm : y ⟶ y} {tgt : i ⟶ i}
    (τ : f ≫ m ≅ fm) (ν : b ≫ b' ≅ 𝟙 x) (ν' : b' ≫ b ≅ 𝟙 y) (bnM : m ≫ b ≅ b ≫ lm) (bnM' : lm ≫ b' ≅ b' ≫ m)
    (S : m ≫ (b ≫ b') ≅ (b ≫ b') ≫ m)
    (cl : (es ≫ b') ≫ (fm ≫ (b ≫ e)) ⟶ tgt) (seam : es ≫ (b' ≫ (f ≫ (m ≫ (b ≫ e)))) ⟶ tgt)
    (hS : S.hom = (α_ m b b').inv ≫ bnM.hom ▷ b' ≫ (α_ b lm b').hom ≫ b ◁ bnM'.hom ≫ (α_ b b' m).inv)
    (hsyl : m ◁ ν.hom ≫ (ρ_ m).hom ≫ (λ_ m).inv = S.hom ≫ ν.hom ▷ m)
    (hsym : ν.hom ▷ b ≫ (λ_ b).hom = (α_ b b' b).hom ≫ b ◁ ν'.hom ≫ (ρ_ b).hom)
    (hseam : seam = 𝟙 _ ⊗≫ es ◁ (b' ◁ (τ.hom ▷ (b ≫ e))) ⊗≫ cl) :
    (es ≫ b') ◁ (τ.inv ▷ (b ≫ e) ≫ (α_ f m (b ≫ e)).hom ≫
          f ◁ ((α_ m b e).inv ≫ bnM.hom ▷ e ≫ (α_ b lm e).hom)) ≫
        (es ≫ b') ◁ (f ◁ (b ◁ (lm ◁ ((λ_ e).inv ≫ ν'.inv ▷ e ≫ (α_ b' b e).hom) ≫ (α_ lm b' (b ≫ e)).inv ≫
          bnM'.hom ▷ (b ≫ e) ≫ (α_ b' m (b ≫ e)).hom))) ≫
        (α_ es b' (f ≫ (b ≫ (b' ≫ (m ≫ (b ≫ e)))))).hom ≫
        es ◁ (b' ◁ (f ◁ ((α_ b b' (m ≫ (b ≫ e))).inv ≫ ν.hom ▷ (m ≫ (b ≫ e)) ≫ (λ_ (m ≫ (b ≫ e))).hom))) ≫
        seam = cl := by
  have hΨ := syllepsis_crossings_cancel_abs (e := e) ν ν' bnM bnM' S hS hsyl hsym
  subst hseam
  calc _ = 𝟙 _ ⊗≫ es ◁ (b' ◁ (τ.inv ▷ (b ≫ e))) ⊗≫
          es ◁ (b' ◁ (f ◁ ((α_ m b e).inv ≫ bnM.hom ▷ e ≫ (α_ b lm e).hom ≫
            b ◁ (lm ◁ ((λ_ e).inv ≫ ν'.inv ▷ e ≫ (α_ b' b e).hom) ≫ (α_ lm b' (b ≫ e)).inv ≫
              bnM'.hom ▷ (b ≫ e) ≫ (α_ b' m (b ≫ e)).hom) ≫
            (α_ b b' (m ≫ (b ≫ e))).inv ≫ ν.hom ▷ (m ≫ (b ≫ e)) ≫ (λ_ (m ≫ (b ≫ e))).hom))) ⊗≫
          es ◁ (b' ◁ (τ.hom ▷ (b ≫ e))) ⊗≫ cl := by
        bicategory
    _ = 𝟙 _ ⊗≫ es ◁ (b' ◁ ((τ.inv ≫ τ.hom) ▷ (b ≫ e))) ⊗≫ cl := by
        rw [hΨ]; bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]; bicategory

/-- The formal content of `TgtCloseSourcePass` (any bicategory): the split `τ⁻¹` meets the merge `τ` of the seam (`hseam`);
associators. -/
theorem tgtCloseSourcePass_abs {B' : Type u} [Bicategory.{w, v} B'] {i x y : B'}
    {es : i ⟶ y} {b' : y ⟶ x} {b : x ⟶ y} {e : y ⟶ i} {p g pg : x ⟶ x} {tgt : i ⟶ i}
    (τ : p ≫ g ≅ pg)
    (cl : (es ≫ b') ≫ (pg ≫ (b ≫ e)) ⟶ tgt) (seam : es ≫ (b' ≫ (p ≫ (g ≫ (b ≫ e)))) ⟶ tgt)
    (hseam : seam = 𝟙 _ ⊗≫ es ◁ (b' ◁ (τ.hom ▷ (b ≫ e))) ⊗≫ cl) :
    (es ≫ b') ◁ (τ.inv ▷ (b ≫ e) ≫ (α_ p g (b ≫ e)).hom) ≫ (α_ (es ≫ b') p (g ≫ (b ≫ e))).inv ≫
        (α_ es b' p).hom ▷ (g ≫ (b ≫ e)) ≫ (α_ es (b' ≫ p) (g ≫ (b ≫ e))).hom ≫
        es ◁ (α_ b' p (g ≫ (b ≫ e))).hom ≫ seam = cl := by
  subst hseam
  calc _ = 𝟙 _ ⊗≫ es ◁ (b' ◁ ((τ.inv ≫ τ.hom) ▷ (b ≫ e))) ⊗≫ cl := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]; bicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- **The sink reading of the target is the closing of the base word**: `TgtCloseSinkPass d X M` holds. Steps: the text of
`syllepsisSrcNat M (𝟙 A*)` (`rfl`), `syllepsis_naturality M (𝟙 A*)` (once), `syllepsis_symmetry A A*` (once), one interchange,
`tensorRightMerge_eq_tensorRightComp_hom`, `Iso.inv_hom_id` of the tensorator (`tgtCloseSinkPass_abs`). -/
theorem tgtCloseSinkPass (X M : A ⟶ A) : TgtCloseSinkPass d X M := by
  have hsyl := SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (B := B) M (𝟙 d.dual)
  have hsym := SymmetricMonoidalBicategoryWeak.syllepsis_symmetry (B := B) A d.dual
  unfold TgtCloseSinkPass
  simp only [ShadowEvents.shPassSnk, bigSqSnkNu, ShadowEventsUpper.nuOpen, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  refine tgtCloseSinkPass_abs (tensorRightComp X M d.dual) (syllepsis A d.dual) (syllepsis d.dual A)
    (braidNat M (𝟙 d.dual)) (braidNat (𝟙 d.dual) M) (syllepsisSrcNat M (𝟙 d.dual)) _ _ rfl hsyl hsym ?hseam
  case hseam =>
    unfold bigSqSeam bigSqBaseClose
    rw [tensorRightMerge_eq_tensorRightComp_hom]
    bicategory

/-- **The source reading of the target is the closing of the base word**: `TgtCloseSourcePass d P g` holds. Steps:
`tensorRightMerge_eq_tensorRightComp_hom`, `Iso.inv_hom_id` of the tensorator, coherence (`tgtCloseSourcePass_abs`). -/
theorem tgtCloseSourcePass (P g : A ⟶ A) : TgtCloseSourcePass d P g := by
  unfold TgtCloseSourcePass
  simp only [ShadowEvents.shPassSrc, bigSqSeamAssoc, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  refine tgtCloseSourcePass_abs (tensorRightComp P g d.dual) _ _ ?hseam
  case hseam =>
    unfold bigSqSeam bigSqBaseClose
    rw [tensorRightMerge_eq_tensorRightComp_hom]
    bicategory

end TwoDualizableData

end Cattrace
