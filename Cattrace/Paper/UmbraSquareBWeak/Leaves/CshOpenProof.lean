import Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpen
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The two heads of `κ_csh` are the opening of the word of `csh` by the syllepsis

Four theorems, proved, no `sorry` (proved by SHEAF G4 hand RF2, 2026-12-02): the two propositions of
`Cattrace.Paper.UmbraSquareBWeak.Leaves.CshOpen`, unchanged,

* `TwoDualizableData.cshOpenSinkPass d f g : CshOpenSinkPass d f g`,
* `TwoDualizableData.cshOpenSourcePass d f g : CshOpenSourcePass d f g`,

and two formal lemmas over an arbitrary bicategory (Mathlib only) of which they are instances. There `τ : f ⊙ g ≅ fg` stands for the
tensorator, `ν : b ⊙ b' ≅ 𝟙` for the syllepsis, and the head is the split `τ⁻¹` followed by `ν⁻¹` at the gap between `f` and `g`
(`hhead`):

* `cshOpenSinkPass_abs` — with crossing cells `bn1`, `bn2` of `g` through `b'` and through `b`, their paste `S` (`hS`) and the
  modification axiom of `ν` at `g` (`hsyl`): the head, the two crossings inverted and the merge `τ` compose to `ν⁻¹` behind the box
  `fg`. The pair `b ⊙ b'` inserted at the gap is carried through `g`; one interchange.
* `cshOpenSourcePass_abs` — for an arbitrary 2-cell `W` behind the box: the head, `W`, `ν` on the pair behind `f` and the merge `τ`
  compose to `W` behind the box `fg`. Two interchanges, `ν⁻¹ ; ν = 1`, `τ⁻¹ ; τ = 1`.

**The class.** The two theorems bind `SymmetricMonoidalBicategoryWeak`, the class of the statement module.

**Proof.** `cshOpenSinkPass` is `cshOpenSinkPass_abs` at `τ = tensorRightComp f g A*`, `ν = ν_{A,A*}`, the pseudonaturality cells
`braidNat (𝟙 A*) g`, `braidNat g (𝟙 A*)` of the braiding and `S = syllepsisSrcNat g (𝟙 A*)`
(`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`): `hS` holds by definition, `hsyl` is the class field
`syllepsis_naturality g (𝟙 A*)` of `SyllepticMonoidalBicategoryStructWeak`, `hhead` is the definition of `kappaCshHead` up to
re-bracketing. `cshOpenSourcePass` is `cshOpenSourcePass_abs` at the same `τ`, `ν`, with `hhead` the definition of `kappaCshHeadUp` up to
re-bracketing. In both, the cells of the statement are unfolded first (`bigSqShSinkIso`, `bigSqSinkPass`, `shPassSnk`, `bigSqCshOpen`;
`nuOpen`, `bigSqShSourceIso`, `bigSqSrcNu`, `shPassSrc`).

**Source.** No document states them; they are used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.MidSourceFrame`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

/-! ### Formal lemmas (any bicategory) -/

/-- The formal content of `CshOpenSinkPass` (any bicategory): `S` is the naturality cell of `b ⊙ b′` at `g` (pasting of the crossing
cells `bn2`, `bn1`: `hS`), `hsyl` the modification axiom of `ν` at `g`. One interchange. -/
theorem cshOpenSinkPass_abs {B' : Type u} [Bicategory.{w, v} B'] {i x y : B'}
    {c0 : i ⟶ x} {f g fg : x ⟶ x} {cs : x ⟶ i} {b : x ⟶ y} {b' : y ⟶ x} {lg : y ⟶ y}
    (τ : f ≫ g ≅ fg) (ν : b ≫ b' ≅ 𝟙 x) (bn1 : lg ≫ b' ≅ b' ≫ g) (bn2 : g ≫ b ≅ b ≫ lg)
    (S : g ≫ (b ≫ b') ≅ (b ≫ b') ≫ g)
    (head : c0 ≫ (fg ≫ cs) ⟶ c0 ≫ (f ≫ (b ≫ (b' ≫ (g ≫ cs)))))
    (hS : S.hom = (α_ g b b').inv ≫ bn2.hom ▷ b' ≫ (α_ b lg b').hom ≫ b ◁ bn1.hom ≫ (α_ b b' g).inv)
    (hsyl : g ◁ ν.hom ≫ (ρ_ g).hom ≫ (λ_ g).inv = S.hom ≫ ν.hom ▷ g)
    (hhead : head = c0 ◁ (τ.inv ▷ cs) ⊗≫ c0 ◁ (f ◁ (ν.inv ▷ (g ≫ cs))) ⊗≫
      𝟙 (c0 ≫ (f ≫ (b ≫ (b' ≫ (g ≫ cs)))))) :
    head ≫ c0 ◁ (f ◁ (b ◁ ((α_ b' g cs).inv ≫ bn1.inv ▷ cs ≫ (α_ lg b' cs).hom))) ≫
        c0 ◁ (f ◁ ((α_ b lg (b' ≫ cs)).inv ≫ bn2.inv ▷ (b' ≫ cs) ≫ (α_ g b (b' ≫ cs)).hom) ≫
          (α_ f g (b ≫ (b' ≫ cs))).inv ≫ τ.hom ▷ (b ≫ (b' ≫ cs))) =
      c0 ◁ (fg ◁ ((λ_ cs).inv ≫ ν.inv ▷ cs ≫ (α_ b b' cs).hom)) := by
  have hSinv : S.inv = (α_ b b' g).hom ≫ b ◁ bn1.inv ≫ (α_ b lg b').inv ≫ bn2.inv ▷ b' ≫ (α_ g b b').hom := by
    rw [← cancel_epi S.hom, Iso.hom_inv_id, hS]
    simp
  have key : ν.inv ▷ g ≫ S.inv = (λ_ g).hom ≫ (ρ_ g).inv ≫ g ◁ ν.inv := by
    have h1 : ν.hom ▷ g = S.inv ≫ g ◁ ν.hom ≫ (ρ_ g).hom ≫ (λ_ g).inv := by
      rw [hsyl, Iso.inv_hom_id_assoc]
    have h2 : ν.inv ▷ g ≫ S.inv ≫ g ◁ ν.hom ≫ (ρ_ g).hom ≫ (λ_ g).inv = 𝟙 _ := by
      rw [← h1, inv_hom_whiskerRight]
    calc ν.inv ▷ g ≫ S.inv
        = (ν.inv ▷ g ≫ S.inv ≫ g ◁ ν.hom ≫ (ρ_ g).hom ≫ (λ_ g).inv) ≫ (λ_ g).hom ≫ (ρ_ g).inv ≫ g ◁ ν.inv := by
          simp
      _ = _ := by rw [h2, Category.id_comp]
  subst hhead
  calc _ = 𝟙 _ ⊗≫ c0 ◁ (τ.inv ▷ cs) ⊗≫ c0 ◁ (f ◁ ((ν.inv ▷ g ≫ S.inv) ▷ cs)) ⊗≫
          c0 ◁ (τ.hom ▷ (b ≫ (b' ≫ cs))) ⊗≫ 𝟙 _ := by
        rw [hSinv]; bicategory
    _ = 𝟙 _ ⊗≫ c0 ◁ (τ.inv ▷ (𝟙 x ≫ cs) ≫ (f ≫ g) ◁ (ν.inv ▷ cs)) ⊗≫
          c0 ◁ (τ.hom ▷ (b ≫ (b' ≫ cs))) ⊗≫ 𝟙 _ := by
        rw [key]; bicategory
    _ = 𝟙 _ ⊗≫ c0 ◁ (fg ◁ (ν.inv ▷ cs) ≫ τ.inv ▷ ((b ≫ b') ≫ cs)) ⊗≫
          c0 ◁ (τ.hom ▷ (b ≫ (b' ≫ cs))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ c0 ◁ (fg ◁ (ν.inv ▷ cs)) ⊗≫ c0 ◁ ((τ.inv ≫ τ.hom) ▷ (b ≫ (b' ≫ cs))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]; bicategory

/-- The formal content of `CshOpenSourcePass` (any bicategory), for an arbitrary 2-cell `W` behind the box: two interchanges,
`ν⁻¹ ; ν = 1`, `τ⁻¹ ; τ = 1`. -/
theorem cshOpenSourcePass_abs {B' : Type u} [Bicategory.{w, v} B'] {i x y : B'}
    {c0 : i ⟶ x} {f g fg : x ⟶ x} {cs u : x ⟶ i} {b : x ⟶ y} {b' : y ⟶ x}
    (τ : f ≫ g ≅ fg) (ν : b ≫ b' ≅ 𝟙 x) (W : cs ⟶ u)
    (head : c0 ≫ (fg ≫ cs) ⟶ (c0 ≫ (f ≫ b)) ≫ (b' ≫ (g ≫ cs)))
    (hhead : head = c0 ◁ (τ.inv ▷ cs) ⊗≫ c0 ◁ (f ◁ (ν.inv ▷ (g ≫ cs))) ⊗≫
      𝟙 ((c0 ≫ (f ≫ b)) ≫ (b' ≫ (g ≫ cs)))) :
    head ≫ (c0 ≫ (f ≫ b)) ◁ (b' ◁ (g ◁ W)) ≫ (α_ (c0 ≫ (f ≫ b)) b' (g ≫ u)).inv ≫
        ((α_ c0 (f ≫ b) b').hom ≫ c0 ◁ ((α_ f b b').hom ≫ f ◁ ν.hom ≫ (ρ_ f).hom)) ▷ (g ≫ u) ≫
        (α_ c0 f (g ≫ u)).hom ≫ c0 ◁ ((α_ f g u).inv ≫ τ.hom ▷ u) =
      c0 ◁ (fg ◁ W) := by
  subst hhead
  calc _ = 𝟙 _ ⊗≫ c0 ◁ (τ.inv ▷ cs) ⊗≫ c0 ◁ (f ◁ (ν.inv ▷ (g ≫ cs) ≫ (b ≫ b') ◁ (g ◁ W))) ⊗≫
          c0 ◁ (f ◁ (ν.hom ▷ (g ≫ u))) ⊗≫ c0 ◁ (τ.hom ▷ u) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ c0 ◁ (τ.inv ▷ cs) ⊗≫ c0 ◁ (f ◁ (𝟙 x ◁ (g ◁ W) ≫ ν.inv ▷ (g ≫ u))) ⊗≫
          c0 ◁ (f ◁ (ν.hom ▷ (g ≫ u))) ⊗≫ c0 ◁ (τ.hom ▷ u) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ c0 ◁ (τ.inv ▷ cs ≫ (f ≫ g) ◁ W) ⊗≫ c0 ◁ (f ◁ ((ν.inv ≫ ν.hom) ▷ (g ≫ u))) ⊗≫
          c0 ◁ (τ.hom ▷ u) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ c0 ◁ (fg ◁ W ≫ τ.inv ▷ u) ⊗≫ c0 ◁ (f ◁ ((ν.inv ≫ ν.hom) ▷ (g ≫ u))) ⊗≫
          c0 ◁ (τ.hom ▷ u) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ c0 ◁ (fg ◁ W) ⊗≫ c0 ◁ ((τ.inv ≫ τ.hom) ▷ u) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]; bicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- **The sink head of `κ_csh` is the ν-opening**: `CshOpenSinkPass d f g` holds. Steps: the text of `syllepsisSrcNat g (𝟙 A*)`
(`rfl`), the modification axiom `syllepsis_naturality g (𝟙 A*)` (once), one interchange, `Iso.inv_hom_id` of the tensorator
(`cshOpenSinkPass_abs`). -/
theorem cshOpenSinkPass (f g : A ⟶ A) : CshOpenSinkPass d f g := by
  have hsyl := SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (B := B) g (𝟙 d.dual)
  unfold CshOpenSinkPass
  simp only [bigSqShSinkIso, bigSqSinkPass, ShadowEvents.shPassSnk, bigSqCshOpen, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  refine cshOpenSinkPass_abs (tensorRightComp f g d.dual) (syllepsis A d.dual) (braidNat (𝟙 d.dual) g)
    (braidNat g (𝟙 d.dual)) (syllepsisSrcNat g (𝟙 d.dual)) _ rfl hsyl ?hhead
  case hhead =>
    unfold kappaCshHead
    bicategory

/-- **The source head of `κ_csh` is the ν-opening**: `CshOpenSourcePass d f g` holds. Steps: two interchanges, `Iso.inv_hom_id` of
`ν_{A,A*}` and of the tensorator (`cshOpenSourcePass_abs`). -/
theorem cshOpenSourcePass (f g : A ⟶ A) : CshOpenSourcePass d f g := by
  unfold CshOpenSourcePass
  simp only [ShadowEventsUpper.nuOpen, bigSqShSourceIso, bigSqSrcNu, ShadowEvents.shPassSrc, bigSqCshOpen, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc]
  refine cshOpenSourcePass_abs (tensorRightComp f g d.dual) (syllepsis A d.dual) _ _ ?hhead
  case hhead =>
    unfold kappaCshHeadUp
    bicategory

end TwoDualizableData

end Cattrace
