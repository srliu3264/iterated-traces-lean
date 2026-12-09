import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift

/-!
# S2° toolkit (upper slot): the slot `𝟙 Z ⊗ₘ (−)` carries a pasting to the pasting of the slot lifts

The mirror, for the upper slot `𝟙 Z ⊗ₘ (−)` of `ShadowThreeBlockOpeningCellsUpper` (every cell of `kappaMirror` /
`innerOpenMirror` is a slot lift `tensorLeftComp Z s m ≪≫ ⊗.map₂Iso (𝟙, θ) ≪≫ (tensorLeftComp Z m' s').symm`), of G4 hand
SB's `TensorSlotPasting` for the lower slot `(−) ⊗ₘ 𝟙 Z`:

* `tensorLeft_map₂_associator`, `tensorLeft_map₂_associator_inv`: the slot form of `⊗.map₂ (𝟙 (𝟙 Z), (α_ f g h).hom/inv)` —
  the associator law of the pseudofunctor `tensorLeft Z` (Mathlib's `Pseudofunctor.map₂_associator`) read through
  `tensorLeft_mapComp_eq : (tensorLeft Z).mapComp f g = (tensorLeftComp Z f g).symm`;
* `tensorLeft_slot_pasting`: the slot lift of a pasting `θ = (s₀ ◁ cs) ; α⁻¹ ; (θ₁ ▷ b) ; α ; (a' ◁ θ₂) ; α⁻¹ ; (ct ▷ s₂)` of two
  squares (box `m` on the right of the strand `s₀` in the source, on the left of `s₂` in the target: the shape of
  `blockInterchange_comp_hom`, hence of `(k3Mirror …).inv` at a composite) is the pasting of the slot lifts, the box split by
  `[s₀] ◁ ⊗.map₂ (𝟙, cs)`, `[s₀] ◁ χ⁻¹_{a,b}` and merged by `χ_{a',b'} ▷ [s₂]`, `⊗.map₂ (𝟙, ct) ▷ [s₂]` (`[x] = 𝟙 Z ⊗ₘ x`,
  `χ = tensorLeftComp Z`);
* `tensorLeft_slot_pasting_rev`: the same for the other orientation `θ = (cs ▷ s₂) ; α ; (a ◁ θ₂) ; α⁻¹ ; (θ₁ ▷ b') ; α ;
  (s₀ ◁ ct)` (box on the left of the strand in the source: the `StrongTrans.naturality_comp` shape of `k2Mirror_comp_hom`,
  `k9Mirror_comp_inv`, and of `(k11Mirror …).inv` at a composite).

Proofs as SB's: `⊗.map₂` is functorial in the 2-cell (`map₂_comp`, the identity component `𝟙 (𝟙 Z)` split as `𝟙 ≫ ⋯ ≫ 𝟙`,
`Prod.ext`), each factor is carried into the slot by `tensorLeft_map₂_whiskerLeft/Right_weak` (`TensorSlotLift`) and the two
associator lemmas, and the adjacent tensorators `χ ; χ⁻¹` cancel. Binder `[MonoidalBicategoryStruct B]`, the binder of
`tensorLeft`; every cell genuine, no cast. Registry: `lean/.sandbox/G2/residue_design/BRICKS.md`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The slot form of `⊗.map₂ (𝟙, α_ f g h)` in `𝟙 Z ⊗ₘ (−)`: the associator law of the pseudofunctor `tensorLeft Z` —
`⊗.map₂ (𝟙 ×ₘ α_{f,g,h}) = χ⁻¹_{f⊙g,h} ; (χ⁻¹_{f,g} ▷ [h]) ; α ; ([f] ◁ χ_{g,h}) ; χ_{f,g⊙h}`, `[x] = 𝟙 Z ⊗ₘ x`,
`χ = tensorLeftComp Z`. -/
theorem tensorLeft_map₂_associator (Z : B) {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (α_ f g h).hom) =
      (tensorLeftComp Z (f ≫ g) h).inv ≫ (tensorLeftComp Z f g).inv ▷ (𝟙 Z ⊗ₘ h) ≫ (α_ _ _ _).hom ≫
        (𝟙 Z ⊗ₘ f) ◁ (tensorLeftComp Z g h).hom ≫ (tensorLeftComp Z f (g ≫ h)).hom := by
  have k := (tensorLeft Z).map₂_associator f g h
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at k
  exact k

/-- The slot form of `⊗.map₂ (𝟙, (α_ f g h)⁻¹)` in `𝟙 Z ⊗ₘ (−)`, the inverse of `tensorLeft_map₂_associator`:
`⊗.map₂ (𝟙 ×ₘ α⁻¹_{f,g,h}) = χ⁻¹_{f,g⊙h} ; ([f] ◁ χ⁻¹_{g,h}) ; α⁻¹ ; (χ_{f,g} ▷ [h]) ; χ_{f⊙g,h}`. -/
theorem tensorLeft_map₂_associator_inv (Z : B) {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (α_ f g h).inv) =
      (tensorLeftComp Z f (g ≫ h)).inv ≫ (𝟙 Z ⊗ₘ f) ◁ (tensorLeftComp Z g h).inv ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp Z f g).hom ▷ (𝟙 Z ⊗ₘ h) ≫ (tensorLeftComp Z (f ≫ g) h).hom := by
  rw [← cancel_mono (((tensorFun B).map₂Iso ((Iso.refl (𝟙 Z)).prod (α_ f g h))).hom)]
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp]
  have e : (𝟙 (𝟙 Z) ×ₘ (α_ f g h).inv) ≫ (𝟙 (𝟙 Z) ×ₘ (α_ f g h).hom) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_id, tensorLeft_map₂_associator]
  simp

/-- **The slot `𝟙 Z ⊗ₘ (−)` carries a pasting to the pasting of the slot lifts** (box on the right of the strand in the source).
For strands `s₀, s₁, s₂`, box factors `a, b` (source side) and `a', b'` (target side), squares `θ₁ : s₀ ⊙ a ⟶ a' ⊙ s₁`,
`θ₂ : s₁ ⊙ b ⟶ b' ⊙ s₂` and the 2-cells `cs : m ⟶ a ⊙ b`, `ct : a' ⊙ b' ⟶ m'` (the composite boxes against their factors): the
slot lift `χ_{s₀,m} ; ⊗.map₂ (𝟙, θ) ; χ⁻¹_{m',s₂}` of the pasting `θ = (s₀ ◁ cs) ; α⁻¹ ; (θ₁ ▷ b) ; α ; (a' ◁ θ₂) ; α⁻¹ ;
(ct ▷ s₂)` equals the pasting of the slot lifts of `θ₁` and `θ₂`, with `[s₀] ◁ ⊗.map₂ (𝟙, cs)`, `[s₀] ◁ χ⁻¹_{a,b}` splitting
the box and `χ_{a',b'} ▷ [s₂]`, `⊗.map₂ (𝟙, ct) ▷ [s₂]` merging it (`[x] = 𝟙 Z ⊗ₘ x`, `χ = tensorLeftComp Z`). The shape of
`blockInterchange_comp_hom` (`BlockInterchangeCompFirst`): `(k3Mirror …).inv` at a composite. -/
theorem tensorLeft_slot_pasting (Z : B) {A₀ A₁ A₂ A₀' A₁' A₂' : B}
    (s₀ : A₀ ⟶ A₀') (s₁ : A₁ ⟶ A₁') (s₂ : A₂ ⟶ A₂')
    (a : A₀' ⟶ A₁') (b : A₁' ⟶ A₂') (a' : A₀ ⟶ A₁) (b' : A₁ ⟶ A₂)
    {m : A₀' ⟶ A₂'} (cs : m ⟶ a ≫ b) {m' : A₀ ⟶ A₂} (ct : a' ≫ b' ⟶ m')
    (θ₁ : s₀ ≫ a ⟶ a' ≫ s₁) (θ₂ : s₁ ≫ b ⟶ b' ≫ s₂) :
    (tensorLeftComp Z s₀ m).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (s₀ ◁ cs ≫ (α_ s₀ a b).inv ≫ θ₁ ▷ b ≫ (α_ a' s₁ b).hom ≫ a' ◁ θ₂ ≫
        (α_ a' b' s₂).inv ≫ ct ▷ s₂)) ≫
      (tensorLeftComp Z m' s₂).inv =
    (𝟙 Z ⊗ₘ s₀) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ cs) ≫
      (𝟙 Z ⊗ₘ s₀) ◁ (tensorLeftComp Z a b).inv ≫
      (α_ (𝟙 Z ⊗ₘ s₀) (𝟙 Z ⊗ₘ a) (𝟙 Z ⊗ₘ b)).inv ≫
      ((tensorLeftComp Z s₀ a).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ₁) ≫ (tensorLeftComp Z a' s₁).inv) ▷
        (𝟙 Z ⊗ₘ b) ≫
      (α_ (𝟙 Z ⊗ₘ a') (𝟙 Z ⊗ₘ s₁) (𝟙 Z ⊗ₘ b)).hom ≫
      (𝟙 Z ⊗ₘ a') ◁ ((tensorLeftComp Z s₁ b).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ₂) ≫ (tensorLeftComp Z b' s₂).inv) ≫
      (α_ (𝟙 Z ⊗ₘ a') (𝟙 Z ⊗ₘ b') (𝟙 Z ⊗ₘ s₂)).inv ≫ (tensorLeftComp Z a' b').hom ▷ (𝟙 Z ⊗ₘ s₂) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ ct) ▷ (𝟙 Z ⊗ₘ s₂) := by
  have e : (𝟙 (𝟙 Z) ×ₘ
        (s₀ ◁ cs ≫ (α_ s₀ a b).inv ≫ θ₁ ▷ b ≫ (α_ a' s₁ b).hom ≫ a' ◁ θ₂ ≫ (α_ a' b' s₂).inv ≫ ct ▷ s₂)) =
      (𝟙 (𝟙 Z) ×ₘ (s₀ ◁ cs)) ≫ (𝟙 (𝟙 Z) ×ₘ (α_ s₀ a b).inv) ≫ (𝟙 (𝟙 Z) ×ₘ (θ₁ ▷ b)) ≫
        (𝟙 (𝟙 Z) ×ₘ (α_ a' s₁ b).hom) ≫ (𝟙 (𝟙 Z) ×ₘ (a' ◁ θ₂)) ≫ (𝟙 (𝟙 Z) ×ₘ (α_ a' b' s₂).inv) ≫
        (𝟙 (𝟙 Z) ×ₘ (ct ▷ s₂)) :=
    Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  rw [tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_whiskerLeft_weak,
    tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_associator, tensorLeft_map₂_associator_inv,
    tensorLeft_map₂_associator_inv]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The slot `𝟙 Z ⊗ₘ (−)` carries a pasting to the pasting of the slot lifts** (box on the left of the strand in the source:
the `StrongTrans.naturality_comp` orientation). For strands `s₀, s₁, s₂`, box factors `a, b` (source side) and `a', b'` (target
side), squares `θ₁ : a ⊙ s₁ ⟶ s₀ ⊙ a'`, `θ₂ : b ⊙ s₂ ⟶ s₁ ⊙ b'` and the 2-cells `cs : m ⟶ a ⊙ b`, `ct : a' ⊙ b' ⟶ m'`: the slot
lift `χ_{m,s₂} ; ⊗.map₂ (𝟙, θ) ; χ⁻¹_{s₀,m'}` of the pasting `θ = (cs ▷ s₂) ; α ; (a ◁ θ₂) ; α⁻¹ ; (θ₁ ▷ b') ; α ; (s₀ ◁ ct)`
equals the pasting of the slot lifts of `θ₂` and `θ₁`, with `⊗.map₂ (𝟙, cs) ▷ [s₂]`, `χ⁻¹_{a,b} ▷ [s₂]` splitting the box and
`[s₀] ◁ χ_{a',b'}`, `[s₀] ◁ ⊗.map₂ (𝟙, ct)` merging it. The shape of `assocInvNat_id_id_comp` (`AssocSlotComp`):
`(k11Mirror …).inv` at a composite. -/
theorem tensorLeft_slot_pasting_rev (Z : B) {A₀ A₁ A₂ A₀' A₁' A₂' : B}
    (s₀ : A₀ ⟶ A₀') (s₁ : A₁ ⟶ A₁') (s₂ : A₂ ⟶ A₂')
    (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (a' : A₀' ⟶ A₁') (b' : A₁' ⟶ A₂')
    {m : A₀ ⟶ A₂} (cs : m ⟶ a ≫ b) {m' : A₀' ⟶ A₂'} (ct : a' ≫ b' ⟶ m')
    (θ₁ : a ≫ s₁ ⟶ s₀ ≫ a') (θ₂ : b ≫ s₂ ⟶ s₁ ≫ b') :
    (tensorLeftComp Z m s₂).hom ≫
      (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (cs ▷ s₂ ≫ (α_ a b s₂).hom ≫ a ◁ θ₂ ≫ (α_ a s₁ b').inv ≫ θ₁ ▷ b' ≫
        (α_ s₀ a' b').hom ≫ s₀ ◁ ct)) ≫
      (tensorLeftComp Z s₀ m').inv =
    (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ cs) ▷ (𝟙 Z ⊗ₘ s₂) ≫
      (tensorLeftComp Z a b).inv ▷ (𝟙 Z ⊗ₘ s₂) ≫
      (α_ (𝟙 Z ⊗ₘ a) (𝟙 Z ⊗ₘ b) (𝟙 Z ⊗ₘ s₂)).hom ≫
      (𝟙 Z ⊗ₘ a) ◁ ((tensorLeftComp Z b s₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ₂) ≫ (tensorLeftComp Z s₁ b').inv) ≫
      (α_ (𝟙 Z ⊗ₘ a) (𝟙 Z ⊗ₘ s₁) (𝟙 Z ⊗ₘ b')).inv ≫
      ((tensorLeftComp Z a s₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ₁) ≫ (tensorLeftComp Z s₀ a').inv) ▷
        (𝟙 Z ⊗ₘ b') ≫
      (α_ (𝟙 Z ⊗ₘ s₀) (𝟙 Z ⊗ₘ a') (𝟙 Z ⊗ₘ b')).hom ≫ (𝟙 Z ⊗ₘ s₀) ◁ (tensorLeftComp Z a' b').hom ≫
      (𝟙 Z ⊗ₘ s₀) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ ct) := by
  have e : (𝟙 (𝟙 Z) ×ₘ
        (cs ▷ s₂ ≫ (α_ a b s₂).hom ≫ a ◁ θ₂ ≫ (α_ a s₁ b').inv ≫ θ₁ ▷ b' ≫ (α_ s₀ a' b').hom ≫ s₀ ◁ ct)) =
      (𝟙 (𝟙 Z) ×ₘ (cs ▷ s₂)) ≫ (𝟙 (𝟙 Z) ×ₘ (α_ a b s₂).hom) ≫ (𝟙 (𝟙 Z) ×ₘ (a ◁ θ₂)) ≫
        (𝟙 (𝟙 Z) ×ₘ (α_ a s₁ b').inv) ≫ (𝟙 (𝟙 Z) ×ₘ (θ₁ ▷ b')) ≫ (𝟙 (𝟙 Z) ×ₘ (α_ s₀ a' b').hom) ≫
        (𝟙 (𝟙 Z) ×ₘ (s₀ ◁ ct)) :=
    Prod.ext (by simp) (by simp)
  rw [e, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  rw [tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_whiskerRight_weak,
    tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_associator, tensorLeft_map₂_associator_inv,
    tensorLeft_map₂_associator]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end Cattrace.MonoidalBicategory
