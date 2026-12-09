import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural

/-!
# Bookkeeping for the middle-slot demate `assocNat_mid_demate_weak` (brick L3 of `pentRev_associahedron`): the two nested counits

The two identities the main theorem of `AssocNatMidDemateWeak` (MF) needs, cut out as frozen stubs for a G4 hand (G2's routing, 2026-11-15 ~08:1xZ).
Both read the tensorator junk of `BraidedMonoidalBicategory.assocNat_comp (𝟙 X) (𝟙 X) (assocInv Y Z W) (assoc Y Z W) (𝟙 V) (𝟙 V)` (the pseudonaturality of
`a` at the composite `(U_X ⊙ U_X, a• ⊙ a, U_V ⊙ U_V)`), followed by `⊗` applied to `(λ_{U_X}, ε_a, λ_{U_V})` and the unit nest of `assocNat_id_id_id_conj`
(`unitRightNest`/`unitLeftNest`, PentagonInvPairNatural), as the whiskered counits of the two letters of the stub's words:
* `midDemate_nestedCounit_eq`: the LEFT junk (first factor of `assocNat_comp`'s right-hand side, inverted) ≫ `map₂ (map₂ (λ ×ₘ ε) ×ₘ λ)` ≫ `unitRightNest`
  = `(whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom`, the counit of `(U_X ⊗ a) ⊗ U_V ⊣ (U_X ⊗ a•) ⊗ U_V` (letter `s₃`);
* `midDemate_leftNestedCounit_eq`: the RIGHT junk (last factor, inverted) ≫ `map₂ (λ ×ₘ map₂ (ε ×ₘ λ))` ≫ `unitLeftNest`
  = `(whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).hom`, the counit of `U_X ⊗ (a ⊗ U_V) ⊣ U_X ⊗ (a• ⊗ U_V)` (letter `s₄'`).
(The announced name `midDemate_counitTensorId_eq` for the second is replaced: in the middle slot the letters `(U_X ⊗ a) ⊗ U_V`, `U_X ⊗ (a ⊗ U_V)` are exactly
the forms `assocNat` produces, so no `tensorIdLeft`/`tensorIdRight` adjustment enters — both identities are of the simpler kind.)
Templates (landed, ThreeBlockCells/AssocNatFirstDemate, MF): `nestedCounit_eq` (private there; the first-slot twin of the first identity: unfold
`whiskerRightEquivCounit`, `whiskerLeftEquivCounit`, `tensorRightComp`, `tensorLeftComp`, `unitRightNest`, `tensorIdLeft` with `Iso.trans_hom`,
`Iso.symm_hom`, `PrelaxFunctor.map₂Iso_hom/inv`, `Iso.prod_hom/inv`, `Iso.refl_hom/inv`, `Category.assoc`; then `simp only [← PrelaxFunctor.map₂_comp_assoc]`;
then a `Prod.ext` rewrite merging the pair `(λ ×ₘ 𝟙) ≫ (𝟙 ×ₘ ε)` into `λ ×ₘ ε`; `congr 3; exact Prod.ext (by simp) (by simp)`); the second identity is the
same recipe with the pair nested the other way (no `map₂_whisker_*`, no `map₂_left_unitor`: the `tensorIdRight` part of the first-slot template is absent).
Binder `MonoidalBicategoryWeak` (as the main theorem; the identities themselves hold under `MonoidalBicategoryStruct`). Namespace `Cattrace.MonoidalBicategory`.
Statements FROZEN by MF (G3) 2026-11-15; proofs by the G4 hand. No cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The nested counit of `(U_X ⊗ a) ⊗ U_V ⊣ (U_X ⊗ a•) ⊗ U_V` against the left tensorator junk** of `assocNat_comp` at `(U_X ⊙ U_X, a• ⊙ a, U_V ⊙ U_V)`:
the composition constraint of `⊗` at the outer pair (inverted), `⊗` applied to (the inner composition constraint inverted, `𝟙`), `⊗` applied to
`(⊗(λ_{U_X}, ε_a), λ_{U_V})`, and the unit nest `unitRightNest X (Y⊗(Z⊗W)) V`, is the whiskered counit `(U_X ⊗ ε_a) ⊗ U_V` with its tensorators.
Proof idea: the first-slot twin `nestedCounit_eq` (AssocNatFirstDemate): unfold both sides to `mapComp.inv ≫ map₂ (…) ≫ mapId.hom`, merge the `map₂`s
with `← PrelaxFunctor.map₂_comp_assoc`, compare the pairs componentwise (`Prod.ext`; `(λ ×ₘ 𝟙) ≫ (𝟙 ×ₘ ε) = λ ×ₘ ε` by `Prod.ext (Category.comp_id _) (Category.id_comp _)`). -/
theorem midDemate_nestedCounit_eq (X Y Z W V : B) :
    ((tensorFun B).mapComp ((𝟙 X ⊗ₘ assocInv Y Z W) ×ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ×ₘ 𝟙 V)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 X ×ₘ assocInv Y Z W) (𝟙 X ×ₘ assoc Y Z W))
          (Iso.refl (𝟙 V ≫ 𝟙 V)))).inv ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (assocCounit Y Z W).hom) ×ₘ (λ_ (𝟙 V)).hom) ≫
        (unitRightNest X (Y ⊗ (Z ⊗ W)) V).hom =
      (whiskerRightEquivCounit (whiskerLeftEquivCounit X (assocCounit Y Z W)) V).hom := by
  simp only [whiskerRightEquivCounit, whiskerLeftEquivCounit, tensorRightComp, tensorLeftComp, unitRightNest, tensorIdLeft, Iso.trans_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  have e1 : ((λ_ (𝟙 X)).hom ×ₘ 𝟙 (assocInv Y Z W ≫ assoc Y Z W)) ≫ (𝟙 (𝟙 X) ×ₘ (assocCounit Y Z W).hom) =
      (λ_ (𝟙 X)).hom ×ₘ (assocCounit Y Z W).hom := Prod.ext (Category.comp_id _) (Category.id_comp _)
  rw [e1]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- **The nested counit of `U_X ⊗ (a ⊗ U_V) ⊣ U_X ⊗ (a• ⊗ U_V)` against the right tensorator junk** of `assocNat_comp` at `(U_X ⊙ U_X, a• ⊙ a, U_V ⊙ U_V)`:
the composition constraint of `⊗` at the outer pair (inverted), `⊗` applied to `(𝟙, the inner composition constraint inverted)`, `⊗` applied to
`(λ_{U_X}, ⊗(ε_a, λ_{U_V}))`, and the unit nest `unitLeftNest X (Y⊗(Z⊗W)) V`, is the whiskered counit `U_X ⊗ (ε_a ⊗ U_V)` with its tensorators.
Proof idea: the same recipe as `midDemate_nestedCounit_eq` with the pair nested the other way (unfold `whiskerLeftEquivCounit`, `whiskerRightEquivCounit`,
`tensorLeftComp`, `tensorRightComp`, `unitLeftNest`; merge `map₂`s; `Prod.ext`); no unit-constraint (`tensorIdLeft`/`tensorIdRight`) adjustment is needed. -/
theorem midDemate_leftNestedCounit_eq (X Y Z W V : B) :
    ((tensorFun B).mapComp (𝟙 X ×ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ×ₘ (assoc Y Z W ⊗ₘ 𝟙 V))).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X ≫ 𝟙 X))
          ((tensorFun B).mapComp (assocInv Y Z W ×ₘ 𝟙 V) (assoc Y Z W ×ₘ 𝟙 V)))).inv ≫
        (tensorFun B).map₂ ((λ_ (𝟙 X)).hom ×ₘ (tensorFun B).map₂ ((assocCounit Y Z W).hom ×ₘ (λ_ (𝟙 V)).hom)) ≫
        (unitLeftNest X (Y ⊗ (Z ⊗ W)) V).hom =
      (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).hom := by
  simp only [whiskerLeftEquivCounit, whiskerRightEquivCounit, tensorLeftComp, tensorRightComp, unitLeftNest, Iso.trans_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  have e1 : (𝟙 (assocInv Y Z W ≫ assoc Y Z W) ×ₘ (λ_ (𝟙 V)).hom) ≫ ((assocCounit Y Z W).hom ×ₘ 𝟙 (𝟙 V)) =
      (assocCounit Y Z W).hom ×ₘ (λ_ (𝟙 V)).hom := Prod.ext (Category.id_comp _) (Category.comp_id _)
  rw [e1]
  congr 3
  exact Prod.ext (by simp) (by simp)

end Cattrace.MonoidalBicategory
