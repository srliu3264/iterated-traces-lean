import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorShift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairMirrorNatural

/-!
# The evaluator shift along `f ⊗ U_W`: `shiftCellMirror (f ⊗ U_W) g` in letters

For the evaluation link (`EVAL_LINK_PLAN.md` §5e, the second evaluator-shift brick, `f = a•_{X',Y,Z}`): `evalGen_comp_evaluator_shift_mirror`
(EvalGenShift) reduces `evalGenMirror ((f ⊗ U_W) ⊙ u) g` to `shiftCellMirror (f ⊗ U_W) g ▷ u`, and here `shiftCellMirror (f ⊗ U_W) g` is read in letters,
for ANY `f : P ⟶ P'`: the interchange of `f ⊗ U` past `U ⊗ r_W` and past `U ⊗ (U_W ⊗ g)` (`interchanger`), and the naturality of `a` at
`(f, U_W, U_A)` with its unit constraint (`assocNatFirst`): `shiftCell_tensorRight_mirror`, `evalGen_comp_tensorRight`.

Proof. The modification axiom of `ρ` at `(f, U_W)` read backwards (`rightTwoUnitor_naturality_inv_mirror`, `rightTwoUnitorTgtNat_inv_eq_mirror`) turns
`ρ_{P,W}⁻¹ ▷ (f ⊗ U_W) ⊙ R_{f ⊗ U_W}⁻¹` into `a`'s naturality at `(f, U_W, U_I)` under `U_{P⊗W} ⊗ g`, the unit swap `R_{U_W}` under
`f ⊗ −` (the unit axiom of `R` at `U_W`, which is `interchanger f (r_W)` up to the unit constraint `ι_{W,I}`: `whiskerNatLeft_runitNat_id_inv_mirror`) and
`ρ_{P',W}⁻¹`. The content is `k16Gen_tensorRight_shift_mirror`: `k6Gen P W g` through the strand `f ⊗ U` — both sides are `a_{(f, U_W, g)}⁻¹` between
unit constraints, by `StrongTrans.naturality_iso_comp_hom` of `a` at `(U_P, U_W, g) ≫ (f, U_W, U_I)` and `(f, U_W, U_A) ≫ (U_{P'}, U_W, g)`
(`assocNat_tr_raw₁_mirror/₂`, inverted `assocNat_tr_inv₁_mirror/₂`), with the raw constraints identified (`trSrcIso₁_tensorIdLeft_mirror`,
`trSrcIso₂_tensorIdLeft_mirror`, `trTgtIso₁_hom_eq_mirror`: the pseudofunctor unit axioms of `⊗`). Binders: the weakest class that has the cells.
G2 hand et, 2026-11-14.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

variable {P P' W A : B} (f : P ⟶ P') (g : A ⟶ unitObj B)

/-- The source constraint of `a` at `(U_P, U_W, g) ≫ (f, U_W, U_I)` against `(f, U_W, g)`, raw. -/
def trSrcIso₁Mirror : g ⊗ₘ (𝟙 W ⊗ₘ f) ≅ (g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 P)) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ f)) :=
  ((tensorFun B).map₂Iso (Iso.prod (ρ_ g) ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 W)) (λ_ f))))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (g ≫ 𝟙 (unitObj B))) ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 P) (𝟙 W ×ₘ f))) ≪≫
    (tensorFun B).mapComp (g ×ₘ (𝟙 W ⊗ₘ 𝟙 P)) (𝟙 (unitObj B) ×ₘ (𝟙 W ⊗ₘ f))

/-- The target constraint of `a` at `(U_P, U_W, g) ≫ (f, U_W, U_I)` against `(f, U_W, g)`, raw. -/
def trTgtIso₁Mirror : ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P) ≫ ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ⊗ₘ f) ≅ (g ⊗ₘ 𝟙 W) ⊗ₘ f :=
  (((tensorFun B).mapComp ((g ⊗ₘ 𝟙 W) ×ₘ 𝟙 P) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ×ₘ f)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (g ×ₘ 𝟙 W) (𝟙 (unitObj B) ×ₘ 𝟙 W)).symm (Iso.refl (𝟙 P ≫ f)))) ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (ρ_ g) (λ_ (𝟙 W)))) (λ_ f))

/-- The source constraint of `a` at `(f, U_W, U_A) ≫ (U_{P'}, U_W, g)` against `(f, U_W, g)`, raw. -/
def trSrcIso₂Mirror : g ⊗ₘ (𝟙 W ⊗ₘ f) ≅ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ f)) ≫ (g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 P')) :=
  ((tensorFun B).map₂Iso (Iso.prod (λ_ g) ((tensorFun B).map₂Iso (Iso.prod (ρ_ (𝟙 W)) (ρ_ f))))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A ≫ g)) ((tensorFun B).mapComp (𝟙 W ×ₘ f) (𝟙 W ×ₘ 𝟙 P'))) ≪≫
    (tensorFun B).mapComp (𝟙 A ×ₘ (𝟙 W ⊗ₘ f)) (g ×ₘ (𝟙 W ⊗ₘ 𝟙 P'))

/-- The target constraint of `a` at `(f, U_W, U_A) ≫ (U_{P'}, U_W, g)` against `(f, U_W, g)`, raw. -/
def trTgtIso₂Mirror : ((𝟙 A ⊗ₘ 𝟙 W) ⊗ₘ f) ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P') ≅ (g ⊗ₘ 𝟙 W) ⊗ₘ f :=
  (((tensorFun B).mapComp ((𝟙 A ⊗ₘ 𝟙 W) ×ₘ f) ((g ⊗ₘ 𝟙 W) ×ₘ 𝟙 P')).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 A ×ₘ 𝟙 W) (g ×ₘ 𝟙 W)).symm (Iso.refl (f ≫ 𝟙 P')))) ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (λ_ g) (ρ_ (𝟙 W)))) (ρ_ f))

/-- `a_{(f, U_W, g)}` as the pasting of `a_{(U_P, U_W, g)}` (slot first) and `a_{(f, U_W, U_I)}` (strand), raw constraints:
`StrongTrans.naturality_iso_comp_hom` of `a` at the two 1-cells, transported along `(λ, λ, ρ)`. -/
theorem assocNat_tr_raw₁_mirror :
    (assocInvNat g (𝟙 W) f).hom =
      (trSrcIso₁Mirror f g).hom ▷ assocInv (unitObj B) W P' ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 P)) ◁ (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat g (𝟙 W) (𝟙 P)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ⊗ₘ f) ≫ (α_ _ _ _).hom ≫
        assocInv A W P ◁ (trTgtIso₁Mirror f g).hom := by
  have h := (assocEquiv B).inv.naturality_iso_comp_hom (g ×ₘ (𝟙 W ×ₘ 𝟙 P)) (𝟙 (unitObj B) ×ₘ (𝟙 W ×ₘ f))
    ((ρ_ g).prod ((λ_ (𝟙 W)).prod (λ_ f)))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (g ×ₘ (𝟙 W ×ₘ 𝟙 P)) (𝟙 (unitObj B) ×ₘ (𝟙 W ×ₘ f))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id] at h
  simp only [trSrcIso₁Mirror, trTgtIso₁Mirror, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom]
  exact h

/-- `a_{(f, U_W, g)}` as the pasting of `a_{(f, U_W, U_A)}` (strand first) and `a_{(U_{P'}, U_W, g)}` (slot), raw. -/
theorem assocNat_tr_raw₂_mirror :
    (assocInvNat g (𝟙 W) f).hom =
      (trSrcIso₂Mirror f g).hom ▷ assocInv (unitObj B) W P' ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ f)) ◁ (assocInvNat g (𝟙 W) (𝟙 P')).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 A) (𝟙 W) f).hom ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P') ≫ (α_ _ _ _).hom ≫
        assocInv A W P ◁ (trTgtIso₂Mirror f g).hom := by
  have h := (assocEquiv B).inv.naturality_iso_comp_hom (𝟙 A ×ₘ (𝟙 W ×ₘ f)) (g ×ₘ (𝟙 W ×ₘ 𝟙 P'))
    ((λ_ g).prod ((ρ_ (𝟙 W)).prod (ρ_ f)))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 A ×ₘ (𝟙 W ×ₘ f)) (g ×ₘ (𝟙 W ×ₘ 𝟙 P'))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id] at h
  simp only [trSrcIso₂Mirror, trTgtIso₂Mirror, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom]
  exact h

/-- `assocNat_tr_raw₁_mirror` inverted: `a_{(U,U,g)}⁻¹` then `a_{(f,U,U_I)}⁻¹` is `a_{(f,U_W,g)}⁻¹` between the raw constraints. -/
theorem assocNat_tr_inv₁_mirror :
    (assocInvNat g (𝟙 W) (𝟙 P)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ⊗ₘ f) ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 P)) ◁ (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assocInv A W P ◁ (trTgtIso₁Mirror f g).hom ≫ (assocInvNat g (𝟙 W) f).inv ≫
        (trSrcIso₁Mirror f g).hom ▷ assocInv (unitObj B) W P' := by
  have key : (α_ _ _ _).hom ≫ (g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 P)) ◁ (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).hom ≫ (α_ _ _ _).inv ≫
      (assocInvNat g (𝟙 W) (𝟙 P)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ⊗ₘ f) ≫ (α_ _ _ _).hom ≫
      assocInv A W P ◁ (trTgtIso₁Mirror f g).hom =
      (trSrcIso₁Mirror f g).inv ▷ assocInv (unitObj B) W P' ≫ (assocInvNat g (𝟙 W) f).hom := by
    rw [assocNat_tr_raw₁_mirror f g]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_epi ((α_ _ _ _).hom ≫ (g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 P)) ◁ (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).hom ≫ (α_ _ _ _).inv ≫
      (assocInvNat g (𝟙 W) (𝟙 P)).hom ▷ ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ⊗ₘ f))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

/-- `assocNat_tr_raw₂_mirror` inverted: `a_{(f,U,U_A)}⁻¹` then `a_{(U,U,g)}⁻¹` is `a_{(f,U_W,g)}⁻¹` between the raw constraints. -/
theorem assocNat_tr_inv₂_mirror :
    (assocInvNat (𝟙 A) (𝟙 W) f).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P') ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ f)) ◁ (assocInvNat g (𝟙 W) (𝟙 P')).inv ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assocInv A W P ◁ (trTgtIso₂Mirror f g).hom ≫ (assocInvNat g (𝟙 W) f).inv ≫
        (trSrcIso₂Mirror f g).hom ▷ assocInv (unitObj B) W P' := by
  have key : (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ f)) ◁ (assocInvNat g (𝟙 W) (𝟙 P')).hom ≫ (α_ _ _ _).inv ≫
      (assocInvNat (𝟙 A) (𝟙 W) f).hom ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P') ≫ (α_ _ _ _).hom ≫
      assocInv A W P ◁ (trTgtIso₂Mirror f g).hom =
      (trSrcIso₂Mirror f g).inv ▷ assocInv (unitObj B) W P' ≫ (assocInvNat g (𝟙 W) f).hom := by
    rw [assocNat_tr_raw₂_mirror f g]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← cancel_epi ((α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ f)) ◁ (assocInvNat g (𝟙 W) (𝟙 P')).hom ≫ (α_ _ _ _).inv ≫
      (assocInvNat (𝟙 A) (𝟙 W) f).hom ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P'))]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  rw [reassoc_of% key]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight]

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

variable {P P' W A : B} (f : P ⟶ P') (g : A ⟶ unitObj B)

/-- The source constraint `trSrcIso₁Mirror` with `k6Gen`'s unit constraint: `blockUnitMerge⁻¹` at `(f ⊗ U_W, g)`. -/
theorem trSrcIso₁_tensorIdLeft_mirror :
    (trSrcIso₁Mirror f g).hom ≫ (tensorIdRight g W P).hom ▷ (𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ f)) =
      (blockUnitMerge g (𝟙 W ⊗ₘ f)).inv := by
  simp only [trSrcIso₁Mirror, tensorIdRight, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerRight]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show (ρ_ g).inv ≫ 𝟙 (g ≫ 𝟙 (unitObj B)) ≫ 𝟙 g ▷ 𝟙 (unitObj B) = (ρ_ g).inv
    simp
  · show (tensorFun B).map₂ ((λ_ (𝟙 W)).inv ×ₘ (λ_ f).inv) ≫ ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 P) (𝟙 W ×ₘ f)).hom ≫
        ((tensorFun B).mapId (W, P)).hom ▷ (𝟙 W ⊗ₘ f) = (λ_ (𝟙 W ⊗ₘ f)).inv
    have hl := (tensorFun B).map₂_left_unitor (𝟙 W ×ₘ f)
    have hl' : ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 P) (𝟙 W ×ₘ f)).hom ≫ ((tensorFun B).mapId (W, P)).hom ▷ (𝟙 W ⊗ₘ f) =
        (tensorFun B).map₂ (λ_ (𝟙 W ×ₘ f)).hom ≫ (λ_ (𝟙 W ⊗ₘ f)).inv := by
      erw [hl]; simp
    rw [hl', ← PrelaxFunctor.map₂_comp_assoc]
    have hu : ((λ_ (𝟙 W)).inv ×ₘ (λ_ f).inv) ≫ (λ_ (𝟙 W ×ₘ f)).hom = 𝟙 (𝟙 W ×ₘ f) := Prod.ext (by simp) (by simp)
    rw [hu, PrelaxFunctor.map₂_id, Category.id_comp]

/-- The source constraint `trSrcIso₂Mirror` with `k6Gen`'s unit constraint: `unitBlockMerge⁻¹` at `(f ⊗ U_W, g)`. -/
theorem trSrcIso₂_tensorIdLeft_mirror :
    (trSrcIso₂Mirror f g).hom ≫ (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ f)) ◁ (tensorIdRight g W P').hom =
      (unitBlockMerge g (𝟙 W ⊗ₘ f)).inv := by
  simp only [trSrcIso₂Mirror, tensorIdRight, unitBlockMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerLeft]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · show (λ_ g).inv ≫ 𝟙 (𝟙 A ≫ g) ≫ 𝟙 A ◁ 𝟙 g = (λ_ g).inv
    simp
  · show (tensorFun B).map₂ ((ρ_ (𝟙 W)).inv ×ₘ (ρ_ f).inv) ≫ ((tensorFun B).mapComp (𝟙 W ×ₘ f) (𝟙 W ×ₘ 𝟙 P')).hom ≫
        (𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, P')).hom = (ρ_ (𝟙 W ⊗ₘ f)).inv
    have hr := (tensorFun B).map₂_right_unitor (𝟙 W ×ₘ f)
    have hr' : ((tensorFun B).mapComp (𝟙 W ×ₘ f) (𝟙 W ×ₘ 𝟙 P')).hom ≫ (𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, P')).hom =
        (tensorFun B).map₂ (ρ_ (𝟙 W ×ₘ f)).hom ≫ (ρ_ (𝟙 W ⊗ₘ f)).inv := by
      erw [hr]; simp
    rw [hr', ← PrelaxFunctor.map₂_comp_assoc]
    have hu : ((ρ_ (𝟙 W)).inv ×ₘ (ρ_ f).inv) ≫ (ρ_ (𝟙 W ×ₘ f)).hom = 𝟙 (𝟙 W ×ₘ f) := Prod.ext (by simp) (by simp)
    rw [hu, PrelaxFunctor.map₂_id, Category.id_comp]

/-- The target constraints: the unit constraint `ι_{W,I}` under `(U_P ⊗ (U_W ⊗ g)) ⊙ (f ⊗ −)` followed by `trTgtIso₁Mirror` is
`interchanger f (U_W ⊗ g)⁻¹`, `ι_{W,A}⁻¹` under `f ⊗ −` and `trTgtIso₂Mirror`. -/
theorem trTgtIso₁_hom_eq_mirror :
    ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P) ◁ (tensorIdLeft (unitObj B) W f).inv ≫ (trTgtIso₁Mirror f g).hom =
      (interchanger (g ⊗ₘ 𝟙 W) f).hom ≫ (tensorIdLeft A W f).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P') ≫ (trTgtIso₂Mirror f g).hom := by
  simp only [trTgtIso₁Mirror, trTgtIso₂Mirror, interchanger, tensorIdLeft, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  erw [Pseudofunctor.whiskerLeft_map₂_comp_mapComp_inv_assoc, mapComp_hom_comp_map₂_whiskerRight_assoc]
  simp only [Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp]
  rw [cancel_epi]
  congr 1
  refine Prod.ext ?_ ?_
  · show (tensorFun B).map (g ×ₘ 𝟙 W) ◁ ((tensorFun B).mapId (unitObj B, W)).inv ≫
        ((tensorFun B).mapComp (g ×ₘ 𝟙 W) (𝟙 (unitObj B) ×ₘ 𝟙 W)).inv ≫ (tensorFun B).map₂ ((ρ_ g).hom ×ₘ (λ_ (𝟙 W)).hom) =
      ((ρ_ (g ⊗ₘ 𝟙 W)).hom ≫ (λ_ (g ⊗ₘ 𝟙 W)).inv) ≫ ((tensorFun B).mapId (A, W)).inv ▷ (g ⊗ₘ 𝟙 W) ≫
        ((tensorFun B).mapComp (𝟙 A ×ₘ 𝟙 W) (g ×ₘ 𝟙 W)).inv ≫ (tensorFun B).map₂ ((λ_ g).hom ×ₘ (ρ_ (𝟙 W)).hom)
    have hr := (tensorFun B).map₂_right_unitor (g ×ₘ 𝟙 W)
    have hl := (tensorFun B).map₂_left_unitor (g ×ₘ 𝟙 W)
    have er : ((ρ_ g).hom ×ₘ (λ_ (𝟙 W)).hom) = (ρ_ (g ×ₘ 𝟙 W)).hom := by
      rw [Bicategory.unitors_equal]; rfl
    have el : ((λ_ g).hom ×ₘ (ρ_ (𝟙 W)).hom) = (λ_ (g ×ₘ 𝟙 W)).hom := by
      rw [← Bicategory.unitors_equal]; rfl
    rw [er, el]
    erw [hr, hl]
    simp
  · show 𝟙 P ◁ 𝟙 f ≫ 𝟙 (𝟙 P ≫ f) ≫ (λ_ f).hom = ((λ_ f).hom ≫ (ρ_ f).inv) ≫ 𝟙 f ▷ 𝟙 P' ≫ 𝟙 (f ≫ 𝟙 P') ≫ (ρ_ f).hom
    simp


/-- `k6Gen P W g` through the strand `f ⊗ U_W`: `k6Gen P W g`, the unit constraint `ι_{W,I}⁻¹` under `f ⊗ −`, `a`'s naturality at
`(f, U_W, U_I)` and `blockInterchange (f ⊗ U_W) g` equal `interchanger f (U_W ⊗ g)⁻¹`, `ι_{W,A}⁻¹` under `f ⊗ −`, `a`'s naturality at
`(f, U_W, U_A)` and `k6Gen P' W g`: both are `a_{(f, U_W, g)}⁻¹` between the constraints (`assocNat_tr_inv₁_mirror`, `assocNat_tr_inv₂_mirror`,
`trSrcIso₁_tensorIdLeft_mirror`, `trSrcIso₂_tensorIdLeft_mirror`, `trTgtIso₁_hom_eq_mirror`). -/
theorem k16Gen_tensorRight_shift_mirror :
    (k6Gen g W P).hom ▷ (𝟙 (unitObj B ⊗ W) ⊗ₘ f) ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ 𝟙 (W ⊗ P)) ◁ (assocInv (unitObj B) W P ◁ (tensorIdLeft (unitObj B) W f).inv ≫
          (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).inv) ≫ (α_ _ _ _).inv ≫
        (blockInterchange g (𝟙 W ⊗ₘ f)).inv ▷ assocInv (unitObj B) W P' =
      (α_ _ _ _).hom ≫
        assocInv A W P ◁ ((interchanger (g ⊗ₘ 𝟙 W) f).hom ≫ (tensorIdLeft A W f).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P')) ≫
        (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A) (𝟙 W) f).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P') ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ f)) ◁ (k6Gen g W P').hom ≫ (α_ _ _ _).inv := by
  have hC := trTgtIso₁_hom_eq_mirror (W := W) f g
  have hS₁ : (trSrcIso₁Mirror f g).hom ≫ (tensorIdRight g W P).hom ▷ (𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ f)) ≫
      (blockInterchange g (𝟙 W ⊗ₘ f)).inv = (unitBlockMerge g (𝟙 W ⊗ₘ f)).inv := by
    rw [← Category.assoc, trSrcIso₁_tensorIdLeft_mirror, blockInterchange, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id_assoc]
  have hS₂ := trSrcIso₂_tensorIdLeft_mirror (W := W) f g
  have hS₁' : (trSrcIso₁Mirror f g).hom ▷ assocInv (unitObj B) W P' ≫
      (tensorIdRight g W P).hom ▷ (𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ f)) ▷ assocInv (unitObj B) W P' ≫
      (blockInterchange g (𝟙 W ⊗ₘ f)).inv ▷ assocInv (unitObj B) W P' =
      (unitBlockMerge g (𝟙 W ⊗ₘ f)).inv ▷ assocInv (unitObj B) W P' := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, hS₁]
  have hL : (k6Gen g W P).hom ▷ (𝟙 (unitObj B ⊗ W) ⊗ₘ f) ≫ (α_ _ _ _).hom ≫
      (g ⊗ₘ 𝟙 (W ⊗ P)) ◁ (assocInv (unitObj B) W P ◁ (tensorIdLeft (unitObj B) W f).inv ≫
        (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).inv) ≫ (α_ _ _ _).inv ≫
      (blockInterchange g (𝟙 W ⊗ₘ f)).inv ▷ assocInv (unitObj B) W P' =
      (α_ _ _ _).hom ≫ assocInv A W P ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P) ◁ (tensorIdLeft (unitObj B) W f).inv ≫
        (trTgtIso₁Mirror f g).hom) ≫ (assocInvNat g (𝟙 W) f).inv ≫ (unitBlockMerge g (𝟙 W ⊗ₘ f)).inv ▷ assocInv (unitObj B) W P' := by
    calc _ = (assocInvNat g (𝟙 W) (𝟙 P)).inv ▷ (𝟙 (unitObj B ⊗ W) ⊗ₘ f) ≫
            (((tensorIdRight g W P).hom ▷ assocInv (unitObj B) W P) ▷ (𝟙 (unitObj B ⊗ W) ⊗ₘ f) ≫
              ((g ⊗ₘ 𝟙 (W ⊗ P)) ≫ assocInv (unitObj B) W P) ◁ (tensorIdLeft (unitObj B) W f).inv) ≫
            (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (W ⊗ P)) ◁ (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).inv ≫ (α_ _ _ _).inv ≫
            (blockInterchange g (𝟙 W ⊗ₘ f)).inv ▷ assocInv (unitObj B) W P' := by
          simp only [k6Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          bicategory
      _ = (assocInvNat g (𝟙 W) (𝟙 P)).inv ▷ (𝟙 (unitObj B ⊗ W) ⊗ₘ f) ≫
            (((g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 P)) ≫ assocInv (unitObj B) W P) ◁ (tensorIdLeft (unitObj B) W f).inv ≫
              ((tensorIdRight g W P).hom ▷ assocInv (unitObj B) W P) ▷ ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ⊗ₘ f)) ≫
            (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (W ⊗ P)) ◁ (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).inv ≫ (α_ _ _ _).inv ≫
            (blockInterchange g (𝟙 W ⊗ₘ f)).inv ▷ assocInv (unitObj B) W P' := by
          rw [← whisker_exchange ((tensorIdRight g W P).hom ▷ assocInv (unitObj B) W P) (tensorIdLeft (unitObj B) W f).inv]
      _ = ((assocInvNat g (𝟙 W) (𝟙 P)).inv ▷ (𝟙 (unitObj B ⊗ W) ⊗ₘ f) ≫
              ((g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 P)) ≫ assocInv (unitObj B) W P) ◁ (tensorIdLeft (unitObj B) W f).inv) ≫
            (α_ _ _ _).hom ≫
            ((tensorIdRight g W P).hom ▷ (assocInv (unitObj B) W P ≫ ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ⊗ₘ f)) ≫
              (g ⊗ₘ 𝟙 (W ⊗ P)) ◁ (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).inv) ≫ (α_ _ _ _).inv ≫
            (blockInterchange g (𝟙 W ⊗ₘ f)).inv ▷ assocInv (unitObj B) W P' := by
          bicategory
      _ = ((assocInv A W P ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P)) ◁ (tensorIdLeft (unitObj B) W f).inv ≫
              (assocInvNat g (𝟙 W) (𝟙 P)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ⊗ₘ f)) ≫
            (α_ _ _ _).hom ≫
            ((g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 P)) ◁ (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).inv ≫
              (tensorIdRight g W P).hom ▷ ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ f)) ≫ assocInv (unitObj B) W P')) ≫ (α_ _ _ _).inv ≫
            (blockInterchange g (𝟙 W ⊗ₘ f)).inv ▷ assocInv (unitObj B) W P' := by
          rw [← whisker_exchange (assocInvNat g (𝟙 W) (𝟙 P)).inv (tensorIdLeft (unitObj B) W f).inv,
            ← whisker_exchange (tensorIdRight g W P).hom (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).inv]
      _ = (assocInv A W P ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P)) ◁ (tensorIdLeft (unitObj B) W f).inv ≫
            ((assocInvNat g (𝟙 W) (𝟙 P)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ⊗ₘ f) ≫ (α_ _ _ _).hom ≫
              (g ⊗ₘ (𝟙 W ⊗ₘ 𝟙 P)) ◁ (assocInvNat (𝟙 (unitObj B)) (𝟙 W) f).inv ≫ (α_ _ _ _).inv) ≫
            ((tensorIdRight g W P).hom ▷ (𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ f)) ≫ (blockInterchange g (𝟙 W ⊗ₘ f)).inv) ▷
              assocInv (unitObj B) W P' := by
          bicategory
      _ = _ := by
          rw [assocNat_tr_inv₁_mirror f g]
          simp only [Category.assoc, comp_whiskerRight]
          rw [hS₁']
          bicategory
  have hR : (α_ _ _ _).hom ≫
      assocInv A W P ◁ ((interchanger (g ⊗ₘ 𝟙 W) f).hom ≫ (tensorIdLeft A W f).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P')) ≫
      (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A) (𝟙 W) f).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P') ≫ (α_ _ _ _).hom ≫
      (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ f)) ◁ (k6Gen g W P').hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ assocInv A W P ◁ ((interchanger (g ⊗ₘ 𝟙 W) f).hom ≫ (tensorIdLeft A W f).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P') ≫
        (trTgtIso₂Mirror f g).hom) ≫ (assocInvNat g (𝟙 W) f).inv ≫ (unitBlockMerge g (𝟙 W ⊗ₘ f)).inv ▷ assocInv (unitObj B) W P' := by
    calc _ = (α_ _ _ _).hom ≫
            assocInv A W P ◁ ((interchanger (g ⊗ₘ 𝟙 W) f).hom ≫ (tensorIdLeft A W f).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P')) ≫
            (α_ _ _ _).inv ≫
            ((assocInvNat (𝟙 A) (𝟙 W) f).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 P') ≫ (α_ _ _ _).hom ≫
              (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ f)) ◁ (assocInvNat g (𝟙 W) (𝟙 P')).inv ≫ (α_ _ _ _).inv) ≫
            ((𝟙 A ⊗ₘ (𝟙 W ⊗ₘ f)) ◁ (tensorIdRight g W P').hom) ▷ assocInv (unitObj B) W P' := by
          simp only [k6Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          bicategory
      _ = _ := by
          rw [assocNat_tr_inv₂_mirror f g]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, ← whiskerLeft_comp, ← whiskerLeft_comp_assoc]
          rw [hS₂]
  rw [hL, hR, hC]

end Weak

section Struct2

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

variable {P P' W : B} (f : P ⟶ P')

/-- `R_{(U_W)}` under `f ⊗ −`, inverted: `interchanger f (R_W)⁻¹` followed by the unit constraint `ι_{W,I}⁻¹` under `f ⊗ −`. -/
theorem whiskerNatLeft_runitNat_id_inv_mirror :
    (whiskerNatRight (lunitNat (𝟙 W)) f).inv =
      (interchanger (lunit W) f).hom ≫
        (tensorIdLeft (unitObj B) W f).inv ▷ (lunit W ⊗ₘ 𝟙 P') := by
  -- the unit axiom of `R` at `U_W` (`StrongTrans.naturality_id` of `(runitEquiv B).hom`; the weak reading of
  -- `SlotRemovalSteps.runitNat_id`, kept local: G3's `unitloop_weak` states the same `runitNat_id_weak`)
  have hid : lunitNat (𝟙 W) = unitSwapIso ((tensorFun B).mapId (unitObj B, W)) (Iso.refl (𝟙 W)) (lunit W) := by
    have h := (lunitEquiv B).hom.naturality_id W
    simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
    have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectR (unitObj B) B).mapId W) = Iso.refl _ := by
      ext
      show (tensorFun B).map₂ (eqToHom rfl) = _
      rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
    rw [e] at h
    erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, whiskerLeft_id, Category.comp_id] at h
    ext
    rw [unitSwapIso_hom, Iso.refl_inv, whiskerLeft_id, Category.comp_id]
    exact h
  rw [hid]
  simp only [whiskerNatRight, interchanger, unitSwapIso, tensorIdLeft, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  erw [mapComp_hom_comp_map₂_whiskerRight]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  rw [cancel_epi]
  erw [cancel_mono]
  try (congr 1; exact Prod.ext (by simp [prod_comp]) (by simp [prod_comp]))

end Struct2


section Weak2

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `blockInterchange f g` is `interchanger f g` read backwards (the weak-binder twin of `blockInterchange_eq_interchanger_symm`). -/
theorem blockInterchange_eq_interchanger_symm_weak_mirror {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    blockInterchange g f = (interchanger g f).symm := by
  ext
  simp only [blockInterchange, blockUnitMerge, unitBlockMerge, interchanger, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  rw [cancel_epi, cancel_mono]
  congr 1


variable {X' X'' W A : B} (q : X' ⟶ X'') (g : A ⟶ unitObj B)

/-- **Shift 2, the content.** `shiftCellMirror (q ⊗ U_W) g` in letters: the two block interchanges of `q ⊗ U` past `U ⊗ R_W` and `U ⊗ (U_W ⊗ g)`
and `a`'s naturality at `(q, U_W, U_A)` (`assocNatFirst`). Proof: the modification axiom of `ρ` at `(q, U_W)` backwards, the unit axiom of
`R` at `U_W` under `q ⊗ −`, two whisker exchanges and `k16Gen_tensorRight_shift_mirror`. -/
theorem shiftCell_tensorRight_mirror :
    shiftCellMirror (𝟙 W ⊗ₘ q) g =
      𝟙 ((assocInv A W X' ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X') ≫ (lunit W ⊗ₘ 𝟙 X')) ≫ (𝟙 W ⊗ₘ q)) ⊗≫
        assocInv A W X' ◁ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X') ◁ (blockInterchange (lunit W) q).inv ⊗≫
        assocInv A W X' ◁ ((blockInterchange (g ⊗ₘ 𝟙 W) q).inv ▷ (lunit W ⊗ₘ 𝟙 X'')) ⊗≫
        (assocInvNatLast A W q).inv ▷ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X'') ≫ (lunit W ⊗ₘ 𝟙 X'')) ⊗≫
        𝟙 ((𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ≫ (assocInv A W X'' ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X'') ≫ (lunit W ⊗ₘ 𝟙 X''))) := by
  have hρ : (leftTwoUnitorAssocInv W X').hom ▷ (𝟙 W ⊗ₘ q) ≫ (lunitNat (𝟙 W ⊗ₘ q)).inv =
      (α_ _ _ _).hom ≫ assocInv (unitObj B) W X' ◁ (whiskerNatRight (lunitNat (𝟙 W)) q).inv ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 (unitObj B)) (𝟙 W) q).inv ▷ (lunit W ⊗ₘ 𝟙 X'') ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ q)) ◁ (leftTwoUnitorAssocInv W X'').hom := by
    have h0 := rightTwoUnitor_naturality_inv_mirror q (𝟙 W)
    rw [rightTwoUnitorTgtNat_inv_eq_mirror] at h0
    simp only [Category.assoc] at h0
    exact h0.symm
  rw [whiskerNatLeft_runitNat_id_inv_mirror] at hρ
  have hK := k16Gen_tensorRight_shift_mirror (W := W) q g
  rw [shiftCellMirror, blockInterchange_eq_interchanger_symm_weak_mirror q (lunit W),
    blockInterchange_eq_interchanger_symm_weak_mirror q (g ⊗ₘ 𝟙 W), Iso.symm_inv, Iso.symm_inv, evalWindow_inv_mirror]
  calc _ = 𝟙 _ ⊗≫ (k6Gen g W X').hom ▷ ((lunit W ⊗ₘ 𝟙 X') ≫ (𝟙 W ⊗ₘ q)) ⊗≫
          (g ⊗ₘ 𝟙 (W ⊗ X')) ◁ ((leftTwoUnitorAssocInv W X').hom ▷ (𝟙 W ⊗ₘ q) ≫ (lunitNat (𝟙 W ⊗ₘ q)).inv) ⊗≫
          (blockInterchange g (𝟙 W ⊗ₘ q)).inv ▷ lunit (W ⊗ X'') ⊗≫
          (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ◁ (evalWindowMirror X'' W g).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((k6Gen g W X').hom ▷ ((lunit W ⊗ₘ 𝟙 X') ≫ (𝟙 W ⊗ₘ q)) ≫
            ((g ⊗ₘ 𝟙 (W ⊗ X')) ≫ assocInv (unitObj B) W X') ◁ (interchanger (lunit W) q).hom) ⊗≫
          (g ⊗ₘ 𝟙 (W ⊗ X')) ◁ (assocInv (unitObj B) W X' ◁ (tensorIdLeft (unitObj B) W q).inv ≫
            (assocInvNat (𝟙 (unitObj B)) (𝟙 W) q).inv) ▷ (lunit W ⊗ₘ 𝟙 X'') ⊗≫
          (((g ⊗ₘ 𝟙 (W ⊗ X')) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ q))) ◁ (leftTwoUnitorAssocInv W X'').hom ≫
            (blockInterchange g (𝟙 W ⊗ₘ q)).inv ▷ lunit (W ⊗ X'')) ⊗≫
          (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ◁ (evalWindowMirror X'' W g).hom ⊗≫ 𝟙 _ := by
        rw [hρ]
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocInv A W X' ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X')) ◁ (interchanger (lunit W) q).hom ≫
            (k6Gen g W X').hom ▷ ((𝟙 (unitObj B ⊗ W) ⊗ₘ q) ≫ (lunit W ⊗ₘ 𝟙 X''))) ⊗≫
          (g ⊗ₘ 𝟙 (W ⊗ X')) ◁ (assocInv (unitObj B) W X' ◁ (tensorIdLeft (unitObj B) W q).inv ≫
            (assocInvNat (𝟙 (unitObj B)) (𝟙 W) q).inv) ▷ (lunit W ⊗ₘ 𝟙 X'') ⊗≫
          ((blockInterchange g (𝟙 W ⊗ₘ q)).inv ▷ (assocInv (unitObj B) W X'' ≫ (lunit W ⊗ₘ 𝟙 X'')) ≫
            ((𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ≫ (g ⊗ₘ 𝟙 (W ⊗ X''))) ◁ (leftTwoUnitorAssocInv W X'').hom) ⊗≫
          (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ◁ (evalWindowMirror X'' W g).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (k6Gen g W X').hom (interchanger (lunit W) q).hom,
          whisker_exchange (blockInterchange g (𝟙 W ⊗ₘ q)).inv (leftTwoUnitorAssocInv W X'').hom]
    _ = 𝟙 _ ⊗≫ (assocInv A W X' ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X')) ◁ (interchanger (lunit W) q).hom ⊗≫
          ((k6Gen g W X').hom ▷ (𝟙 (unitObj B ⊗ W) ⊗ₘ q) ≫ (α_ _ _ _).hom ≫
            (g ⊗ₘ 𝟙 (W ⊗ X')) ◁ (assocInv (unitObj B) W X' ◁ (tensorIdLeft (unitObj B) W q).inv ≫
              (assocInvNat (𝟙 (unitObj B)) (𝟙 W) q).inv) ≫ (α_ _ _ _).inv ≫
            (blockInterchange g (𝟙 W ⊗ₘ q)).inv ▷ assocInv (unitObj B) W X'') ▷ (lunit W ⊗ₘ 𝟙 X'') ⊗≫
          ((𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ≫ (g ⊗ₘ 𝟙 (W ⊗ X''))) ◁ (leftTwoUnitorAssocInv W X'').hom ⊗≫
          (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ◁ (evalWindowMirror X'' W g).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocInv A W X' ≫ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X')) ◁ (interchanger (lunit W) q).hom ⊗≫
          ((α_ _ _ _).hom ≫
            assocInv A W X' ◁ ((interchanger (g ⊗ₘ 𝟙 W) q).hom ≫ (tensorIdLeft A W q).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X'')) ≫
            (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A) (𝟙 W) q).inv ▷ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X'') ≫ (α_ _ _ _).hom ≫
            (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ◁ (k6Gen g W X'').hom ≫ (α_ _ _ _).inv) ▷ (lunit W ⊗ₘ 𝟙 X'') ⊗≫
          ((𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ≫ (g ⊗ₘ 𝟙 (W ⊗ X''))) ◁ (leftTwoUnitorAssocInv W X'').hom ⊗≫
          (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ◁ (evalWindowMirror X'' W g).hom ⊗≫ 𝟙 _ := by
        rw [hK]
    _ = 𝟙 _ ⊗≫ assocInv A W X' ◁ ((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X') ◁ (interchanger (lunit W) q).hom ⊗≫
          assocInv A W X' ◁ ((interchanger (g ⊗ₘ 𝟙 W) q).hom ▷ (lunit W ⊗ₘ 𝟙 X'')) ⊗≫
          (assocInvNatLast A W q).inv ▷ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X'') ≫ (lunit W ⊗ₘ 𝟙 X'')) ⊗≫
          (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ◁ (((α_ _ _ _).inv ≫ (k6Gen g W X'').hom ▷ (lunit W ⊗ₘ 𝟙 X'') ≫ (α_ _ _ _).hom ≫
            (g ⊗ₘ 𝟙 (W ⊗ X'')) ◁ (leftTwoUnitorAssocInv W X'').hom) ≫ (evalWindowMirror X'' W g).hom) ⊗≫ 𝟙 _ := by
        simp only [assocInvNatLast, Iso.trans_inv, whiskerLeftIso_inv]
        bicategory
    _ = _ := by
        rw [← evalWindow_inv_mirror, Iso.inv_hom_id, whiskerLeft_id]
        bicategory

/-- **Shift 2** — the evaluator `(q ⊗ U_W) ⊙ u`, `q : X' ⟶ X''`, `u : X'' ⊗ W ⟶ T` (a 1-cell on the first factor of the pair).
The window of `(X', W)` is natural in `X'`: `U_{X'} ⊗ R_W` and `U_{X'} ⊗ (U_W ⊗ g)` pass `q ⊗ U` by `blockInterchange q (R_W)`,
`blockInterchange q (U_W ⊗ g)`, and `a_{X',W,A} ⊙ (q ⊗ U_{W⊗A}) = ((q ⊗ U_W) ⊗ U_A) ⊙ a_{X'',W,A}` is `assocNatFirst q W A`.
Proof: unfold `evalGenMirror`; `k6Gen X' W g` against `k6Gen X'' W g` is `assocInvNat`'s pseudofunctoriality in the first strand (`assocNat_natural₁`,
`KappaMirrorGenericCellsNatural`/`PentagonInvPairNatural2`), `leftTwoUnitorAssocInv X' W` against `leftTwoUnitorAssocInv X'' W` is `rightTwoUnitor_naturality`
at `(q, 𝟙 W)`; `lunitNat ((q ⊗ U) ⊙ u)`, `blockUnitMerge ((q ⊗ U) ⊙ u) g` as in `evalGen_comp_evaluator_mirror` (with `(q ⊗ U_W)` for `(U_{X'} ⊗ v)`:
the mirror bookkeeping, `tensorLeftComp` for `tensorRightComp`). -/
theorem evalGen_tensorRight_evaluator_mirror {X' X'' W T A : B} (q : X' ⟶ X'') (u : W ⊗ X'' ⟶ T) (g : A ⟶ unitObj B) :
    evalGenMirror ((𝟙 W ⊗ₘ q) ≫ u) g =
      𝟙 _ ⊗≫
      assocInv A W X' ◁ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X') ◁ ((blockInterchange (lunit W) q).inv ▷ u)) ⊗≫
      assocInv A W X' ◁ ((blockInterchange (g ⊗ₘ 𝟙 W) q).inv ▷ ((lunit W ⊗ₘ 𝟙 X'') ≫ u)) ⊗≫
      (assocInvNatLast A W q).inv ▷ (((g ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 X'') ≫ (lunit W ⊗ₘ 𝟙 X'') ≫ u) ⊗≫
      (𝟙 A ⊗ₘ (𝟙 W ⊗ₘ q)) ◁ evalGenMirror u g ⊗≫
      (tensorIdCompLeft g (𝟙 W ⊗ₘ q) u).hom ▷ lunit T ⊗≫ 𝟙 _ := by
  rw [evalGen_comp_evaluator_shift_mirror, shiftCell_tensorRight_mirror]
  bicategory

end Weak2

end Cattrace.MonoidalBicategory
