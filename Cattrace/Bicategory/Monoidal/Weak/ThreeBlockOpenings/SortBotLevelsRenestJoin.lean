import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsTail

/-!
# Sorting the bottom opening: the join-naturality of the generic renesting (`renestGen_join`)

DAG node `lem_three_block_openings_sort_bot_levels` (G2; hand bc's PLAN.md §7.2 (ii), written by hand rj). Both routes of
`kappaBot_omegaBot_eq_levels` create the three-block box `(Q ⊗ 1) ⊗ ((N ⊗ 1) ⊗ (M ⊗ 1))`, but the bottom route joins the box letter
`Q ⊗ 1_{P'}` (arriving from the right, after passing the closings) in the LEFT-nested world — `innerOpen`'s `unitBlockMerge (Q ⊗ 1) (N ⊗ 1)`
inside the slot and `omegaBotOpenRest`'s `blockUnitMerge ((Q ⊗ 1) ⊗ (N ⊗ 1)) (M ⊗ 1)` — and renests afterwards (`tail_hom`:
`renestGen cP cS cR (Q ⊗ 1) (N ⊗ 1) (M ⊗ 1)`), while the canonical route joins it RIGHT-nested (`boxQGen`'s
`unitBlockMerge (Q ⊗ 1_{P'}) ((N ⊗ 1) ⊗ (M ⊗ 1))`) after `Q ⊗ 1` has passed `a•` by `k6Gen`. With the letters free
(`c_i : I ⟶ A_i`, `b₂ : A₂ ⟶ B₂`, `b₃ : A₃ ⟶ B₃`, the box letter `q : A₁ ⟶ B₁`):

* `joinLeftNested q b₂ b₃ : ((U_{A₁} ⊗ b₂) ⊗ b₃) ⊙ ((q ⊗ U_{B₂}) ⊗ U_{B₃}) ≅ (q ⊗ b₂) ⊗ b₃` — the left-nested join, `compTensorRightId` then
  `unitBlockMerge q b₂` in the first slot (the shape the bottom route's two joins take once lifted out of the slot `(−) ⊗ C'_R`).
* The box level: `assocInvNat_join_raw` — the pseudonaturality cell of `a•` at `(q, b₂, b₃)` as the pasting of the cells at `(U_{A₁}, b₂, b₃)`
  and `(q, U_{B₂}, U_{B₃})` (`StrongTrans.naturality_iso_comp_hom` along the unitors `(λ_ q, ρ_ b₂, ρ_ b₃)`); `assocTarget_constraint_join`,
  `assocSource_constraint_join` — its two constraint parts are `tensorIdRight` + `unitBlockMerge q (b₂ ⊗ b₃)` and `joinLeftNested q b₂ b₃`;
  `assocInvNat_join` / `assocInvNat_join_inv` — the identity between `a•`'s naturality and the two joins.
* `renestGen_join`: renesting at `b₁ = U_{A₁}`, then `q ⊗ U` past the created `a•_{A₁,B₂,B₃}` (`k6Gen q B₂ B₃`), then the right-nested join
  `unitBlockMerge q (b₂ ⊗ b₃)` EQUALS the left-nested join `joinLeftNested q b₂ b₃` followed by the renesting at `b₁ = q`.

Namespace `Cattrace.MonoidalBicategory`; binder `[MonoidalBicategoryStruct B]` for the raw pasting, `[MonoidalBicategoryWeak B]` (that of
`unitBlockMerge`, `renestGen`) for the rest.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Raw

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {A₁ A₂ A₃ B₁ B₂ B₃ : B}
  (q : A₁ ⟶ B₁) (b₂ : A₂ ⟶ B₂) (b₃ : A₃ ⟶ B₃)

/-- `a•_{(q, b₂, b₃)}` as the pasting of `a•_{(U_{A₁}, b₂, b₃)}` and `a•_{(q, U_{B₂}, U_{B₃})}`, raw constraints: the form of
`StrongTrans.naturality_iso_comp_hom` at `a• = (assocEquiv B).inv` along `(λ_ q, ρ_ b₂, ρ_ b₃) : (U, b₂, b₃) ⊙ (q, U, U) ≅ (q, b₂, b₃)`,
the constraints of `Pseudofunctor.comp` written out (as `AssocInvSlotCompFirst.assocInvNat_comp_id_id_raw`, with all three slots composite). -/
theorem assocInvNat_join_raw :
    (assocInvNat q b₂ b₃).hom =
      ((tensorFun B).map₂ ((λ_ q).inv ×ₘ (tensorFun B).map₂ ((ρ_ b₂).inv ×ₘ (ρ_ b₃).inv)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A₁ ≫ q) ×ₘ ((tensorFun B).mapComp (b₂ ×ₘ b₃) (𝟙 B₂ ×ₘ 𝟙 B₃)).hom) ≫
            ((tensorFun B).mapComp (𝟙 A₁ ×ₘ (b₂ ⊗ₘ b₃)) (q ×ₘ (𝟙 B₂ ⊗ₘ 𝟙 B₃))).hom) ▷ assocInv B₁ B₂ B₃ ≫
        (α_ _ _ _).hom ≫ (𝟙 A₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ◁ (assocInvNat q (𝟙 B₂) (𝟙 B₃)).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 A₁) b₂ b₃).hom ▷ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃) ≫ (α_ _ _ _).hom ≫
        assocInv A₁ A₂ A₃ ◁ ((((tensorFun B).mapComp ((𝟙 A₁ ⊗ₘ b₂) ×ₘ b₃) ((q ⊗ₘ 𝟙 B₂) ×ₘ 𝟙 B₃)).inv ≫
            (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 A₁ ×ₘ b₂) (q ×ₘ 𝟙 B₂)).inv ×ₘ 𝟙 (b₃ ≫ 𝟙 B₃))) ≫
          (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ q).hom ×ₘ (ρ_ b₂).hom) ×ₘ (ρ_ b₃).hom)) := by
  have h := (assocEquiv B).inv.naturality_iso_comp_hom (𝟙 A₁ ×ₘ (b₂ ×ₘ b₃)) (q ×ₘ (𝟙 B₂ ×ₘ 𝟙 B₃))
    ((λ_ q).prod ((ρ_ b₂).prod (ρ_ b₃)))
  simp only [Pseudofunctor.comp_mapComp] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (𝟙 A₁ ×ₘ (b₂ ×ₘ b₃)) (q ×ₘ (𝟙 B₂ ×ₘ 𝟙 B₃))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id] at h
  exact h

end Raw

section Join

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {A₁ A₂ A₃ B₁ B₂ B₃ : B}
  (q : A₁ ⟶ B₁) (b₂ : A₂ ⟶ B₂) (b₃ : A₃ ⟶ B₃)

/-- The left-nested join of the box letter `q` to the two-block box `(U_{A₁} ⊗ b₂) ⊗ b₃`:
`((U_{A₁} ⊗ b₂) ⊗ b₃) ⊙ ((q ⊗ U_{B₂}) ⊗ U_{B₃}) ≅ (q ⊗ b₂) ⊗ b₃` — the tensorator `compTensorRightId b₃ (U_{A₁} ⊗ b₂) (q ⊗ U_{B₂})`
isolating the first slot, then `unitBlockMerge q b₂` in it. -/
def joinLeftNested : ((𝟙 A₁ ⊗ₘ b₂) ⊗ₘ b₃) ≫ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃) ≅ (q ⊗ₘ b₂) ⊗ₘ b₃ :=
  compTensorRightId b₃ (𝟙 A₁ ⊗ₘ b₂) (q ⊗ₘ 𝟙 B₂) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (unitBlockMerge q b₂) (Iso.refl b₃))

/-- The source constraint of `a•` (the pseudofunctor `assocTarget = ⊗ ∘ (1 × ⊗)`) at `(U, b₂, b₃) ⊙ (q, U, U)` against `(q, b₂, b₃)`, read
backwards, is the unit constraint `tensorIdRight q B₂ B₃` in the slot `U_{A₁} ⊗ (b₂ ⊗ b₃) ⊙ (−)` followed by the right-nested join
`unitBlockMerge q (b₂ ⊗ b₃)`. Componentwise in `B × B`: the first slot is `λ_ q`; the second is the unit axiom `map₂_right_unitor` of `⊗` at
`(b₂, b₃)`. -/
theorem assocTarget_constraint_join :
    (𝟙 A₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ◁ (tensorIdRight q B₂ B₃).hom ≫ (unitBlockMerge q (b₂ ⊗ₘ b₃)).hom =
      ((tensorFun B).mapComp (𝟙 A₁ ×ₘ (b₂ ⊗ₘ b₃)) (q ×ₘ (𝟙 B₂ ⊗ₘ 𝟙 B₃))).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 A₁ ≫ q) ×ₘ ((tensorFun B).mapComp (b₂ ×ₘ b₃) (𝟙 B₂ ×ₘ 𝟙 B₃)).inv) ≫
        (tensorFun B).map₂ ((λ_ q).hom ×ₘ (tensorFun B).map₂ ((ρ_ b₂).hom ×ₘ (ρ_ b₃).hom)) := by
  have c2 : ∀ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z),
      (tensorFun B).map x ◁ (tensorFun B).map₂ η =
        ((tensorFun B).mapComp x y).inv ≫ (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
    intros; rw [(tensorFun B).map₂_whisker_left]; simp
  simp only [unitBlockMerge, tensorIdRight, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  rw [c2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext (by simp) ?_
  show (b₂ ⊗ₘ b₃) ◁ ((tensorFun B).mapId (B₂, B₃)).hom ≫ (ρ_ (b₂ ⊗ₘ b₃)).hom =
    ((tensorFun B).mapComp (b₂ ×ₘ b₃) (𝟙 B₂ ×ₘ 𝟙 B₃)).inv ≫ (tensorFun B).map₂ ((ρ_ b₂).hom ×ₘ (ρ_ b₃).hom)
  rw [← cancel_epi ((tensorFun B).mapComp (b₂ ×ₘ b₃) (𝟙 B₂ ×ₘ 𝟙 B₃)).hom, Iso.hom_inv_id_assoc]
  exact ((tensorFun B).map₂_right_unitor (b₂ ×ₘ b₃)).symm

/-- `assocTarget_constraint_join` in the cancelling form met in `assocInvNat_join`: `tensorIdRight`, `unitBlockMerge` and the raw source
constraint of `assocInvNat_join_raw` compose to the identity. -/
theorem assocTarget_constraint_join_cancel :
    (𝟙 A₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ◁ (tensorIdRight q B₂ B₃).hom ≫ (unitBlockMerge q (b₂ ⊗ₘ b₃)).hom ≫
      (tensorFun B).map₂ ((λ_ q).inv ×ₘ (tensorFun B).map₂ ((ρ_ b₂).inv ×ₘ (ρ_ b₃).inv)) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 A₁ ≫ q) ×ₘ ((tensorFun B).mapComp (b₂ ×ₘ b₃) (𝟙 B₂ ×ₘ 𝟙 B₃)).hom) ≫
      ((tensorFun B).mapComp (𝟙 A₁ ×ₘ (b₂ ⊗ₘ b₃)) (q ×ₘ (𝟙 B₂ ⊗ₘ 𝟙 B₃))).hom = 𝟙 _ := by
  rw [← Category.assoc, assocTarget_constraint_join]
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc]
  rw [Iso.inv_comp_eq_id]
  have hΘ : ((𝟙 (𝟙 A₁ ≫ q) ×ₘ ((tensorFun B).mapComp (b₂ ×ₘ b₃) (𝟙 B₂ ×ₘ 𝟙 B₃)).inv) ≫
          ((λ_ q).hom ×ₘ (tensorFun B).map₂ ((ρ_ b₂).hom ×ₘ (ρ_ b₃).hom)) ≫
            ((λ_ q).inv ×ₘ (tensorFun B).map₂ ((ρ_ b₂).inv ×ₘ (ρ_ b₃).inv)) ≫
              (𝟙 (𝟙 A₁ ≫ q) ×ₘ ((tensorFun B).mapComp (b₂ ×ₘ b₃) (𝟙 B₂ ×ₘ 𝟙 B₃)).hom) :
        (𝟙 A₁ ×ₘ (b₂ ⊗ₘ b₃)) ≫ (q ×ₘ (𝟙 B₂ ⊗ₘ 𝟙 B₃)) ⟶ (𝟙 A₁ ×ₘ (b₂ ⊗ₘ b₃)) ≫ (q ×ₘ (𝟙 B₂ ⊗ₘ 𝟙 B₃))) = 𝟙 _ := by
    refine Prod.ext (by simp) ?_
    show ((tensorFun B).mapComp (b₂ ×ₘ b₃) (𝟙 B₂ ×ₘ 𝟙 B₃)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod (ρ_ b₂) (ρ_ b₃))).hom ≫ ((tensorFun B).map₂Iso (Iso.prod (ρ_ b₂) (ρ_ b₃))).inv ≫
        ((tensorFun B).mapComp (b₂ ×ₘ b₃) (𝟙 B₂ ×ₘ 𝟙 B₃)).hom = 𝟙 _
    rw [Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  rw [hΘ, PrelaxFunctor.map₂_id, Category.id_comp]

/-- The target constraint of `a•` (the pseudofunctor `assocSource = ⊗ ∘ (⊗ × 1)`) at `(U, b₂, b₃) ⊙ (q, U, U)` against `(q, b₂, b₃)` is the
left-nested join `joinLeftNested q b₂ b₃` (both are `⊗.mapComp⁻¹ ≫ ⊗.map₂ (−)`; the two 2-cells of `B × B` agree componentwise). -/
theorem assocSource_constraint_join :
    (((tensorFun B).mapComp ((𝟙 A₁ ⊗ₘ b₂) ×ₘ b₃) ((q ⊗ₘ 𝟙 B₂) ×ₘ 𝟙 B₃)).inv ≫
        (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 A₁ ×ₘ b₂) (q ×ₘ 𝟙 B₂)).inv ×ₘ 𝟙 (b₃ ≫ 𝟙 B₃))) ≫
      (tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ q).hom ×ₘ (ρ_ b₂).hom) ×ₘ (ρ_ b₃).hom) =
    (joinLeftNested q b₂ b₃).hom := by
  simp only [joinLeftNested, compTensorRightId, unitBlockMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Category.assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- **The box-level identity.** `q ⊗ U` past `a•_{A₁,B₂,B₃}` (`k6Gen`), the right-nested join, then `a•`'s naturality at `(q, b₂, b₃)`,
equals `a•`'s naturality at `(U_{A₁}, b₂, b₃)` then the left-nested join under `a•_{A₁,A₂,A₃}`: `assocInvNat_join_raw` with its constraints
identified by `assocTarget_constraint_join_cancel` and `assocSource_constraint_join`; the two `assocInvNat q U U` cells of `k6Gen` and of the
raw pasting cancel. -/
theorem assocInvNat_join :
    (𝟙 A₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ◁ (k6Gen q B₂ B₃).hom ≫ (α_ _ _ _).inv ≫
        (unitBlockMerge q (b₂ ⊗ₘ b₃)).hom ▷ assocInv B₁ B₂ B₃ ≫ (assocInvNat q b₂ b₃).hom =
      (α_ _ _ _).inv ≫ (assocInvNat (𝟙 A₁) b₂ b₃).hom ▷ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃) ≫ (α_ _ _ _).hom ≫
        assocInv A₁ A₂ A₃ ◁ (joinLeftNested q b₂ b₃).hom := by
  rw [assocInvNat_join_raw, assocSource_constraint_join]
  simp only [k6Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc _ = (𝟙 A₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ◁ (assocInvNat q (𝟙 B₂) (𝟙 B₃)).inv ≫ (α_ _ _ _).inv ≫
        ((𝟙 A₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ◁ (tensorIdRight q B₂ B₃).hom ≫ (unitBlockMerge q (b₂ ⊗ₘ b₃)).hom ≫
          (tensorFun B).map₂ ((λ_ q).inv ×ₘ (tensorFun B).map₂ ((ρ_ b₂).inv ×ₘ (ρ_ b₃).inv)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A₁ ≫ q) ×ₘ ((tensorFun B).mapComp (b₂ ×ₘ b₃) (𝟙 B₂ ×ₘ 𝟙 B₃)).hom) ≫
          ((tensorFun B).mapComp (𝟙 A₁ ×ₘ (b₂ ⊗ₘ b₃)) (q ×ₘ (𝟙 B₂ ⊗ₘ 𝟙 B₃))).hom) ▷ assocInv B₁ B₂ B₃ ≫
        (α_ _ _ _).hom ≫ (𝟙 A₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ◁ (assocInvNat q (𝟙 B₂) (𝟙 B₃)).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat (𝟙 A₁) b₂ b₃).hom ▷ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃) ≫ (α_ _ _ _).hom ≫
        assocInv A₁ A₂ A₃ ◁ (joinLeftNested q b₂ b₃).hom := by
          bicategory
    _ = _ := by
          rw [assocTarget_constraint_join_cancel]
          simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- `assocInvNat_join` in the `.inv` form the renesting cells have: `a•`'s naturality at `(U_{A₁}, b₂, b₃)` inverted (left-nested box to
right-nested box with `a•_{A₁,B₂,B₃}` after it), the letter past that `a•` (`k6Gen`), the right-nested join — equals the left-nested join
then the inverted naturality at `(q, b₂, b₃)`. -/
theorem assocInvNat_join_inv :
    (assocInvNat (𝟙 A₁) b₂ b₃).inv ▷ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃) ≫ (α_ _ _ _).hom ≫
        (𝟙 A₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ◁ (k6Gen q B₂ B₃).hom ≫ (α_ _ _ _).inv ≫
        (unitBlockMerge q (b₂ ⊗ₘ b₃)).hom ▷ assocInv B₁ B₂ B₃ =
      (α_ _ _ _).hom ≫ assocInv A₁ A₂ A₃ ◁ (joinLeftNested q b₂ b₃).hom ≫ (assocInvNat q b₂ b₃).inv := by
  rw [← cancel_mono (assocInvNat q b₂ b₃).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [assocInvNat_join]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]

variable (c₁ : unitObj B ⟶ A₁) (c₂ : unitObj B ⟶ A₂) (c₃ : unitObj B ⟶ A₃)

/-- **The join-naturality of the renesting.** The renesting at the unit box letter, `renestGen c₁ c₂ c₃ (U_{A₁}) b₂ b₃`, whiskered by the
arriving letter `(q ⊗ U_{B₂}) ⊗ U_{B₃}`; then the letter past the created `a•_{A₁,B₂,B₃}` (`k6Gen q B₂ B₃`, i.e. `assocInvNat q U U` and the
unit constraint `tensorIdRight`); then the right-nested join `unitBlockMerge q (b₂ ⊗ b₃)` — equals the left-nested join
`joinLeftNested q b₂ b₃` under the left-nested prefix, then the renesting at `q`. Both sides are 2-cells
`L•_I ⊙ (L•_I ⊗ U) ⊙ ((c₁ ⊗ c₂) ⊗ c₃) ⊙ ((U_{A₁} ⊗ b₂) ⊗ b₃) ⊙ ((q ⊗ U) ⊗ U) ⟶ L•_I ⊙ (U ⊗ L•_I) ⊙ (c₁ ⊗ (c₂ ⊗ c₃)) ⊙ (q ⊗ (b₂ ⊗ b₃)) ⊙ a•_{B₁,B₂,B₃}`.

PROOF. `renestGen` is `lunitInvUnitSplit`, `(assocInvNat c₁ c₂ c₃)⁻¹`, `(assocInvNat b₁ b₂ b₃)⁻¹` under their factors. The third cell with the
letter cells is the box-level identity `assocInvNat_join_inv` under the prefix `L•_I ⊙ (U ⊗ L•_I) ⊙ (c₁ ⊗ (c₂ ⊗ c₃))`; after it the join
`joinLeftNested` sits behind `(assocInvNat c₁ c₂ c₃)⁻¹` and `lunitInvUnitSplit`, which act on factors disjoint from it, so two
`whisker_exchange`s move it to the front, where it is the right side's first cell; the glue is `bicategory`. -/
theorem renestGen_join :
    (renestGen c₁ c₂ c₃ (𝟙 A₁) b₂ b₃).hom ▷ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (c₁ ⊗ₘ (c₂ ⊗ₘ c₃))) ◁
        ((𝟙 A₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ◁ (k6Gen q B₂ B₃).hom) ⊗≫
      (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (c₁ ⊗ₘ (c₂ ⊗ₘ c₃))) ◁
        ((unitBlockMerge q (b₂ ⊗ₘ b₃)).hom ▷ assocInv B₁ B₂ B₃) ⊗≫
      𝟙 _ =
    𝟙 _ ⊗≫
      (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((c₁ ⊗ₘ c₂) ⊗ₘ c₃)) ◁
        (joinLeftNested q b₂ b₃).hom ⊗≫
      (renestGen c₁ c₂ c₃ q b₂ b₃).hom := by
  calc _ = 𝟙 _ ⊗≫
        lunitInvUnitSplit.hom ▷ (((c₁ ⊗ₘ c₂) ⊗ₘ c₃) ≫ ((𝟙 A₁ ⊗ₘ b₂) ⊗ₘ b₃) ≫ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ◁
          ((assocInvNat c₁ c₂ c₃).inv ▷ (((𝟙 A₁ ⊗ₘ b₂) ⊗ₘ b₃) ≫ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (c₁ ⊗ₘ (c₂ ⊗ₘ c₃))) ◁
          ((assocInvNat (𝟙 A₁) b₂ b₃).inv ▷ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃) ≫ (α_ _ _ _).hom ≫
            (𝟙 A₁ ⊗ₘ (b₂ ⊗ₘ b₃)) ◁ (k6Gen q B₂ B₃).hom ≫ (α_ _ _ _).inv ≫
            (unitBlockMerge q (b₂ ⊗ₘ b₃)).hom ▷ assocInv B₁ B₂ B₃) ⊗≫
        𝟙 _ := by
          simp only [renestGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
            Iso.symm_hom, Category.id_comp, Category.comp_id]
          bicategory
    -- the box level
    _ = 𝟙 _ ⊗≫
        lunitInvUnitSplit.hom ▷ (((c₁ ⊗ₘ c₂) ⊗ₘ c₃) ≫ ((𝟙 A₁ ⊗ₘ b₂) ⊗ₘ b₃) ≫ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ◁
          ((assocInvNat c₁ c₂ c₃).inv ▷ (((𝟙 A₁ ⊗ₘ b₂) ⊗ₘ b₃) ≫ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (c₁ ⊗ₘ (c₂ ⊗ₘ c₃))) ◁
          ((α_ _ _ _).hom ≫ assocInv A₁ A₂ A₃ ◁ (joinLeftNested q b₂ b₃).hom ≫ (assocInvNat q b₂ b₃).inv) ⊗≫
        𝟙 _ := by
          rw [assocInvNat_join_inv]
    -- the join past `(assocInvNat c₁ c₂ c₃)⁻¹` (disjoint factors)
    _ = 𝟙 _ ⊗≫
        lunitInvUnitSplit.hom ▷ (((c₁ ⊗ₘ c₂) ⊗ₘ c₃) ≫ ((𝟙 A₁ ⊗ₘ b₂) ⊗ₘ b₃) ≫ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ◁
          ((assocInvNat c₁ c₂ c₃).inv ▷ (((𝟙 A₁ ⊗ₘ b₂) ⊗ₘ b₃) ≫ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃)) ≫
            ((c₁ ⊗ₘ (c₂ ⊗ₘ c₃)) ≫ assocInv A₁ A₂ A₃) ◁ (joinLeftNested q b₂ b₃).hom) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (c₁ ⊗ₘ (c₂ ⊗ₘ c₃))) ◁
          (assocInvNat q b₂ b₃).inv ⊗≫
        𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
        lunitInvUnitSplit.hom ▷ (((c₁ ⊗ₘ c₂) ⊗ₘ c₃) ≫ ((𝟙 A₁ ⊗ₘ b₂) ⊗ₘ b₃) ≫ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ◁
          ((assocInv (unitObj B) (unitObj B) (unitObj B) ≫ ((c₁ ⊗ₘ c₂) ⊗ₘ c₃)) ◁ (joinLeftNested q b₂ b₃).hom ≫
            (assocInvNat c₁ c₂ c₃).inv ▷ ((q ⊗ₘ b₂) ⊗ₘ b₃)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (c₁ ⊗ₘ (c₂ ⊗ₘ c₃))) ◁
          (assocInvNat q b₂ b₃).inv ⊗≫
        𝟙 _ := by
          rw [whisker_exchange]
    -- the join past `lunitInvUnitSplit` (disjoint factors)
    _ = 𝟙 _ ⊗≫
        (lunitInvUnitSplit.hom ▷ (((c₁ ⊗ₘ c₂) ⊗ₘ c₃) ≫ ((𝟙 A₁ ⊗ₘ b₂) ⊗ₘ b₃) ≫ ((q ⊗ₘ 𝟙 B₂) ⊗ₘ 𝟙 B₃)) ≫
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ◁
            (((c₁ ⊗ₘ c₂) ⊗ₘ c₃) ◁ (joinLeftNested q b₂ b₃).hom)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ◁
          ((assocInvNat c₁ c₂ c₃).inv ▷ ((q ⊗ₘ b₂) ⊗ₘ b₃)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (c₁ ⊗ₘ (c₂ ⊗ₘ c₃))) ◁
          (assocInvNat q b₂ b₃).inv ⊗≫
        𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫
        ((lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁ (((c₁ ⊗ₘ c₂) ⊗ₘ c₃) ◁ (joinLeftNested q b₂ b₃).hom) ≫
          lunitInvUnitSplit.hom ▷ (((c₁ ⊗ₘ c₂) ⊗ₘ c₃) ≫ ((q ⊗ₘ b₂) ⊗ₘ b₃))) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ◁
          ((assocInvNat c₁ c₂ c₃).inv ▷ ((q ⊗ₘ b₂) ⊗ₘ b₃)) ⊗≫
        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (c₁ ⊗ₘ (c₂ ⊗ₘ c₃))) ◁
          (assocInvNat q b₂ b₃).inv ⊗≫
        𝟙 _ := by
          rw [whisker_exchange]
    -- the right side: `joinLeftNested` under the left-nested prefix, then `renestGen` at `q`
    _ = _ := by
          simp only [renestGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
            Iso.symm_hom, Category.id_comp, Category.comp_id]
          bicategory

end Join

end Cattrace.MonoidalBicategory
