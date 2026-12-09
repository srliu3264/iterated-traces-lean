import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural

/-!
# The k15 transports in the 1st and 3rd slots: `pentagonInvPair` natural along `f : X ⟶ X'` and along `h : Z ⟶ Z'`

The companions of `PentagonInvPairNatural` (slots 4 and 2), in the same shape family: `pentSrc₁`/`pentTgt₁`, `pentSrc₃`/`pentTgt₃`
with the letters in place, their `_eq` unfoldings, and `pentagonInvPair_natural₁`, `pentagonInvPair_natural₃` — instances of the
modification axiom `pentagonInvPair_isModif` at `(f, U, U, U)` and `(U, U, h, U)`, the squares read with the unit constraints of `⊗`
(none are needed in the 3rd slot). Consumers: the unit pentagon of the eval link's post-braid sorting (rightB, EVAL_LINK_PLAN.md §5c)
and the Boxes identity (rj; the slot→carried cells natural in the box along `u = Q ⊗ U_{P'}`, slot 1).

Also here: `k6GenRight` (`k6Gen` in the slot `− ⊗ U_V`) and `assocInvNatRight` (`a•`'s naturality under `− ⊗ U_W`), with their
`whiskerNatRight` readings; the unit axiom `assocNat_id_id_id_conj` of `a` at three identities; and the naturality of `a`, `a•` in a unit
constraint of `⊗` at one strand (`assocNat_unitNest_last`, `assocInvNat_unitNest_mid`). `a`'s naturality in a 2-cell of its last
strand is su's `assocNat_natural₃_weak` (KappaMirrorGenericCellsNatural). Binders: the weakest class that has the cells.
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section ProdConj

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A whiskering of a product square by a pair `(ψ, 𝟙)` on its upper-left side is the whiskering of its first component
(the mirror of `prodSq_whiskerRight_snd`). -/
theorem prodSq_whiskerRight_fst {P Q R S : C} {x₀ x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (ψ : x₀ ≅ x) (n : x ≫ s ≅ t ≫ y)
    {P₂ Q₂ R₂ S₂ : D} {x₂ : P₂ ⟶ Q₂} {s₂ : Q₂ ⟶ R₂} {t₂ : P₂ ⟶ S₂} {y₂ : S₂ ⟶ R₂} (m : x₂ ≫ s₂ ≅ t₂ ≫ y₂) :
    whiskerRightIso (Iso.prod ψ (Iso.refl x₂)) (s ×ₘ s₂) ≪≫
        (Iso.prod n m : (x ×ₘ x₂) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂) ≫ (y ×ₘ y₂)) =
      (Iso.prod (whiskerRightIso ψ s ≪≫ n) m : (x₀ ×ₘ x₂) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂) ≫ (y ×ₘ y₂)) := by
  ext <;> simp

end ProdConj

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `⊗` applied to `(𝟙 f, p ≫ q)` splits (`𝟙 f ≫ 𝟙 f = 𝟙 f`). -/
theorem tensor_map₂_prod_id_comp {X X' Y Y' : B} (f : X ⟶ X') {a b c : Y ⟶ Y'} (p : a ⟶ b) (q : b ⟶ c) :
    (tensorFun B).map₂ (𝟙 f ×ₘ (p ≫ q) : (f ×ₘ a) ⟶ (f ×ₘ c)) =
      (tensorFun B).map₂ (𝟙 f ×ₘ p : (f ×ₘ a) ⟶ (f ×ₘ b)) ≫ (tensorFun B).map₂ (𝟙 f ×ₘ q : (f ×ₘ b) ⟶ (f ×ₘ c)) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- `k6Gen` in the slot `− ⊗ U_V`: `a•_{−,A,A'} ⊗ U_V` along `f` — the tensorator, `⊗` applied to `(k6Gen⁻¹, 𝟙)`, the tensorator back. -/
def k6GenRight {X X' : B} (f : X ⟶ X') (A A' V : B) :
    ((f ⊗ₘ 𝟙 (A ⊗ A')) ⊗ₘ 𝟙 V) ≫ (assocInv X' A A' ⊗ₘ 𝟙 V) ≅
      (assocInv X A A' ⊗ₘ 𝟙 V) ≫ (((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 V) :=
  tensorRightComp (f ⊗ₘ 𝟙 (A ⊗ A')) (assocInv X' A A') V ≪≫
    (tensorFun B).map₂Iso (Iso.prod (k6Gen f A A').symm (Iso.refl (𝟙 V))) ≪≫
    (tensorRightComp (assocInv X A A') ((f ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 A') V).symm

/-- `k6GenRight` is the naturality square `whiskerNatRight (k6Gen f A A').symm (𝟙 V)` (`λ_ (𝟙 V) = ρ_ (𝟙 V)`). -/
theorem k6GenRight_eq_whiskerNatRight {X X' : B} (f : X ⟶ X') (A A' V : B) :
    k6GenRight f A A' V = whiskerNatRight (k6Gen f A A').symm (𝟙 V) := by
  ext
  simp only [k6GenRight, tensorRightComp, whiskerNatRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp [Bicategory.unitors_equal])

/-- `a•_{(f,g,h)} ⊗ U_W`: the naturality of `a•` at `(f, g, h)` under `− ⊗ U_W` — the tensorator, `⊗` applied to `(a•_{(f,g,h)}, 𝟙)`,
the tensorator back. -/
def assocInvNatRight {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (W : B) :
    ((f ⊗ₘ (g ⊗ₘ h)) ⊗ₘ 𝟙 W) ≫ (assocInv X' Y' Z' ⊗ₘ 𝟙 W) ≅ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ (((f ⊗ₘ g) ⊗ₘ h) ⊗ₘ 𝟙 W) :=
  tensorRightComp (f ⊗ₘ (g ⊗ₘ h)) (assocInv X' Y' Z') W ≪≫
    (tensorFun B).map₂Iso (Iso.prod (assocInvNat f g h) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (assocInv X Y Z) ((f ⊗ₘ g) ⊗ₘ h) W).symm

/-- `assocInvNatRight` is the naturality square `whiskerNatRight (assocInvNat f g h) (𝟙 W)`. -/
theorem assocInvNatRight_eq_whiskerNatRight {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (W : B) :
    assocInvNatRight f g h W = whiskerNatRight (assocInvNat f g h) (𝟙 W) := by
  ext
  simp only [assocInvNatRight, tensorRightComp, whiskerNatRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp [Bicategory.unitors_equal])

/-- `k6Gen` read backwards: the unit constraint `tensorIdRight⁻¹` in front of `a•`'s naturality at `(g, U_A, U_W)`. -/
theorem k6Gen_symm_eq {X Y : B} (g : X ⟶ Y) (A W : B) :
    (k6Gen g A W).symm = whiskerRightIso (tensorIdRight g A W).symm (assocInv Y A W) ≪≫ assocInvNat g (𝟙 A) (𝟙 W) := by
  ext
  simp only [k6Gen, Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom, Iso.symm_inv]

/-- The pair of identities on `(f, g)` with the unit constraint `ι_{Z,W}`, carried through `assocSource = ⊗ ∘ (⊗ × 1)`, is
`tensorIdRight (f ⊗ₘ g) Z W` (`assocSource_map₂Iso_refl_refl_mapId` with the first strand free). -/
theorem assocSource_map₂Iso_mapId_last {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') (Z W : B) :
    (assocSource B (tensorFun B)).map₂Iso
        (Iso.prod (Iso.refl f) (Iso.prod (Iso.refl g) ((tensorFun B).mapId (Z, W))) :
          (f ×ₘ (g ×ₘ (𝟙 Z ⊗ₘ 𝟙 W))) ≅ (f ×ₘ (g ×ₘ 𝟙 (Z ⊗ W)))) =
      tensorIdRight (f ⊗ₘ g) Z W := by
  ext
  show (tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 g : (f ×ₘ g) ⟶ (f ×ₘ g)) ×ₘ
      ((tensorFun B).mapId (Z, W)).hom) :
        ((f ⊗ₘ g) ×ₘ (𝟙 Z ⊗ₘ 𝟙 W)) ⟶ ((f ⊗ₘ g) ×ₘ 𝟙 (Z ⊗ W))) = _
  rw [← prod_id, PrelaxFunctor.map₂_id]
  rfl

/-- `a_{(f,g,U_{Z⊗W})}` through `a_{(f,g,U_Z ⊗ U_W)}`: the naturality of the naturality cell of `a` in the unit constraint `ι_{Z,W}` of
its last strand (`assocNat_id_id_unitNest_eq` with the first strand free). -/
theorem assocNat_unitNest_last {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') (Z W : B) :
    assocNat f g (𝟙 (Z ⊗ W)) =
      whiskerRightIso (tensorIdRight (f ⊗ₘ g) Z W).symm (assoc X' Y' (Z ⊗ W)) ≪≫
        assocNat f g (𝟙 Z ⊗ₘ 𝟙 W) ≪≫
        whiskerLeftIso (assoc X Y (Z ⊗ W)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (tensorIdRight g Z W))) := by
  have h := (assocEquiv B).hom.naturality_naturality_iso
    (Iso.prod (Iso.refl f) (Iso.prod (Iso.refl g) ((tensorFun B).mapId (Z, W))) :
      (f ×ₘ (g ×ₘ (𝟙 Z ⊗ₘ 𝟙 W))) ≅ (f ×ₘ (g ×ₘ 𝟙 (Z ⊗ W))))
  refine h.trans ?_
  rw [← assocSource_map₂Iso_mapId_last]
  rfl

/-- `a•_{(f,U_{Y⊗Z},U_W)}` through `a•_{(f,U_Y ⊗ U_Z,U_W)}`: the naturality of the naturality cell of `a•` in the unit constraint
`ι_{Y,Z}` of its middle strand. -/
theorem assocInvNat_unitNest_mid {X X' : B} (f : X ⟶ X') (Y Z W : B) :
    assocInvNat f (𝟙 (Y ⊗ Z)) (𝟙 W) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (tensorIdLeft Y Z (𝟙 W)))).symm (assocInv X' (Y ⊗ Z) W) ≪≫
        assocInvNat f (𝟙 Y ⊗ₘ 𝟙 Z) (𝟙 W) ≪≫
        whiskerLeftIso (assocInv X (Y ⊗ Z) W) ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight f Y Z) (Iso.refl (𝟙 W)))) := by
  have h := (assocEquiv B).inv.naturality_naturality_iso
    (Iso.prod (Iso.refl f) (Iso.prod ((tensorFun B).mapId (Y, Z)) (Iso.refl (𝟙 W))) :
      (f ×ₘ ((𝟙 Y ⊗ₘ 𝟙 Z) ×ₘ 𝟙 W)) ≅ (f ×ₘ (𝟙 (Y ⊗ Z) ×ₘ 𝟙 W)))
  refine h.trans ?_
  rfl

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The unit axiom of `a` at three identity 1-cells**: `a_{(U_X,U_Y,U_Z)}` is the nested unit constraint `unitRightNest` in front of
`a_{X,Y,Z}`, the unitors `l ; r⁻¹`, and the inverse nested constraint `unitLeftNest` behind it (the `a` twin of `assocInvNat_id_id_id_conj`). -/
theorem assocNat_id_id_id_conj (X Y Z : B) :
    assocNat (𝟙 X) (𝟙 Y) (𝟙 Z) =
      whiskerRightIso (unitRightNest X Y Z) (assoc X Y Z) ≪≫ (λ_ (assoc X Y Z) ≪≫ (ρ_ (assoc X Y Z)).symm) ≪≫
        whiskerLeftIso (assoc X Y Z) (unitLeftNest X Y Z).symm := by
  have h := (assocEquiv B).hom.naturality_id (X, Y, Z)
  simp only [Pseudofunctor.comp_mapId] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapId (X, Y, Z)) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← cancel_mono (assoc X Y Z ◁ (unitLeftNest X Y Z).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact h

/-! ### The 1st-slot brick -/

section Brick1

variable {X X' : B} (f : X ⟶ X') (Y Z W : B)

/-- The source cell of the slot-1 brick: `f ⊗ U_{(Y⊗Z)⊗W}` through `U ⊗ a_{Y,Z,W}` — the interchanger `Σ_{f, a}`. -/
def pentSrc₁ :
    (f ⊗ₘ 𝟙 ((Y ⊗ Z) ⊗ W)) ≫ (𝟙 X' ⊗ₘ assoc Y Z W) ⟶ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (f ⊗ₘ 𝟙 (Y ⊗ (Z ⊗ W))) :=
  (interchanger f (assoc Y Z W)).hom

/-- `pentSrc₁` is the interchanger. -/
theorem pentSrc₁_eq : pentSrc₁ f Y Z W = (interchanger f (assoc Y Z W)).hom := rfl

/-- `pentSrc₁` as the plain chain of its cells: the inverse compositor, `⊗` applied to `(r ; l⁻¹, l ; r⁻¹)`, the compositor. -/
theorem pentSrc₁_eq_chain :
    pentSrc₁ f Y Z W =
      ((tensorFun B).mapComp (f ×ₘ 𝟙 ((Y ⊗ Z) ⊗ W)) (𝟙 X' ×ₘ assoc Y Z W)).inv ≫
        (tensorFun B).map₂ (((ρ_ f).hom ≫ (λ_ f).inv) ×ₘ ((λ_ (assoc Y Z W)).hom ≫ (ρ_ (assoc Y Z W)).inv)) ≫
        ((tensorFun B).mapComp (𝟙 X ×ₘ assoc Y Z W) (f ×ₘ 𝟙 (Y ⊗ (Z ⊗ W)))).hom := by
  simp only [pentSrc₁, interchanger, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]

/-- The source square of the brick: `pentInvSrcNat` at `(f, U_Y, U_Z, U_W)` with the nested unit constraints `f ⊗ unitRightNest⁻¹` in
front and `f ⊗ unitLeftNest` behind is the interchanger `Σ_{f, a}`. -/
theorem pentSrc₁Iso_eq :
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitRightNest Y Z W).symm)) (𝟙 X' ⊗ₘ assoc Y Z W) ≪≫
        pentInvSrcNat f (𝟙 Y) (𝟙 Z) (𝟙 W)) ≪≫
      whiskerLeftIso (𝟙 X ⊗ₘ assoc Y Z W) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitLeftNest Y Z W))) =
    interchanger f (assoc Y Z W) := by
  dsimp only [pentInvSrcNat]
  rw [whiskerNatLeft_eq_postNat, postNat_whiskerRight, postNat_whiskerLeft, prodSq_whiskerRight_snd, prodSq_whiskerLeft_snd,
    assocNat_id_id_id_conj]
  ext
  simp only [postNat_hom, interchanger, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- The target square of the brick: the four letters of `pentagonInvPair`'s target carried past `f` — `a•_{−,Y⊗Z,W}` along `f`
(`k6Gen⁻¹`), `a•_{−,Y,Z} ⊗ U_W` along `f` (`k6GenRight`), `a_{−,Z,W}` along `f ⊗ U_Y` (`assocNatFirst`), `a_{−,Y,Z⊗W}` along `f`
(`assocNatFirst`); pasted by `compNat`. -/
def pentTgt₁Iso :
    (f ⊗ₘ 𝟙 ((Y ⊗ Z) ⊗ W)) ≫
        (assocInv X' (Y ⊗ Z) W ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W ≫ assoc X' Y (Z ⊗ W)) ≅
      (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫
        (f ⊗ₘ 𝟙 (Y ⊗ (Z ⊗ W))) :=
  compNat (k6Gen f (Y ⊗ Z) W).symm (compNat (k6GenRight f Y Z W)
    (compNat (assocNatFirst (f ⊗ₘ 𝟙 Y) Z W) (assocNatFirst f Y (Z ⊗ W))))

/-- The target cell of the slot-1 brick: `pentTgt₁Iso.hom`. -/
def pentTgt₁ :
    (f ⊗ₘ 𝟙 ((Y ⊗ Z) ⊗ W)) ≫
        (assocInv X' (Y ⊗ Z) W ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W ≫ assoc X' Y (Z ⊗ W)) ⟶
      (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫
        (f ⊗ₘ 𝟙 (Y ⊗ (Z ⊗ W))) :=
  (pentTgt₁Iso f Y Z W).hom

/-- `pentTgt₁` as the plain chain of its four letters, each whiskered in place (the associators of `B` between them). -/
theorem pentTgt₁_eq :
    pentTgt₁ f Y Z W =
      (α_ _ _ _).inv ≫ (k6Gen f (Y ⊗ Z) W).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        assocInv X (Y ⊗ Z) W ◁
          ((α_ _ _ _).inv ≫ (k6GenRight f Y Z W).hom ▷ _ ≫ (α_ _ _ _).hom ≫
            (assocInv X Y Z ⊗ₘ 𝟙 W) ◁
              ((α_ _ _ _).inv ≫ (assocNatFirst (f ⊗ₘ 𝟙 Y) Z W).hom ▷ _ ≫ (α_ _ _ _).hom ≫
                assoc (X ⊗ Y) Z W ◁ (assocNatFirst f Y (Z ⊗ W)).hom ≫ (α_ _ _ _).inv) ≫
            (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv := rfl

/-- The target square of the brick: `pentInvTgtNat` at `(f, U_Y, U_Z, U_W)` with the same nested unit constraints in front and behind
is `pentTgt₁Iso` — the four letters with the unit constraints of `⊗` absorbed. -/
theorem pentTgt₁Iso_eq :
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitRightNest Y Z W).symm))
          (assocInv X' (Y ⊗ Z) W ≫ (assocInv X' Y Z ⊗ₘ 𝟙 W) ≫ assoc (X' ⊗ Y) Z W ≫ assoc X' Y (Z ⊗ W)) ≪≫
        pentInvTgtNat f (𝟙 Y) (𝟙 Z) (𝟙 W)) ≪≫
      whiskerLeftIso (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W))
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitLeftNest Y Z W))) =
    pentTgt₁Iso f Y Z W := by
  dsimp only [pentInvTgtNat]
  rw [compNat_whiskerRight, compNat_whiskerLeft, compNat_whiskerLeft, compNat_whiskerLeft]
  rw [pentTgt₁Iso, k6Gen_symm_eq, assocInvNat_unitNest_mid, k6GenRight_eq_whiskerNatRight, k6Gen_symm_eq, assocNatFirst,
    assocNatFirst, assocNat_unitNest_last]
  rw [whiskerNatRight_eq_postNat ((tensorIdRight f Y Z).symm ▷ᵢ assocInv X' Y Z ≪≫ assocInvNat f (𝟙 Y) (𝟙 Z)) (𝟙 W),
    ← prodSq_whiskerRight_fst, ← postNat_whiskerRight, ← whiskerNatRight_eq_postNat, ← tensor_map₂Iso_prod_symm_refl]
  dsimp only
  simp only [← Iso.trans_assoc]
  rw [compNat_conj_middle, compNat_conj_middle]
  simp only [Iso.trans_assoc]
  rw [compNat_whiskerRight, whiskerRightIso_self_symm_trans, whiskerRightIso_self_symm_trans]
  have hpre : (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitRightNest Y Z W).symm) =
      (tensorIdRight f (Y ⊗ Z) W).symm ≪≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (tensorIdLeft Y Z (𝟙 W)))).symm := by
    ext
    simp only [unitRightNest, tensorIdRight, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) rfl
  have hpost : (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitLeftNest Y Z W)) =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (tensorIdRight (𝟙 Y) Z W)) ≪≫ tensorIdRight f Y (Z ⊗ W) := by
    ext
    simp only [unitLeftNest, tensorIdRight, PrelaxFunctor.map₂Iso_hom, Iso.trans_hom, Iso.prod_hom, Iso.refl_hom]
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) rfl
  rw [hpre, hpost]
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp]

/-- **The k15 transport in the 1st slot**: `pentagonInvPair − Y Z W` is natural along `f : X ⟶ X'` — the letter `f ⊗ U_{(Y⊗Z)⊗W}`
passes `pentagonInvPair X' Y Z W` by `pentSrc₁` (the interchanger with `U ⊗ a`) and `pentTgt₁` (through the four letters of the
target). The modification axiom `pentagonInvPair_isModif` at `(f, U_Y, U_Z, U_W)`, its two squares read with the nested unit
constraints of `⊗` (`pentSrc₁Iso_eq`, `pentTgt₁Iso_eq`). -/
theorem pentagonInvPair_natural₁ :
    (f ⊗ₘ 𝟙 ((Y ⊗ Z) ⊗ W)) ◁ (pentagonInvPair X' Y Z W).hom ≫ pentTgt₁ f Y Z W =
      pentSrc₁ f Y Z W ≫ (pentagonInvPair X Y Z W).hom ▷ (f ⊗ₘ 𝟙 (Y ⊗ (Z ⊗ W))) := by
  have H := ((pentagonInvPair_isModif f (𝟙 Y) (𝟙 Z) (𝟙 W)).preWhisker
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitRightNest Y Z W).symm))).postWhisker
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitLeftNest Y Z W)))
  rw [pentSrc₁Iso_eq, pentTgt₁Iso_eq] at H
  exact H

end Brick1

/-! ### The 3rd-slot brick -/

section Brick3

variable (X Y : B) {Z Z' : B} (h : Z ⟶ Z') (W : B)

/-- The source cell of the slot-3 brick: `U_X ⊗ ((U_Y ⊗ h) ⊗ U_W)` through `U_X ⊗ a_{Y,−,W}` — the tensorator, `U_X ⊗ (a's naturality
at (U_Y, h, U_W))`, the tensorator back. No unit constraint: the letters are in place. -/
def pentSrc₃ :
    (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ h) ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc Y Z' W) ⟶ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (h ⊗ₘ 𝟙 W))) :=
  (tensorLeftComp X ((𝟙 Y ⊗ₘ h) ⊗ₘ 𝟙 W) (assoc Y Z' W)).hom ≫
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (assocNat (𝟙 Y) h (𝟙 W)).hom) ≫
    (tensorLeftComp X (assoc Y Z W) (𝟙 Y ⊗ₘ (h ⊗ₘ 𝟙 W))).inv

/-- `pentSrc₃` as the plain chain of its three cells. -/
theorem pentSrc₃_eq :
    pentSrc₃ X Y h W =
      (tensorLeftComp X ((𝟙 Y ⊗ₘ h) ⊗ₘ 𝟙 W) (assoc Y Z' W)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (assocNat (𝟙 Y) h (𝟙 W)).hom) ≫
        (tensorLeftComp X (assoc Y Z W) (𝟙 Y ⊗ₘ (h ⊗ₘ 𝟙 W))).inv := rfl

/-- `pentSrc₃` is the naturality square `whiskerNatLeft (𝟙 X) (assocNat (𝟙 Y) h (𝟙 W))` (`= pentInvSrcNat (𝟙 X) (𝟙 Y) h (𝟙 W)`). -/
theorem pentSrc₃_eq_whiskerNatLeft : pentSrc₃ X Y h W = (whiskerNatLeft (𝟙 X) (assocNat (𝟙 Y) h (𝟙 W))).hom := by
  simp only [pentSrc₃, tensorLeftComp, whiskerNatLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)

/-- The target cell of the slot-3 brick: the four letters of `pentagonInvPair`'s target carried past `h`, `pentInvTgtNat` at
`(U_X, U_Y, h, U_W)` — no unit constraint is needed. -/
def pentTgt₃ :
    (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ h) ⊗ₘ 𝟙 W)) ≫
        (assocInv X (Y ⊗ Z') W ≫ (assocInv X Y Z' ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z' W ≫ assoc X Y (Z' ⊗ W)) ⟶
      (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫
        (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (h ⊗ₘ 𝟙 W))) :=
  (pentInvTgtNat (𝟙 X) (𝟙 Y) h (𝟙 W)).hom

/-- `pentTgt₃` as the plain chain of its four letters, each whiskered in place: `a•_{X,−,W}` along `U_Y ⊗ h`, `a•_{X,Y,−} ⊗ U_W` along `h`
(`whiskerNatRight`), `a_{X⊗Y,−,W}` along `h`, `a_{X,Y,−}` along `h ⊗ U_W`. -/
theorem pentTgt₃_eq :
    pentTgt₃ X Y h W =
      (α_ _ _ _).inv ≫ (assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ h) (𝟙 W)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        assocInv X (Y ⊗ Z) W ◁
          ((α_ _ _ _).inv ≫ (whiskerNatRight (assocInvNat (𝟙 X) (𝟙 Y) h) (𝟙 W)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
            (assocInv X Y Z ⊗ₘ 𝟙 W) ◁
              ((α_ _ _ _).inv ≫ (assocNat (𝟙 X ⊗ₘ 𝟙 Y) h (𝟙 W)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
                assoc (X ⊗ Y) Z W ◁ (assocNat (𝟙 X) (𝟙 Y) (h ⊗ₘ 𝟙 W)).hom ≫ (α_ _ _ _).inv) ≫
            (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv := rfl

/-- `pentTgt₃` with the first two letters as the generic cells `k8Gen⁻¹` and `assocInvNatRight` (the tensorator sandwich written out). -/
theorem pentTgt₃_eq' :
    pentTgt₃ X Y h W =
      (α_ _ _ _).inv ≫ (k8Gen X (𝟙 Y ⊗ₘ h) W).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        assocInv X (Y ⊗ Z) W ◁
          ((α_ _ _ _).inv ≫ (assocInvNatRight (𝟙 X) (𝟙 Y) h W).hom ▷ _ ≫ (α_ _ _ _).hom ≫
            (assocInv X Y Z ⊗ₘ 𝟙 W) ◁
              ((α_ _ _ _).inv ≫ (assocNat (𝟙 X ⊗ₘ 𝟙 Y) h (𝟙 W)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
                assoc (X ⊗ Y) Z W ◁ (assocNat (𝟙 X) (𝟙 Y) (h ⊗ₘ 𝟙 W)).hom ≫ (α_ _ _ _).inv) ≫
            (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv := by
  rw [pentTgt₃_eq, assocInvNatRight_eq_whiskerNatRight]
  rfl

/-- **The k15 transport in the 3rd slot**: `pentagonInvPair X Y − W` is natural along `h : Z ⟶ Z'` — the letter `U_X ⊗ ((U_Y ⊗ h) ⊗ U_W)`
passes `pentagonInvPair X Y Z' W` by `pentSrc₃` (through the source `U_X ⊗ a`) and `pentTgt₃` (through the four letters of the
target). The modification axiom `pentagonInvPair_isModif` at `(U_X, U_Y, h, U_W)`, as it stands. -/
theorem pentagonInvPair_natural₃ :
    (𝟙 X ⊗ₘ ((𝟙 Y ⊗ₘ h) ⊗ₘ 𝟙 W)) ◁ (pentagonInvPair X Y Z' W).hom ≫ pentTgt₃ X Y h W =
      pentSrc₃ X Y h W ≫ (pentagonInvPair X Y Z W).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (h ⊗ₘ 𝟙 W))) := by
  rw [pentSrc₃_eq_whiskerNatLeft]
  exact pentagonInvPair_isModif (𝟙 X) (𝟙 Y) h (𝟙 W)

end Brick3

end Weak

end Cattrace.MonoidalBicategory
