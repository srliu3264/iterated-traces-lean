import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.Gray
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideTailNat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells

/-!
# The pentagonator pair `pentagonInvPair` is natural: the k15 transports of the evaluation link

Toolkit module for `lem_three_block_openings_eval_link` (node `lem_three_block_s2_cells`; design CANONICAL_FORMS.md v3.4 §3 row 3;
rightB's EVAL_LINK_PLAN.md §5a, the lead's order of 2026-11-14): the pentagonator cell `pentagonInvPair X Y Z W : U_X ⊗ a_{Y,Z,W} ≅
a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` (`ShadowRearrangement`; k15 of `kappaLower`) is **natural in its four
strands**. The two routes of the link read k15 at different arguments — the top route `pentagonInvPair R' R P' P` after the closing word
`blockClose dS P : (P ⊗ S') ⊗ S ⟶ P` has acted, `topTailShift` at the compound `(P ⊗ S') ⊗ S` (4th slot); the bottom route
`pentagonInvPair R' R S' S` against `botTailShift`'s `pentagonInvPair R' ((R ⊗ P') ⊗ P) S' S` (2nd slot) — so the link needs the
naturality of the cell along a 1-cell in the 4th, resp. 2nd slot, with the unit constraints of `⊗` read in the forms of the chains.

* `pentagonInvPair_isModif f g h k`: the modification axiom of `pentagonInvPair` at any 1-cell `(f, g, h, k)`, from `pentInvSrcNat`
  (`whiskerNatLeft f (assocNat g h k)`) to `pentInvTgtNat` (the pasting of the four letters' squares) — letter by letter of the
  definition, with `assocCounit_isModif`, `IsModif.mapId/map₂/mapComp` and `pentagonator_isModif` (`ModificationAxioms`).
* **4th slot** (`f : W ⟶ W'`): `pentagonInvPair_natural₄`, `(U_X ⊗ (U_{Y⊗Z} ⊗ f)) ◁ pentagonInvPair X Y Z W' ≫ pentTgt₄ = pentSrc₄ ≫
  pentagonInvPair X Y Z W ▷ (U_X ⊗ (U_Y ⊗ (U_Z ⊗ f)))`, with `pentSrc₄` = `tensorLeftComp ≫ U_X ⊗ k16Gen⁻¹ ≫ tensorLeftComp⁻¹` and
  `pentTgt₄` = the letters `assocInvNatLast X (Y⊗Z) f` (`a•_{X,Y⊗Z,−}` along `f`, with `tensorIdLeft`), `(interchanger (assocInv X Y Z) f)⁻¹`
  (`U ⊗ f` past `a• ⊗ U`), `(k16Gen (X⊗Y) Z f)⁻¹`, `(k16Gen X Y (U_Z ⊗ f))⁻¹`, each whiskered in place (`pentTgt₄_eq`).
* **2nd slot** (`g : V ⟶ V'`): `pentagonInvPair_natural₂`, `(U_X ⊗ ((g ⊗ U_Z) ⊗ U_W)) ◁ pentagonInvPair X V' Z W ≫ pentTgt₂ = pentSrc₂ ≫
  pentagonInvPair X V Z W ▷ (U_X ⊗ (g ⊗ U_{Z⊗W}))`, with `pentSrc₂` = `tensorLeftComp ≫ U_X ⊗ assocNatFirst g Z W ≫ tensorLeftComp⁻¹` and
  `pentTgt₂` = the letters `(k8Gen X (g ⊗ U_Z) W)⁻¹`, `k8GenRight X g Z W` (`k8Gen X g Z` under `− ⊗ U_W`), `assocNatFirst (U_X ⊗ g) Z W`,
  `assocNat (𝟙 X) g (𝟙 (Z ⊗ W))` (`pentTgt₂_eq`).
* The unfolding lemmas `pentSrc₄_eq`, `pentTgt₄_eq`, `pentSrc₂_eq`, `pentTgt₂_eq` give the four cells as plain `≫`-chains of their
  component cells; `pentSrc₄_eq_whiskerNatLeft`, `pentSrc₂_eq_whiskerNatLeft`, `k8GenRight_eq_whiskerNatRight` identify them with the
  naturality squares. The codomain of `pentTgt₄`/`pentTgt₂` is `(a• ⊙ (a• ⊗ U) ⊙ a ⊙ a) ⊙ (U ⊗ …)`, the shape of a modification square.

Both bricks are the generic axiom at `(U_X, U_Y, U_Z, f)`, resp. `(U_X, g, U_Z, U_W)`, read through the unit constraints of `⊗`:
`assocInvNat_id_id_id_conj` (the unit axiom of `a•` at three identities, `SlotRemovalSteps.assocInvNat_id_id_id` in the weak class),
the naturality of `assocNat`/`assocInvNat` in the unit 2-cells `ι` (`StrongTrans.naturality_naturality_iso`), and the `IsModif`/`compNat`
calculus (`ComponentModification`, `SlotUnitForms`). Binder `MonoidalBicategoryWeak` (`pentagonInvPair`'s; the Struct-level cells under
`MonoidalBicategoryStruct`); no cast, no `sorry`. Namespace `Cattrace.MonoidalBicategory` (the toolkit's). G2 hand et, 2026-11-14.
-/

universe w v u u₂ w₂ v₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The naturality of `a•` at `(U_X, U_Y, E)` with the unit constraint `tensorIdLeft` behind it (the `a•` twin of `k16Gen`):
`(U_X ⊗ (U_Y ⊗ E)) ⊙ a•_{X,Y,V'} ≅ a•_{X,Y,V} ⊙ (U_{X⊗Y} ⊗ E)`. -/
def assocInvNatLast (X Y : B) {V V' : B} (E : V ⟶ V') :
    (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≫ assocInv X Y V' ≅ assocInv X Y V ≫ (𝟙 (X ⊗ Y) ⊗ₘ E) :=
  assocInvNat (𝟙 X) (𝟙 Y) E ≪≫ whiskerLeftIso (assocInv X Y V) (tensorIdLeft X Y E)

/-- The naturality of `a` at `(g, U_A, U_W)` with the unit constraint `tensorIdRight` behind it (the `a` twin of `k6Gen`):
`((g ⊗ U_A) ⊗ U_W) ⊙ a_{Y,A,W} ≅ a_{X,A,W} ⊙ (g ⊗ U_{A⊗W})`. -/
def assocNatFirst {X Y : B} (g : X ⟶ Y) (A W : B) :
    ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≫ assoc Y A W ≅ assoc X A W ≫ (g ⊗ₘ 𝟙 (A ⊗ W)) :=
  assocNat g (𝟙 A) (𝟙 W) ≪≫ whiskerLeftIso (assoc X A W) (tensorIdRight g A W)

/-- `⊗` applied to the pair `(e⁻¹, 𝟙 k)` is the inverse of `⊗` applied to `(e, 𝟙 k)`. -/
theorem tensor_map₂Iso_prod_symm_refl {X X' Y Y' : B} {a a' : X ⟶ X'} (e : a ≅ a') (k : Y ⟶ Y') :
    ((tensorFun B).map₂Iso (Iso.prod e (Iso.refl k) : (a ×ₘ k) ≅ (a' ×ₘ k))).symm =
      (tensorFun B).map₂Iso (Iso.prod e.symm (Iso.refl k) : (a' ×ₘ k) ≅ (a ×ₘ k)) :=
  Iso.ext rfl

/-- `k16Gen` read backwards: the unit constraint `tensorIdLeft` undone in front of `a_{X,Y,V'}`, then the naturality of `a`. -/
theorem k16Gen_symm_eq (X Y : B) {V V' : B} (E : V ⟶ V') :
    (k16Gen X Y E).symm = whiskerRightIso (tensorIdLeft X Y E).symm (assoc X Y V') ≪≫ assocNat (𝟙 X) (𝟙 Y) E := by
  ext
  simp [k16Gen]

/-- `k8Gen` read backwards is the naturality cell of `a•` at `(U_Z, f, U_W)` itself. -/
theorem k8Gen_symm (Z : B) {X Y : B} (f : X ⟶ Y) (W : B) : (k8Gen Z f W).symm = assocInvNat (𝟙 Z) f (𝟙 W) :=
  Iso.symm_symm_eq _

/-- `k8Gen X g Z` read backwards, under `− ⊗ U_W`: the tensorator `tensorRightComp`, `a•_{(U_X, g, U_Z)} ⊗ 𝟙`, the tensorator back —
`(U_X ⊗ (g ⊗ U_Z)) ⊗ U_W ⊙ (a•_{X,V',Z} ⊗ U_W) ≅ (a•_{X,V,Z} ⊗ U_W) ⊙ (((U_X ⊗ g) ⊗ U_Z) ⊗ U_W)`. -/
def k8GenRight (X : B) {V V' : B} (g : V ⟶ V') (Z W : B) :
    ((𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 Z)) ⊗ₘ 𝟙 W) ≫ (assocInv X V' Z ⊗ₘ 𝟙 W) ≅ (assocInv X V Z ⊗ₘ 𝟙 W) ≫ (((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) :=
  tensorRightComp (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 Z)) (assocInv X V' Z) W ≪≫
    (tensorFun B).map₂Iso (Iso.prod (k8Gen X g Z).symm (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (assocInv X V Z) ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 Z) W).symm

/-- `k8GenRight` is the naturality square `whiskerNatRight (assocInvNat (𝟙 X) g (𝟙 Z)) (𝟙 W)` (`λ_ (𝟙 W) = ρ_ (𝟙 W)`). -/
theorem k8GenRight_eq_whiskerNatRight (X : B) {V V' : B} (g : V ⟶ V') (Z W : B) :
    k8GenRight X g Z W = whiskerNatRight (assocInvNat (𝟙 X) g (𝟙 Z)) (𝟙 W) := by
  ext
  simp only [k8GenRight, k8Gen, tensorRightComp, whiskerNatRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, Iso.symm_symm_eq]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp [Bicategory.unitors_equal])

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The naturality square of the source `U_X ⊗ a_{Y,Z,W}` of `pentagonInvPair` at the 1-cell `(f, g, h, k)`: `U ⊗ a` is the
transformation `⊗ ∘ (1 × a)`, so the square is `whiskerNatLeft f (assocNat g h k)`. -/
abbrev pentInvSrcNat {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    (f ⊗ₘ ((g ⊗ₘ h) ⊗ₘ k)) ≫ (𝟙 X' ⊗ₘ assoc Y' Z' W') ≅ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (f ⊗ₘ (g ⊗ₘ (h ⊗ₘ k))) :=
  whiskerNatLeft f (assocNat g h k)

/-- The naturality square of the target `a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` of `pentagonInvPair` at
`(f, g, h, k)`: the pasting (`compNat`) of the four letters' squares. -/
abbrev pentInvTgtNat {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    (f ⊗ₘ ((g ⊗ₘ h) ⊗ₘ k)) ≫
        (assocInv X' (Y' ⊗ Z') W' ≫ (assocInv X' Y' Z' ⊗ₘ 𝟙 W') ≫ assoc (X' ⊗ Y') Z' W' ≫ assoc X' Y' (Z' ⊗ W')) ≅
      (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫
        (f ⊗ₘ (g ⊗ₘ (h ⊗ₘ k))) :=
  compNat (assocInvNat f (g ⊗ₘ h) k) (compNat (whiskerNatRight (assocInvNat f g h) k)
    (compNat (assocNat (f ⊗ₘ g) h k) (assocNat f g (h ⊗ₘ k))))

/-- **`pentagonInvPair` is an invertible modification**: its components satisfy the modification axiom at every 1-cell
`(f, g, h, k)`, from `pentInvSrcNat` to `pentInvTgtNat`. Letter by letter of its definition: the unitor, the counit `ε_a` at
`(X, Y⊗Z, W)` (`assocCounit_isModif`), the associator, and under `a•_{X,Y⊗Z,W}`: the unitor, the unit constraint `ι` of `⊗`
(`IsModif.mapId`), `⊗` applied to `(ε_a⁻¹ at (X,Y,Z), 𝟙)` (`IsModif.map₂` of the product squares), the tensorator
(`IsModif.map₂` of `(𝟙, λ⁻¹)` and `IsModif.mapComp`), the associator, and the pentagonator (`pentagonator_isModif`). -/
theorem pentagonInvPair_isModif {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (pentInvSrcNat f g h k) (pentInvTgtNat f g h k)
      (pentagonInvPair X' Y' Z' W').hom (pentagonInvPair X Y Z W).hom := by
  have qQ : IsModif (compNat (assocNat f (g ⊗ₘ h) k) (pentInvSrcNat f g h k))
      (compNat (whiskerNatRight (assocInvNat f g h) k) (pentTgtNat f g h k))
      ((λ_ _).symm ≪≫
        whiskerRightIso ((tensorFun B).mapId (X' ⊗ (Y' ⊗ Z'), W')).symm _ ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso
          (Iso.prod (Pseudofunctor.AdjEquiv.counitApp (assocEquiv B) (X', Y', Z')).symm (Iso.refl (𝟙 W')))) _ ≪≫
        whiskerRightIso (tensorRightComp (assocInv X' Y' Z') (assoc X' Y' Z') W').symm _ ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv X' Y' Z' ⊗ₘ 𝟙 W') (pentagonator X' Y' Z' W')).hom
      ((λ_ _).symm ≪≫
        whiskerRightIso ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).symm _ ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso
          (Iso.prod (Pseudofunctor.AdjEquiv.counitApp (assocEquiv B) (X, Y, Z)).symm (Iso.refl (𝟙 W)))) _ ≪≫
        whiskerRightIso (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).symm _ ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W) (pentagonator X Y Z W)).hom := by
    have hm : IsModif (postNat (tensorFun B)
          (Iso.prod (compNat (assocInvNat f g h) (assocNat f g h)) (compNat (idNat k) (idNat k)) :
            ((f ⊗ₘ (g ⊗ₘ h)) ×ₘ k) ≫ ((assocInv X' Y' Z' ≫ assoc X' Y' Z') ×ₘ (𝟙 W' ≫ 𝟙 W')) ≅
              ((assocInv X Y Z ≫ assoc X Y Z) ×ₘ (𝟙 W ≫ 𝟙 W)) ≫ ((f ⊗ₘ (g ⊗ₘ h)) ×ₘ k)))
        (compNat (postNat (tensorFun B)
            (Iso.prod (assocInvNat f g h) (idNat k) : ((f ⊗ₘ (g ⊗ₘ h)) ×ₘ k) ≫ (assocInv X' Y' Z' ×ₘ 𝟙 W') ≅
              (assocInv X Y Z ×ₘ 𝟙 W) ≫ (((f ⊗ₘ g) ⊗ₘ h) ×ₘ k)))
          (postNat (tensorFun B)
            (Iso.prod (assocNat f g h) (idNat k) : (((f ⊗ₘ g) ⊗ₘ h) ×ₘ k) ≫ (assoc X' Y' Z' ×ₘ 𝟙 W') ≅
              (assoc X Y Z ×ₘ 𝟙 W) ≫ ((f ⊗ₘ (g ⊗ₘ h)) ×ₘ k))))
        ((tensorFun B).mapComp (assocInv X' Y' Z' ×ₘ 𝟙 W') (assoc X' Y' Z' ×ₘ 𝟙 W')).hom
        ((tensorFun B).mapComp (assocInv X Y Z ×ₘ 𝟙 W) (assoc X Y Z ×ₘ 𝟙 W)).hom := by
      have := IsModif.mapComp (tensorFun B)
        (Iso.prod (assocInvNat f g h) (idNat k) : ((f ⊗ₘ (g ⊗ₘ h)) ×ₘ k) ≫ (assocInv X' Y' Z' ×ₘ 𝟙 W') ≅
          (assocInv X Y Z ×ₘ 𝟙 W) ≫ (((f ⊗ₘ g) ⊗ₘ h) ×ₘ k))
        (Iso.prod (assocNat f g h) (idNat k) : (((f ⊗ₘ g) ⊗ₘ h) ×ₘ k) ≫ (assoc X' Y' Z' ×ₘ 𝟙 W') ≅
          (assoc X Y Z ×ₘ 𝟙 W) ≫ ((f ⊗ₘ (g ⊗ₘ h)) ×ₘ k))
      rwa [compNat_prod] at this
    refine IsModif.trans (IsModif.leftUnitor_inv _) (IsModif.trans
      ((IsModif.mapId (tensorFun B) ((f ⊗ₘ (g ⊗ₘ h)) ×ₘ k)).symm.whiskerRight _) (IsModif.trans
      ((IsModif.map₂ (tensorFun B) (IsModif.prod (assocCounit_isModif f g h).symm (IsModif.id (idNat k)))).whiskerRight _)
      (IsModif.trans
      (((IsModif.map₂ (tensorFun B) (IsModif.prod (IsModif.id (compNat (assocInvNat f g h) (assocNat f g h)))
          (IsModif.leftUnitor_inv (idNat k)))).comp hm).whiskerRight _)
      (IsModif.trans (IsModif.associator _ _ _) ((pentagonator_isModif f g h k).whiskerLeft _)))))
  unfold pentagonInvPair
  exact IsModif.trans (IsModif.leftUnitor_inv _) (IsModif.trans
    ((assocCounit_isModif f (g ⊗ₘ h) k).symm.whiskerRight _) (IsModif.trans
    (IsModif.associator _ _ _) (qQ.whiskerLeft _)))

/-! ### Unit bookkeeping for the two bricks -/

/-- The nested unit constraint of `⊗` at `(X, Y ⊗ Z)`: `U_X ⊗ (U_Y ⊗ U_Z) ≅ U_{X⊗(Y⊗Z)}` (`assocTarget`'s unit constraint). -/
def unitLeftNest (X Y Z : B) : 𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z) ≅ 𝟙 (X ⊗ (Y ⊗ Z)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) ((tensorFun B).mapId (Y, Z))) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z)

/-- The nested unit constraint of `⊗` at `(X ⊗ Y, Z)`: `(U_X ⊗ U_Y) ⊗ U_Z ≅ U_{(X⊗Y)⊗Z}` (`assocSource`'s unit constraint). -/
def unitRightNest (X Y Z : B) : (𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z ≅ 𝟙 ((X ⊗ Y) ⊗ Z) :=
  tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)

/-- **The unit axiom of `a•` at three identity 1-cells**, the unit swap unfolded: `a•_{(U_X,U_Y,U_Z)}` is the nested unit constraint
`unitLeftNest` in front of `a•_{X,Y,Z}`, the unitors `l ; r⁻¹`, and the inverse nested constraint `unitRightNest` behind it
(Mathlib's `StrongTrans.naturality_id` of `(assocEquiv B).inv`; `SlotRemovalSteps.assocInvNat_id_id_id` in the weak class, with
`unitSwapIso` unfolded — to be merged with it when its section is re-bound). -/
theorem assocInvNat_id_id_id_conj (X Y Z : B) :
    assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z) =
      whiskerRightIso (unitLeftNest X Y Z) (assocInv X Y Z) ≪≫ (λ_ (assocInv X Y Z) ≪≫ (ρ_ (assocInv X Y Z)).symm) ≪≫
        whiskerLeftIso (assocInv X Y Z) (unitRightNest X Y Z).symm := by
  have h := (assocEquiv B).inv.naturality_id (X, Y, Z)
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
  rw [← cancel_mono (assocInv X Y Z ◁ (unitRightNest X Y Z).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact h

/-- The interchanger `Σ_{g,k}` read backwards is `⊗` applied to the product square `(l_g ; r_g⁻¹, r_k ; l_k⁻¹)`
(`interchanger` is `χ⁻¹ ; ⊗(r ; l⁻¹, l ; r⁻¹) ; χ`). -/
theorem interchanger_symm_eq_postNat {X X' Y Y' : B} (g : X ⟶ X') (k : Y ⟶ Y') :
    (interchanger g k).symm =
      postNat (tensorFun B) (Iso.prod (λ_ g ≪≫ (ρ_ g).symm) (ρ_ k ≪≫ (λ_ k).symm) :
        (𝟙 X ×ₘ k) ≫ (g ×ₘ 𝟙 Y') ≅ (g ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ k)) := by
  ext
  simp only [interchanger, postNat_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.trans_hom, Iso.prod_hom, Category.assoc]

end Weak

section ProdConj

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A product square whose first component is a square conjugated by two isomorphisms `φ`, `φ'` of its upper-left and
lower-right sides is the plain product square conjugated by the pairs `(φ, 𝟙)`, `(φ', 𝟙)`. -/
theorem prod_conj_fst {P Q R S : C} {x₀ x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y₀ y : S ⟶ R} (φ : x₀ ≅ x) (n : x ≫ s ≅ t ≫ y)
    (φ' : y₀ ≅ y) {P₂ Q₂ R₂ S₂ : D} {x₂ : P₂ ⟶ Q₂} {s₂ : Q₂ ⟶ R₂} {t₂ : P₂ ⟶ S₂} {y₂ : S₂ ⟶ R₂} (m : x₂ ≫ s₂ ≅ t₂ ≫ y₂) :
    (Iso.prod (whiskerRightIso φ s ≪≫ n ≪≫ whiskerLeftIso t φ'.symm) m :
        (x₀ ×ₘ x₂) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂) ≫ (y₀ ×ₘ y₂)) =
      whiskerRightIso (Iso.prod φ (Iso.refl x₂)) (s ×ₘ s₂) ≪≫
        (Iso.prod n m : (x ×ₘ x₂) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂) ≫ (y ×ₘ y₂)) ≪≫
        whiskerLeftIso (t ×ₘ t₂) (Iso.prod φ'.symm (Iso.refl y₂)) := by
  ext <;> simp

/-- A whiskering of a product square by a pair `(𝟙, ψ)` on its upper-left side is the whiskering of its second component. -/
theorem prodSq_whiskerRight_snd {P Q R S : C} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y)
    {P₂ Q₂ R₂ S₂ : D} {x₀ x₂ : P₂ ⟶ Q₂} {s₂ : Q₂ ⟶ R₂} {t₂ : P₂ ⟶ S₂} {y₂ : S₂ ⟶ R₂} (ψ : x₀ ≅ x₂) (m : x₂ ≫ s₂ ≅ t₂ ≫ y₂) :
    whiskerRightIso (Iso.prod (Iso.refl x) ψ) (s ×ₘ s₂) ≪≫
        (Iso.prod n m : (x ×ₘ x₂) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂) ≫ (y ×ₘ y₂)) =
      (Iso.prod n (whiskerRightIso ψ s₂ ≪≫ m) : (x ×ₘ x₀) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂) ≫ (y ×ₘ y₂)) := by
  ext; simp

/-- A whiskering of a product square by a pair `(𝟙, φ)` on its lower-right side is the whiskering of its second component. -/
theorem prodSq_whiskerLeft_snd {P Q R S : C} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y)
    {P₂ Q₂ R₂ S₂ : D} {x₂ : P₂ ⟶ Q₂} {s₂ : Q₂ ⟶ R₂} {t₂ : P₂ ⟶ S₂} {y₂ y₂' : S₂ ⟶ R₂} (m : x₂ ≫ s₂ ≅ t₂ ≫ y₂)
    (φ : y₂ ≅ y₂') :
    (Iso.prod n m : (x ×ₘ x₂) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂) ≫ (y ×ₘ y₂)) ≪≫
        whiskerLeftIso (t ×ₘ t₂) (Iso.prod (Iso.refl y) φ) =
      (Iso.prod n (m ≪≫ whiskerLeftIso t₂ φ) : (x ×ₘ x₂) ≫ (s ×ₘ s₂) ≅ (t ×ₘ t₂) ≫ (y ×ₘ y₂')) := by
  ext <;> simp

end ProdConj

section WhiskerCancel

variable {C : Type u} [Bicategory.{w, v} C]

/-- A whiskered isomorphism followed by its inverse, in front of a square, cancels. -/
theorem whiskerRightIso_self_symm_trans {a b c : C} {g h : a ⟶ b} (e : g ≅ h) (k : b ⟶ c) {l : a ⟶ c}
    (m : g ≫ k ≅ l) : whiskerRightIso e k ≪≫ whiskerRightIso e.symm k ≪≫ m = m := by
  ext; simp

end WhiskerCancel

section Weak2

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `a•_{(U_X,U_Y,U_Z)} ⊗ U` whiskered by `f` (the second letter of `pentInvTgtNat` at `(U_X, U_Y, U_Z, f)`) is the interchanger
`Σ_{a•,f}⁻¹` conjugated by the nested unit constraints tensored with `f`. -/
theorem whiskerNatRight_assocInvNat_id_eq (X Y Z : B) {W W' : B} (f : W ⟶ W') :
    whiskerNatRight (assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z)) f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest X Y Z) (Iso.refl f))) (assocInv X Y Z ⊗ₘ 𝟙 W') ≪≫
        (interchanger (assocInv X Y Z) f).symm ≪≫
        whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W) ((tensorFun B).map₂Iso (Iso.prod (unitRightNest X Y Z).symm (Iso.refl f))) := by
  rw [whiskerNatRight_eq_postNat, assocInvNat_id_id_id_conj, interchanger_symm_eq_postNat, prod_conj_fst,
    ← postNat_whiskerRight, ← postNat_whiskerLeft]

/-! ### The 4th-slot brick -/

section Brick4

variable (X Y Z : B) {W W' : B} (f : W ⟶ W')

/-- `a•_{(U_X, U_{Y⊗Z}, f)}` through `a•_{(U_X, U_Y ⊗ U_Z, f)}`: the naturality of the naturality cell of `a•` in the 2-cell
`ι_{Y,Z} : U_Y ⊗ U_Z ≅ U_{Y⊗Z}` of its middle strand (`StrongTrans.naturality_naturality_iso`). -/
theorem assocInvNat_id_unitNest_eq :
    assocInvNat (𝟙 X) (𝟙 (Y ⊗ Z)) f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorIdLeft Y Z f).symm)) (assocInv X (Y ⊗ Z) W') ≪≫
        assocInvNat (𝟙 X) (𝟙 Y ⊗ₘ 𝟙 Z) f ≪≫
        whiskerLeftIso (assocInv X (Y ⊗ Z) W)
          ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) ((tensorFun B).mapId (Y, Z))))
            (Iso.refl f))) :=
  (assocEquiv B).inv.naturality_naturality_iso
    (Iso.prod (Iso.refl (𝟙 X)) (Iso.prod ((tensorFun B).mapId (Y, Z)) (Iso.refl f)) :
      (𝟙 X ×ₘ ((𝟙 Y ⊗ₘ 𝟙 Z) ×ₘ f)) ≅ (𝟙 X ×ₘ (𝟙 (Y ⊗ Z) ×ₘ f)))

/-- The unit constraint `ι_{X,Y}` paired with identities, carried through `assocTarget = ⊗ ∘ (1 × ⊗)`, is `tensorIdLeft X Y (𝟙 Z ⊗ₘ f)`
(`⊗` applied to `(𝟙, 𝟙)` is the identity: `map₂_id`). -/
theorem assocTarget_map₂Iso_mapId_refl_refl :
    (assocTarget B (tensorFun B)).map₂Iso
        (Iso.prod ((tensorFun B).mapId (X, Y)) (Iso.prod (Iso.refl (𝟙 Z)) (Iso.refl f)) :
          ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ (𝟙 Z ×ₘ f)) ≅ (𝟙 (X ⊗ Y) ×ₘ (𝟙 Z ×ₘ f))) =
      tensorIdLeft X Y (𝟙 Z ⊗ₘ f) := by
  ext
  show (tensorFun B).map₂ ((((tensorFun B).mapId (X, Y)).hom ×ₘ
      (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ 𝟙 f : (𝟙 Z ×ₘ f) ⟶ (𝟙 Z ×ₘ f))) :
        ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ (𝟙 Z ⊗ₘ f)) ⟶ (𝟙 (X ⊗ Y) ×ₘ (𝟙 Z ⊗ₘ f))) = _
  rw [← prod_id, PrelaxFunctor.map₂_id]
  rfl

/-- `a_{(U_{X⊗Y}, U_Z, f)}` through `a_{(U_X ⊗ U_Y, U_Z, f)}`: the naturality of the naturality cell of `a` in the 2-cell
`ι_{X,Y}` of its first strand. -/
theorem assocNat_unitNest_id_eq :
    assocNat (𝟙 (X ⊗ Y)) (𝟙 Z) f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y (𝟙 Z)) (Iso.refl f))).symm (assoc (X ⊗ Y) Z W') ≪≫
        assocNat (𝟙 X ⊗ₘ 𝟙 Y) (𝟙 Z) f ≪≫
        whiskerLeftIso (assoc (X ⊗ Y) Z W) (tensorIdLeft X Y (𝟙 Z ⊗ₘ f)) := by
  have h := (assocEquiv B).hom.naturality_naturality_iso
    (Iso.prod ((tensorFun B).mapId (X, Y)) (Iso.prod (Iso.refl (𝟙 Z)) (Iso.refl f)) :
      ((𝟙 X ⊗ₘ 𝟙 Y) ×ₘ (𝟙 Z ×ₘ f)) ≅ (𝟙 (X ⊗ Y) ×ₘ (𝟙 Z ×ₘ f)))
  refine h.trans ?_
  rw [assocTarget_map₂Iso_mapId_refl_refl]
  rfl

/-- The source cell of the brick (EVAL_LINK_PLAN.md §5a): `U_X ⊗ (U_{Y⊗Z} ⊗ f)` through `U_X ⊗ a_{Y,Z,−}` — the tensorator
`tensorLeftComp`, `U_X ⊗ k16Gen⁻¹` (the naturality of `a` at `(U_Y, U_Z, f)` with its unit constraint), the tensorator back. -/
def pentSrc₄ :
    (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ assoc Y Z W') ⟶ (𝟙 X ⊗ₘ assoc Y Z W) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) :=
  (tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ f) (assoc Y Z W')).hom ≫
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (k16Gen Y Z f).inv) ≫
    (tensorLeftComp X (assoc Y Z W) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))).inv

/-- `pentSrc₄` as the plain chain of its three cells. -/
theorem pentSrc₄_eq :
    pentSrc₄ X Y Z f =
      (tensorLeftComp X (𝟙 (Y ⊗ Z) ⊗ₘ f) (assoc Y Z W')).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (k16Gen Y Z f).inv) ≫
        (tensorLeftComp X (assoc Y Z W) (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))).inv := rfl

/-- `pentSrc₄` is the naturality square `whiskerNatLeft (𝟙 X) (k16Gen Y Z f).symm` (`λ_ (𝟙 X) = ρ_ (𝟙 X)`). -/
theorem pentSrc₄_eq_whiskerNatLeft : pentSrc₄ X Y Z f = (whiskerNatLeft (𝟙 X) (k16Gen Y Z f).symm).hom := by
  simp only [pentSrc₄, tensorLeftComp, whiskerNatLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)

/-- The target square of the brick: the four letters of `pentagonInvPair`'s target carried past `f` — `a•_{X,Y⊗Z,−}` along `f`
in its last slot (`assocInvNatLast`), the interchange of `U ⊗ f` with `a•_{X,Y,Z} ⊗ U` (`interchanger`), `a_{X⊗Y,Z,−}` and
`a_{X,Y,Z⊗−}` along `f` (`k16Gen`); pasted by `compNat`. -/
def pentTgt₄Iso :
    (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫
        (assocInv X (Y ⊗ Z) W' ≫ (assocInv X Y Z ⊗ₘ 𝟙 W') ≫ assoc (X ⊗ Y) Z W' ≫ assoc X Y (Z ⊗ W')) ≅
      (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫
        (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) :=
  compNat (assocInvNatLast X (Y ⊗ Z) f) (compNat (interchanger (assocInv X Y Z) f).symm
    (compNat (k16Gen (X ⊗ Y) Z f).symm (k16Gen X Y (𝟙 Z ⊗ₘ f)).symm))

/-- The target cell of the brick (EVAL_LINK_PLAN.md §5a): `pentTgt₄Iso.hom`. -/
def pentTgt₄ :
    (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ≫
        (assocInv X (Y ⊗ Z) W' ≫ (assocInv X Y Z ⊗ₘ 𝟙 W') ≫ assoc (X ⊗ Y) Z W' ≫ assoc X Y (Z ⊗ W')) ⟶
      (assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)) ≫
        (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) :=
  (pentTgt₄Iso X Y Z f).hom

/-- `pentTgt₄` as the plain chain of its four letters, each whiskered in place (the associators of `B` between them). -/
theorem pentTgt₄_eq :
    pentTgt₄ X Y Z f =
      (α_ _ _ _).inv ≫ (assocInvNatLast X (Y ⊗ Z) f).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        assocInv X (Y ⊗ Z) W ◁
          ((α_ _ _ _).inv ≫ (interchanger (assocInv X Y Z) f).inv ▷ _ ≫ (α_ _ _ _).hom ≫
            (assocInv X Y Z ⊗ₘ 𝟙 W) ◁
              ((α_ _ _ _).inv ≫ (k16Gen (X ⊗ Y) Z f).inv ▷ _ ≫ (α_ _ _ _).hom ≫
                assoc (X ⊗ Y) Z W ◁ (k16Gen X Y (𝟙 Z ⊗ₘ f)).inv ≫ (α_ _ _ _).inv) ≫
            (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv := rfl

/-- The source square of the brick: `pentInvSrcNat` at `(U_X, U_Y, U_Z, f)`, with the unit constraint `U_X ⊗ (U_{Y⊗Z} ⊗ f) ≅
U_X ⊗ ((U_Y ⊗ U_Z) ⊗ f)` in front, is `whiskerNatLeft (𝟙 X) (k16Gen Y Z f).symm` (whose `hom` is `pentSrc₄`). -/
theorem pentSrc₄Iso_eq :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorIdLeft Y Z f).symm)) (𝟙 X ⊗ₘ assoc Y Z W') ≪≫
        pentInvSrcNat (𝟙 X) (𝟙 Y) (𝟙 Z) f =
      whiskerNatLeft (𝟙 X) (k16Gen Y Z f).symm := by
  dsimp only [pentInvSrcNat]
  rw [k16Gen_symm_eq, whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat, ← prodSq_whiskerRight_snd, ← postNat_whiskerRight]

/-- The nested unit constraint `unitLeftNest X Y Z` tensored with `f` splits into its two layers. -/
theorem map₂Iso_unitLeftNest_refl :
    (tensorFun B).map₂Iso (Iso.prod (unitLeftNest X Y Z) (Iso.refl f)) =
      (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) ((tensorFun B).mapId (Y, Z))))
          (Iso.refl f)) ≪≫ tensorIdLeft X (Y ⊗ Z) f := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, unitLeftNest, tensorIdLeft,
    ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- The nested unit constraint `unitRightNest X Y Z` tensored with `f` splits into its two layers. -/
theorem map₂Iso_unitRightNest_refl :
    (tensorFun B).map₂Iso (Iso.prod (unitRightNest X Y Z) (Iso.refl f)) =
      (tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y (𝟙 Z)) (Iso.refl f)) ≪≫ tensorIdLeft (X ⊗ Y) Z f := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, unitRightNest, tensorIdLeft,
    ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- The inverse nested unit constraint `unitRightNest X Y Z` tensored with `f`, split into its two layers. -/
theorem map₂Iso_unitRightNest_symm_refl :
    (tensorFun B).map₂Iso (Iso.prod (unitRightNest X Y Z).symm (Iso.refl f)) =
      (tensorIdLeft (X ⊗ Y) Z f).symm ≪≫ ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft X Y (𝟙 Z)) (Iso.refl f))).symm := by
  rw [← tensor_map₂Iso_prod_symm_refl, map₂Iso_unitRightNest_refl, Iso.trans_symm]

/-- The target square of the brick: `pentInvTgtNat` at `(U_X, U_Y, U_Z, f)`, with the same unit constraint in front, is
`pentTgt₄Iso` — the four letters with the unit constraints of `⊗` absorbed (`assocInvNatLast`, `interchanger`, `k16Gen`). -/
theorem pentTgt₄Iso_eq :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorIdLeft Y Z f).symm))
        (assocInv X (Y ⊗ Z) W' ≫ (assocInv X Y Z ⊗ₘ 𝟙 W') ≫ assoc (X ⊗ Y) Z W' ≫ assoc X Y (Z ⊗ W')) ≪≫
        pentInvTgtNat (𝟙 X) (𝟙 Y) (𝟙 Z) f =
      pentTgt₄Iso X Y Z f := by
  dsimp only [pentInvTgtNat]
  rw [pentTgt₄Iso, assocInvNatLast, assocInvNat_id_unitNest_eq, k16Gen_symm_eq, k16Gen_symm_eq, assocNat_unitNest_id_eq,
    whiskerNatRight_assocInvNat_id_eq, map₂Iso_unitLeftNest_refl, map₂Iso_unitRightNest_symm_refl]
  conv_rhs => enter [2, 2, 1]; rw [← Iso.trans_assoc, ← Iso.trans_assoc]
  conv_rhs => enter [2, 2]; rw [compNat_conj_middle, whiskerRightIso_self_symm_trans, Iso.trans_assoc,
    ← compNat_whiskerRight, ← compNat_whiskerRight]
  conv_rhs => enter [2]; rw [← compNat_conj_middle, ← compNat_conj_middle, Iso.trans_assoc, ← whiskerLeftIso_trans']
  conv_rhs => enter [1]; rw [Iso.trans_assoc, Iso.trans_assoc, ← whiskerLeftIso_trans', ← Iso.trans_assoc]
  conv_rhs => rw [compNat_conj_middle]
  conv_rhs => enter [2]; rw [compNat_whiskerRight]
  conv_rhs => rw [← compNat_whiskerRight]

/-- **The k15 transport in the 4th slot** (EVAL_LINK_PLAN.md §5a): `pentagonInvPair X Y Z −` is natural along `f : W ⟶ W'` — the
letter `U_X ⊗ (U_{Y⊗Z} ⊗ f)` passes `pentagonInvPair X Y Z W'` by `pentSrc₄` (through the source `U_X ⊗ a`) and `pentTgt₄`
(through the four letters of the target). The modification axiom `pentagonInvPair_isModif` at `(U_X, U_Y, U_Z, f)`, its two
squares read with the unit constraints of `⊗` (`pentSrc₄Iso_eq`, `pentTgt₄Iso_eq`). -/
theorem pentagonInvPair_natural₄ :
    (𝟙 X ⊗ₘ (𝟙 (Y ⊗ Z) ⊗ₘ f)) ◁ (pentagonInvPair X Y Z W').hom ≫ pentTgt₄ X Y Z f =
      pentSrc₄ X Y Z f ≫ (pentagonInvPair X Y Z W).hom ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ f))) := by
  have H := (pentagonInvPair_isModif (𝟙 X) (𝟙 Y) (𝟙 Z) f).preWhisker
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorIdLeft Y Z f).symm))
  rw [pentSrc₄Iso_eq, pentTgt₄Iso_eq] at H
  rw [pentSrc₄_eq_whiskerNatLeft]
  exact H

end Brick4

/-! ### The 2nd-slot brick -/

section Brick2

variable (X : B) {V V' : B} (g : V ⟶ V') (Z W : B)

/-- The pair of identities on `(U_X, g)` with the unit constraint `ι_{Z,W}`, carried through `assocSource = ⊗ ∘ (⊗ × 1)`, is
`tensorIdRight (𝟙 X ⊗ₘ g) Z W` (`⊗` applied to `(𝟙, 𝟙)` is the identity: `map₂_id`). -/
theorem assocSource_map₂Iso_refl_refl_mapId :
    (assocSource B (tensorFun B)).map₂Iso
        (Iso.prod (Iso.refl (𝟙 X)) (Iso.prod (Iso.refl g) ((tensorFun B).mapId (Z, W))) :
          (𝟙 X ×ₘ (g ×ₘ (𝟙 Z ⊗ₘ 𝟙 W))) ≅ (𝟙 X ×ₘ (g ×ₘ 𝟙 (Z ⊗ W)))) =
      tensorIdRight (𝟙 X ⊗ₘ g) Z W := by
  ext
  show (tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ 𝟙 g : (𝟙 X ×ₘ g) ⟶ (𝟙 X ×ₘ g)) ×ₘ
      ((tensorFun B).mapId (Z, W)).hom) :
        ((𝟙 X ⊗ₘ g) ×ₘ (𝟙 Z ⊗ₘ 𝟙 W)) ⟶ ((𝟙 X ⊗ₘ g) ×ₘ 𝟙 (Z ⊗ W))) = _
  rw [← prod_id, PrelaxFunctor.map₂_id]
  rfl

/-- `a_{(U_X, g, U_{Z⊗W})}` through `a_{(U_X, g, U_Z ⊗ U_W)}`: the naturality of the naturality cell of `a` in the 2-cell `ι_{Z,W}`
of its last strand. -/
theorem assocNat_id_id_unitNest_eq :
    assocNat (𝟙 X) g (𝟙 (Z ⊗ W)) =
      whiskerRightIso (tensorIdRight (𝟙 X ⊗ₘ g) Z W).symm (assoc X V' (Z ⊗ W)) ≪≫
        assocNat (𝟙 X) g (𝟙 Z ⊗ₘ 𝟙 W) ≪≫
        whiskerLeftIso (assoc X V (Z ⊗ W)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorIdRight g Z W))) := by
  have h := (assocEquiv B).hom.naturality_naturality_iso
    (Iso.prod (Iso.refl (𝟙 X)) (Iso.prod (Iso.refl g) ((tensorFun B).mapId (Z, W))) :
      (𝟙 X ×ₘ (g ×ₘ (𝟙 Z ⊗ₘ 𝟙 W))) ≅ (𝟙 X ×ₘ (g ×ₘ 𝟙 (Z ⊗ W))))
  refine h.trans ?_
  rw [← assocSource_map₂Iso_refl_refl_mapId]
  rfl

/-- The source cell of the brick (EVAL_LINK_PLAN.md §5a): `U_X ⊗ ((g ⊗ U_Z) ⊗ U_W)` through `U_X ⊗ a_{−,Z,W}` — the tensorator
`tensorLeftComp`, `U_X ⊗ assocNatFirst` (the naturality of `a` at `(g, U_Z, U_W)` with its unit constraint), the tensorator back. -/
def pentSrc₂ :
    (𝟙 X ⊗ₘ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫ (𝟙 X ⊗ₘ assoc V' Z W) ⟶ (𝟙 X ⊗ₘ assoc V Z W) ≫ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 (Z ⊗ W))) :=
  (tensorLeftComp X ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) (assoc V' Z W)).hom ≫
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (assocNatFirst g Z W).hom) ≫
    (tensorLeftComp X (assoc V Z W) (g ⊗ₘ 𝟙 (Z ⊗ W))).inv

/-- `pentSrc₂` as the plain chain of its three cells. -/
theorem pentSrc₂_eq :
    pentSrc₂ X g Z W =
      (tensorLeftComp X ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) (assoc V' Z W)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (assocNatFirst g Z W).hom) ≫
        (tensorLeftComp X (assoc V Z W) (g ⊗ₘ 𝟙 (Z ⊗ W))).inv := rfl

/-- `pentSrc₂` is the naturality square `whiskerNatLeft (𝟙 X) (assocNatFirst g Z W)`. -/
theorem pentSrc₂_eq_whiskerNatLeft : pentSrc₂ X g Z W = (whiskerNatLeft (𝟙 X) (assocNatFirst g Z W)).hom := by
  simp only [pentSrc₂, tensorLeftComp, whiskerNatLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)

/-- The source square of the brick: `pentInvSrcNat` at `(U_X, g, U_Z, U_W)` followed by the unit constraint
`U_X ⊗ (g ⊗ (U_Z ⊗ U_W)) ≅ U_X ⊗ (g ⊗ U_{Z⊗W})` is `whiskerNatLeft (𝟙 X) (assocNatFirst g Z W)` (whose `hom` is `pentSrc₂`). -/
theorem pentSrc₂Iso_eq :
    pentInvSrcNat (𝟙 X) g (𝟙 Z) (𝟙 W) ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ assoc V Z W) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorIdRight g Z W))) =
      whiskerNatLeft (𝟙 X) (assocNatFirst g Z W) := by
  dsimp only [pentInvSrcNat]
  rw [assocNatFirst, whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat, ← prodSq_whiskerLeft_snd, ← postNat_whiskerLeft]

/-- The target square of the brick: the four letters of `pentagonInvPair`'s target carried past `g` — `a•_{X,−,W}` along `g ⊗ U_Z`
(`k8Gen`), `a•_{X,−,Z} ⊗ U_W` along `g` (`k8GenRight`), `a_{−,Z,W}` along `U_X ⊗ g` (`assocNatFirst`), `a_{X,−,Z⊗W}` along `g`
(`assocNat`); pasted by `compNat`. -/
def pentTgt₂Iso :
    (𝟙 X ⊗ₘ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫
        (assocInv X (V' ⊗ Z) W ≫ (assocInv X V' Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ V') Z W ≫ assoc X V' (Z ⊗ W)) ≅
      (assocInv X (V ⊗ Z) W ≫ (assocInv X V Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ V) Z W ≫ assoc X V (Z ⊗ W)) ≫
        (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 (Z ⊗ W))) :=
  compNat (k8Gen X (g ⊗ₘ 𝟙 Z) W).symm (compNat (k8GenRight X g Z W)
    (compNat (assocNatFirst (𝟙 X ⊗ₘ g) Z W) (assocNat (𝟙 X) g (𝟙 (Z ⊗ W)))))

/-- The target cell of the brick (EVAL_LINK_PLAN.md §5a): `pentTgt₂Iso.hom`. -/
def pentTgt₂ :
    (𝟙 X ⊗ₘ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ≫
        (assocInv X (V' ⊗ Z) W ≫ (assocInv X V' Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ V') Z W ≫ assoc X V' (Z ⊗ W)) ⟶
      (assocInv X (V ⊗ Z) W ≫ (assocInv X V Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ V) Z W ≫ assoc X V (Z ⊗ W)) ≫
        (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 (Z ⊗ W))) :=
  (pentTgt₂Iso X g Z W).hom

/-- `pentTgt₂` as the plain chain of its four letters, each whiskered in place (the associators of `B` between them). -/
theorem pentTgt₂_eq :
    pentTgt₂ X g Z W =
      (α_ _ _ _).inv ≫ (k8Gen X (g ⊗ₘ 𝟙 Z) W).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        assocInv X (V ⊗ Z) W ◁
          ((α_ _ _ _).inv ≫ (k8GenRight X g Z W).hom ▷ _ ≫ (α_ _ _ _).hom ≫
            (assocInv X V Z ⊗ₘ 𝟙 W) ◁
              ((α_ _ _ _).inv ≫ (assocNatFirst (𝟙 X ⊗ₘ g) Z W).hom ▷ _ ≫ (α_ _ _ _).hom ≫
                assoc (X ⊗ V) Z W ◁ (assocNat (𝟙 X) g (𝟙 (Z ⊗ W))).hom ≫ (α_ _ _ _).inv) ≫
            (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv := rfl

/-- The target square of the brick: `pentInvTgtNat` at `(U_X, g, U_Z, U_W)` followed by the same unit constraint is `pentTgt₂Iso`
— the four letters with the unit constraints of `⊗` absorbed (`k8Gen`, `k8GenRight`, `assocNatFirst`, `assocNat`). -/
theorem pentTgt₂Iso_eq :
    pentInvTgtNat (𝟙 X) g (𝟙 Z) (𝟙 W) ≪≫
        whiskerLeftIso (assocInv X (V ⊗ Z) W ≫ (assocInv X V Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ V) Z W ≫ assoc X V (Z ⊗ W))
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorIdRight g Z W))) =
      pentTgt₂Iso X g Z W := by
  dsimp only [pentInvTgtNat]
  rw [pentTgt₂Iso, k8Gen_symm, k8GenRight_eq_whiskerNatRight, assocNatFirst, assocNat_id_id_unitNest_eq]
  conv_rhs => enter [2, 2]; rw [compNat_conj_middle, whiskerRightIso_self_symm_trans, ← compNat_whiskerLeft]
  conv_rhs => enter [2]; rw [← compNat_whiskerLeft]
  conv_rhs => rw [← compNat_whiskerLeft]

/-- **The k15 transport in the 2nd slot** (EVAL_LINK_PLAN.md §5a): `pentagonInvPair X − Z W` is natural along `g : V ⟶ V'` — the
letter `U_X ⊗ ((g ⊗ U_Z) ⊗ U_W)` passes `pentagonInvPair X V' Z W` by `pentSrc₂` (through the source `U_X ⊗ a`) and `pentTgt₂`
(through the four letters of the target). The modification axiom `pentagonInvPair_isModif` at `(U_X, g, U_Z, U_W)`, its two
squares read with the unit constraint of `⊗` (`pentSrc₂Iso_eq`, `pentTgt₂Iso_eq`). -/
theorem pentagonInvPair_natural₂ :
    (𝟙 X ⊗ₘ ((g ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)) ◁ (pentagonInvPair X V' Z W).hom ≫ pentTgt₂ X g Z W =
      pentSrc₂ X g Z W ≫ (pentagonInvPair X V Z W).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 (Z ⊗ W))) := by
  have H := (pentagonInvPair_isModif (𝟙 X) g (𝟙 Z) (𝟙 W)).postWhisker
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (tensorIdRight g Z W)))
  rw [pentSrc₂Iso_eq, pentTgt₂Iso_eq] at H
  rw [pentSrc₂_eq_whiskerNatLeft]
  exact H

end Brick2

end Weak2

end Cattrace.MonoidalBicategory
