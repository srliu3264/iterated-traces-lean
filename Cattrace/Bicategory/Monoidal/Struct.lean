import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Cattrace.Bicategory.Functor.Prod
import Cattrace.Bicategory.NaturalTransformation.Prod
import Cattrace.Bicategory.StrongTransWhisker
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence

/-!
# Monoidal bicategories: the 1-cell data and the Struct-level helpers

`Cattrace.MonoidalBicategoryStruct` (Stay's 1-cell data of a monoidal bicategory, `ccb.tex` lines 690-1103; the paper's
Definition 6.3, `iterated_traces.tex` lines 961-983; node `def_monoidal_bicategory`, item D1-D6) and every declaration stated over it:
the endpoint pseudofunctors, the `Pseudofunctor` congruence lemmas and `AdjEquiv.castId`, the variations of a 2-cell along an
adjoint equivalence, the components (`tensorObj` with the scoped notation `⊗`, `tensorHom` with `⊗ₘ`, `assoc`, `lunit`, `runit`, their
adjoint inverses and naturality 2-cells), the structural tensorator cells, the pentagonator and 2-unitor sources and targets.

This module is `Cattrace/Bicategory/Monoidal/Basic.lean` lines 1-727 of 2026-11-12 (commit `cf5502b6`), moved here verbatim on
2026-11-12 under `coord/changes/weak_classes.md` §4.1 so that the fully weak class `Cattrace.MonoidalBicategoryWeak`
(`Cattrace.Bicategory.Monoidal.Weak.Basic`) and the quasistrict class `Cattrace.MonoidalBicategory`
(`Cattrace.Bicategory.Monoidal.Basic`, which imports both) share it. Every name and namespace is unchanged; nothing here binds a class
above `MonoidalBicategoryStruct`. Importers of `Cattrace.Bicategory.Monoidal.Basic` see everything as before.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

section Rebracketing

variable (B : Type u) [Bicategory.{w, v} B]

/-- The strict pseudofunctor `B × (B × B) ⥤ᵖ (B × B) × B`, `(X, Y, Z) ↦ ((X, Y), Z)`, that identifies
the two bracketings of the product bicategory `B × B × B` (the node: "the bracketings being identified
through the strict isomorphism `((X, Y), Z) ↦ (X, (Y, Z))`"); it is used to give the two endpoints of
the associator, `⊗ ∘ (⊗ × 1)` and `⊗ ∘ (1 × ⊗)`, the common domain `B × B × B`. Everything is
componentwise, so the unit and composition constraints are identities. -/
def prodAssocInv : StrictPseudofunctor (B × B × B) ((B × B) × B) := .mk'
  { obj X := ((X.1, X.2.1), X.2.2)
    map f := (f.1 ×ₘ f.2.1) ×ₘ f.2.2
    map₂ η := (η.1 ×ₘ η.2.1) ×ₘ η.2.2 }

end Rebracketing

/-! ### Equal pseudofunctors and the transported identity equivalence

The congruence lemmas and `AdjEquiv.castId` state what "the associator is the identity" means for an adjoint equivalence
between equal pseudofunctors (used by the quasistrict fields below; moved here from `Cattrace.Bicategory.Monoidal.Gray`
by `coord/changes/quasistrict.md`, names unchanged; the three simp attributes of `castId_rfl`, `castId_homApp`, `castId_invApp`
stay attached in `Gray`, so that no importer of this module gets a new simp lemma). -/

namespace Pseudofunctor

variable {J : Type u₁} [Bicategory.{w₁, v₁} J] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Equal pseudofunctors have equal values on 0-cells. -/
theorem obj_congr {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) (X : J) :
    F.obj X = G.obj X := by
  subst h; rfl

/-- Equal pseudofunctors have heterogeneously equal values on 1-cells. -/
theorem map_congr_heq {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) {X Y : J} (f : X ⟶ Y) :
    HEq (F.map f) (G.map f) := by
  subst h; rfl

/-- In a 2-category, equal pseudofunctors have equal values on 1-cells up to the casts along
`obj_congr` (in a weak bicategory `𝟙 ≫ f ≫ 𝟙 ≠ f`, so only `map_congr_heq` holds there). -/
theorem map_congr [Bicategory.Strict C] {F G : CategoryTheory.Pseudofunctor J C} (h : F = G)
    {X Y : J} (f : X ⟶ Y) :
    F.map f = eqToHom (obj_congr h X) ≫ G.map f ≫ eqToHom (obj_congr h Y).symm := by
  subst h; simp

/-- Equal pseudofunctors have heterogeneously equal values on 2-cells. -/
theorem map₂_congr_heq {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) {X Y : J}
    {f g : X ⟶ Y} (η : f ⟶ g) : HEq (F.map₂ η) (G.map₂ η) := by
  subst h; rfl

/-- Equal pseudofunctors have heterogeneously equal composition constraints (for the tensor product
of a Gray monoid: the tensorator of `⊗ ∘ (⊗ × 1)` is that of `⊗ ∘ (1 × ⊗)`, the compatibility of the
interchanger with the strict associativity). -/
theorem mapComp_congr_heq {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) {X Y Z : J}
    (f : X ⟶ Y) (g : Y ⟶ Z) : HEq (F.mapComp f g) (G.mapComp f g) := by
  subst h; rfl

/-- Equal pseudofunctors have heterogeneously equal unit constraints. -/
theorem mapId_congr_heq {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) (X : J) :
    HEq (F.mapId X) (G.mapId X) := by
  subst h; rfl

namespace AdjEquiv

/-- The identity adjoint equivalence of `F` in the bicategory of pseudofunctors, transported along an
equality `F = G` of pseudofunctors: this is what "the associator is the identity" means for an
adjoint equivalence `a : ⊗ ∘ (⊗ × 1) ⇒ ⊗ ∘ (1 × ⊗)` whose endpoints are equal pseudofunctors. -/
def castId {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) : AdjEquiv F G :=
  cast (congrArg (AdjEquiv F) h) (Bicategory.Equivalence.id F)

theorem castId_rfl (F : CategoryTheory.Pseudofunctor J C) :
    castId (rfl : F = F) = Bicategory.Equivalence.id F :=
  rfl

/-- The components of the transported identity equivalence are casts. -/
theorem castId_homApp {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) (X : J) :
    (castId h).homApp X = eqToHom (obj_congr h X) := by
  subst h; rfl

/-- The components of the adjoint inverse of the transported identity equivalence are casts. -/
theorem castId_invApp {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) (X : J) :
    (castId h).invApp X = eqToHom (obj_congr h X).symm := by
  subst h; rfl

section Strict

variable [Bicategory.Strict C]

/-- In a 2-category, the unit of the transported identity equivalence is a cast (it is the unitor
`(ρ_ (𝟙 _)).symm` of the identity equivalence, a cast in a strict bicategory). -/
theorem castId_unitApp_hom {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) (X : J) :
    ((castId h).unitApp X).hom =
      eqToHom (by rw [castId_homApp h X, castId_invApp h X, eqToHom_trans, eqToHom_refl]) := by
  subst h
  change (ρ_ (𝟙 (F.obj X))).inv = _
  rw [Bicategory.Strict.rightUnitor_eqToIso]
  exact rfl

/-- In a 2-category, the counit of the transported identity equivalence is a cast. -/
theorem castId_counitApp_hom {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) (X : J) :
    ((castId h).counitApp X).hom =
      eqToHom (by rw [castId_homApp h X, castId_invApp h X, eqToHom_trans, eqToHom_refl]) := by
  subst h
  change (ρ_ (𝟙 (F.obj X))).hom = _
  rw [Bicategory.Strict.rightUnitor_eqToIso]
  exact rfl

/-- In a 2-category, the naturality 2-cells of the transported identity transformation are casts. -/
theorem castId_hom_naturality_hom {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) {X Y : J}
    (f : X ⟶ Y) :
    ((castId h).hom.naturality f).hom =
      eqToHom (by rw [map_congr h f]; simp [castId_homApp]) := by
  subst h
  change (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv = _
  rw [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
  exact rfl

/-- In a 2-category, the naturality 2-cells of the adjoint inverse of the transported identity
transformation are casts. -/
theorem castId_inv_naturality_hom {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) {X Y : J}
    (f : X ⟶ Y) :
    ((castId h).inv.naturality f).hom =
      eqToHom (by rw [map_congr h f]; simp [castId_invApp]) := by
  subst h
  change (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv = _
  rw [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
  exact rfl

end Strict

end AdjEquiv

end Pseudofunctor

/-! ### Variations of a 2-cell along an adjoint equivalence (node (0), "Variations") -/

section Variations

variable {C : Type u} [Bicategory.{w, v} C] {X Y W : C}

/-- (V1) Reversing the first factor of the source: for an adjoint equivalence `e : X → Y` with
inverse `e'` and counit `ε : e' ≫ e ≅ 𝟙 Y`, a 2-isomorphism `θ : e ≫ F' ≅ G` gives
`F' ≅ e' ≫ G`, namely `(ε⁻¹ ▷ F') ; (e' ◁ θ)` (Stay lines 666-688, "reversing an edge"; the node's
(V1)). -/
def varSrcFirst {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F' : Y ⟶ W} {G : X ⟶ W}
    (θ : e ≫ F' ≅ G) : F' ≅ e' ≫ G :=
  (λ_ F').symm ≪≫ whiskerRightIso ε.symm F' ≪≫ α_ e' e F' ≪≫ whiskerLeftIso e' θ

/-- (V2) Reversing the first factor of the target: `θ : F ≅ e ≫ G'` gives `e' ≫ F ≅ G'`, namely
`(e' ◁ θ) ; (ε ▷ G')` (the node's (V2)). -/
def varTgtFirst {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F : X ⟶ W} {G' : Y ⟶ W}
    (θ : F ≅ e ≫ G') : e' ≫ F ≅ G' :=
  whiskerLeftIso e' θ ≪≫ (α_ e' e G').symm ≪≫ whiskerRightIso ε G' ≪≫ λ_ G'

/-- (V3) Reversing the last factor of the source: for `e : X → Y` with unit `η : 𝟙 X ≅ e ≫ e'`,
`θ : F' ≫ e ≅ G` gives `F' ≅ G ≫ e'`, namely `(F' ◁ η) ; (θ ▷ e')` (the node's (V3)). -/
def varSrcLast {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F' : W ⟶ X} {G : W ⟶ Y}
    (θ : F' ≫ e ≅ G) : F' ≅ G ≫ e' :=
  (ρ_ F').symm ≪≫ whiskerLeftIso F' η ≪≫ (α_ F' e e').symm ≪≫ whiskerRightIso θ e'

/-- (V4) Reversing the last factor of the target: `θ : F ≅ G' ≫ e` gives `F ≫ e' ≅ G'`, namely
`(θ ▷ e') ; (G' ◁ η⁻¹)` (the node's (V4)). -/
def varTgtLast {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F : W ⟶ Y} {G' : W ⟶ X}
    (θ : F ≅ G' ≫ e) : F ≫ e' ≅ G' :=
  whiskerRightIso θ e' ≪≫ α_ G' e e' ≪≫ whiskerLeftIso G' η.symm ≪≫ ρ_ G'

/-- The full reversal `Γ^•` of an invertible 2-cell `Γ : F ≅ G` between composites of adjoint
equivalences `F, G : X → Y`, given the counit `ε_F : F' ≫ F ≅ 𝟙 Y` of `F` and the unit
`η_G : 𝟙 X ≅ G ≫ G'` of `G` (composite data for composites): `Γ^• : F' ≅ G'` is
`(F' ◁ η_G) ; ((F' ◁ Γ⁻¹) ▷ G') ; (ε_F ▷ G')`, the mate of `Γ⁻¹` along every edge at once (the
node's "full reversal", Stay's `π^•`, `R^•`, `S^•`). -/
def fullMate {F G : X ⟶ Y} {F' G' : Y ⟶ X} (εF : F' ≫ F ≅ 𝟙 Y) (ηG : 𝟙 X ≅ G ≫ G') (Γ : F ≅ G) :
    F' ≅ G' :=
  (ρ_ F').symm ≪≫ whiskerLeftIso F' ηG ≪≫ (α_ F' G G').symm ≪≫
    whiskerRightIso (whiskerLeftIso F' Γ.symm) G' ≪≫ whiskerRightIso εF G' ≪≫ λ_ G'

/-- The unit of the composite `s₁ ≫ s₂` of two adjoint equivalences, with inverse `t₂ ≫ t₁`:
`η₁ ; (s₁ ◁ (η₂ ▷ t₁))` with the unitor and associators (the node's `η_F` for composites). -/
def compUnit₂ {a b c : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) : 𝟙 a ≅ (s₁ ≫ s₂) ≫ (t₂ ≫ t₁) :=
  η₁ ≪≫ whiskerLeftIso s₁ ((λ_ t₁).symm ≪≫ whiskerRightIso η₂ t₁ ≪≫ α_ s₂ t₂ t₁) ≪≫
    (α_ s₁ s₂ (t₂ ≫ t₁)).symm

/-- The counit of the composite `s₁ ≫ s₂` of two adjoint equivalences, with inverse `t₂ ≫ t₁`:
`(t₂ ◁ (ε₁ ▷ s₂)) ; ε₂` with the associators and unitor (the node's `ε_F` for composites). -/
def compCounit₂ {a b c : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) : (t₂ ≫ t₁) ≫ (s₁ ≫ s₂) ≅ 𝟙 c :=
  α_ t₂ t₁ (s₁ ≫ s₂) ≪≫ whiskerLeftIso t₂ ((α_ t₁ s₁ s₂).symm ≪≫ whiskerRightIso ε₁ s₂ ≪≫ λ_ s₂) ≪≫
    ε₂

end Variations

section Endpoints

variable (B : Type u) [Bicategory.{w, v} B] (tensor : (B × B) ⥤ᵖ B) (I : B)

/-- The pseudofunctor `⊗ ∘ (⊗ × 1_B) : B × B × B → B`, `(X, Y, Z) ↦ (X ⊗ Y) ⊗ Z`, the source of the
associator (node D4; Stay line 694-696 "`(A B) C` as a shorthand for `⊗ ∘ (⊗ × 1)`"). -/
abbrev assocSource : (B × B × B) ⥤ᵖ B :=
  (prodAssocInv B).toPseudofunctor.comp ((tensor.prod (Pseudofunctor.id B)).comp tensor)

/-- The pseudofunctor `⊗ ∘ (1_B × ⊗) : B × B × B → B`, `(X, Y, Z) ↦ X ⊗ (Y ⊗ Z)`, the target of the
associator (node D4). -/
abbrev assocTarget : (B × B × B) ⥤ᵖ B :=
  ((Pseudofunctor.id B).prod tensor).comp tensor

/-- The pseudofunctor `⊗ ∘ (I, 1_B) : B → B`, `X ↦ I ⊗ X`, `f ↦ 𝟙 I ⊗ₘ f`, the source of the left
unitor (node D5; Mathlib's `Prod.sectR I B` composed with `⊗`). -/
abbrev leftUnitSource : B ⥤ᵖ B :=
  (Prod.sectR I B).toPseudofunctor.comp tensor

/-- The pseudofunctor `⊗ ∘ (1_B, I) : B → B`, `X ↦ X ⊗ I`, `f ↦ f ⊗ₘ 𝟙 I`, the source of the right
unitor (node D6; Mathlib's `Prod.sectL B I` composed with `⊗`). -/
abbrev rightUnitSource : B ⥤ᵖ B :=
  (Prod.sectL B I).toPseudofunctor.comp tensor

end Endpoints

/-- The 1-cell-level data of a monoidal bicategory (Campbell–Ponto, Definition 6.3, lines 965-969
and 976-978; Stay, `ccb.tex` lines 690-702 and 837-840; the node's D1-D6): a pseudofunctor
`⊗ : B × B → B` whose composition constraint is the tensorator and whose unit constraint is the unit
constraint of `⊗`; a 0-cell `I`; the associator `a`, a pseudonatural adjoint equivalence from
`⊗ ∘ (⊗ × 1)` to `⊗ ∘ (1 × ⊗)`; and the unitors `L` (Stay's `l`) and `R` (Stay's `r`), pseudonatural
adjoint equivalences from `X ↦ I ⊗ X` and `X ↦ X ⊗ I` to the identity. The 2-cell data and the axioms
are in `Cattrace.MonoidalBicategory`. -/
class MonoidalBicategoryStruct (B : Type u) [Bicategory.{w, v} B] where
  /-- The tensor product `⊗ : B × B → B`, a pseudofunctor on the product bicategory
  (`CategoryTheory.Bicategory.prod`); `tensor.mapComp` is the tensorator and `tensor.mapId` the unit
  constraint (node D2; paper lines 965-967; Stay lines 692-696). -/
  tensor : (B × B) ⥤ᵖ B
  /-- The monoidal unit 0-cell `I` (node D3; paper line 976; Stay line 838). -/
  unit : B
  /-- The associator `a : ⊗ ∘ (⊗ × 1) ⇒ ⊗ ∘ (1 × ⊗)`, a pseudonatural adjoint equivalence with
  components `a_{X,Y,Z} : (X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)` (node D4; paper line 969; Stay lines 700-702). -/
  associator : Pseudofunctor.AdjEquiv (assocSource B tensor) (assocTarget B tensor)
  /-- The left unitor `L : ⊗ ∘ (I, 1) ⇒ 1`, a pseudonatural adjoint equivalence with components
  `L_X : I ⊗ X → X` (node D5; paper line 978; Stay lines 839-840, his `l`). -/
  leftUnitor : Pseudofunctor.AdjEquiv (leftUnitSource B tensor unit) (Pseudofunctor.id B)
  /-- The right unitor `R : ⊗ ∘ (1, I) ⇒ 1`, a pseudonatural adjoint equivalence with components
  `R_X : X ⊗ I → X` (node D6; paper line 978; Stay lines 839-840, his `r`). -/
  rightUnitor : Pseudofunctor.AdjEquiv (rightUnitSource B tensor unit) (Pseudofunctor.id B)

namespace MonoidalBicategory

section Components

variable (B : Type u) [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The tensor product pseudofunctor of the structure. -/
abbrev tensorFun : (B × B) ⥤ᵖ B := MonoidalBicategoryStruct.tensor (B := B)

/-- The monoidal unit `I`. -/
abbrev unitObj : B := MonoidalBicategoryStruct.unit (B := B)

/-- The associator of the structure. -/
abbrev assocEquiv : Pseudofunctor.AdjEquiv (assocSource B (tensorFun B)) (assocTarget B (tensorFun B)) :=
  MonoidalBicategoryStruct.associator (B := B)

/-- The left unitor of the structure. -/
abbrev lunitEquiv :
    Pseudofunctor.AdjEquiv (leftUnitSource B (tensorFun B) (unitObj B)) (Pseudofunctor.id B) :=
  MonoidalBicategoryStruct.leftUnitor (B := B)

/-- The right unitor of the structure. -/
abbrev runitEquiv :
    Pseudofunctor.AdjEquiv (rightUnitSource B (tensorFun B) (unitObj B)) (Pseudofunctor.id B) :=
  MonoidalBicategoryStruct.rightUnitor (B := B)

variable {B}

/-- The tensor product of 0-cells, `X ⊗ Y`. -/
abbrev tensorObj (X Y : B) : B := (tensorFun B).obj (X, Y)

@[inherit_doc] scoped infixr:70 " ⊗ " => tensorObj

/-- The tensor product of 1-cells, `f ⊗ₘ g := ⊗(f, g)`; Stay's `A f`, `f D` are `𝟙 A ⊗ₘ f`,
`f ⊗ₘ 𝟙 D`. -/
abbrev tensorHom {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') : X ⊗ Y ⟶ X' ⊗ Y' :=
  (tensorFun B).map (f ×ₘ g)

@[inherit_doc] scoped infixr:70 " ⊗ₘ " => tensorHom

/-- The component `a_{X,Y,Z} : (X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)` of the associator. -/
abbrev assoc (X Y Z : B) : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) :=
  Pseudofunctor.AdjEquiv.homApp (assocEquiv B) (X, Y, Z)

/-- The naturality 2-isomorphism of the associator at the 1-cell `(f, g, h)`:
`((f ⊗ g) ⊗ h) ⊙ a_{X',Y',Z'} ≅ a_{X,Y,Z} ⊙ (f ⊗ (g ⊗ h))` (the node's `a_{(f,g,h)}`; Mathlib's
direction, the inverse of Stay's line 702). -/
abbrev assocNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z' ≅ assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  (assocEquiv B).hom.naturality (f ×ₘ (g ×ₘ h))

/-- The component `L_X : I ⊗ X → X` of the left unitor. -/
abbrev lunit (X : B) : unitObj B ⊗ X ⟶ X :=
  Pseudofunctor.AdjEquiv.homApp (lunitEquiv B) X

/-- The naturality 2-isomorphism of the left unitor at `f`: `(I ⊗ f) ⊙ L_{X'} ≅ L_X ⊙ f` (the node's
`L_f`). -/
abbrev lunitNat {X X' : B} (f : X ⟶ X') : (𝟙 (unitObj B) ⊗ₘ f) ≫ lunit X' ≅ lunit X ≫ f :=
  (lunitEquiv B).hom.naturality f

/-- The component `R_X : X ⊗ I → X` of the right unitor. -/
abbrev runit (X : B) : X ⊗ unitObj B ⟶ X :=
  Pseudofunctor.AdjEquiv.homApp (runitEquiv B) X

/-- The naturality 2-isomorphism of the right unitor at `f`: `(f ⊗ I) ⊙ R_{X'} ≅ R_X ⊙ f` (the node's
`R_f`). -/
abbrev runitNat {X X' : B} (f : X ⟶ X') : (f ⊗ₘ 𝟙 (unitObj B)) ≫ runit X' ≅ runit X ≫ f :=
  (runitEquiv B).hom.naturality f

/-- The component `a^•_{X,Y,Z} : X ⊗ (Y ⊗ Z) → (X ⊗ Y) ⊗ Z` of the adjoint inverse of the associator
(the paper's `a⁻¹`; Stay's `a^•`, `ccb.tex` line 631). -/
abbrev assocInv (X Y Z : B) : X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z :=
  Pseudofunctor.AdjEquiv.invApp (assocEquiv B) (X, Y, Z)

/-- The component `L^•_X : X → I ⊗ X` of the adjoint inverse of the left unitor (the paper's `L_X⁻¹`,
Definition 6.4). -/
abbrev lunitInv (X : B) : X ⟶ unitObj B ⊗ X :=
  Pseudofunctor.AdjEquiv.invApp (lunitEquiv B) X

/-- The component `R^•_X : X → X ⊗ I` of the adjoint inverse of the right unitor (the paper's `R_X⁻¹`,
Definition 6.4). -/
abbrev runitInv (X : B) : X ⟶ X ⊗ unitObj B :=
  Pseudofunctor.AdjEquiv.invApp (runitEquiv B) X

end Components

section Structural

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The tensorator for two 1-cells whiskered on the left by the 0-cell `X`:
`(𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≅ 𝟙 X ⊗ₘ (s₁ ≫ s₂)`, the inverse of `tensor.mapComp` followed by `⊗` applied to
`(λ_ (𝟙 X), 𝟙) : (𝟙 X ≫ 𝟙 X, s₁ ≫ s₂) ≅ (𝟙 X, s₁ ≫ s₂)` (`λ_ (𝟙 X) = ρ_ (𝟙 X)` in any bicategory). This is
how Stay's "`A (f ∘ g)`" is compared with "`(A f) ∘ (A g)`" (his tensorator convention, lines 694-696). -/
def tensorLeftComp (X : B) {Y Z W : B} (s₁ : Y ⟶ Z) (s₂ : Z ⟶ W) :
    (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≅ 𝟙 X ⊗ₘ (s₁ ≫ s₂) :=
  ((tensorFun B).mapComp (𝟙 X ×ₘ s₁) (𝟙 X ×ₘ s₂)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 X)) (Iso.refl (s₁ ≫ s₂)))

/-- The tensorator for two 1-cells whiskered on the right by the 0-cell `W`:
`(s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W) ≅ (s₁ ≫ s₂) ⊗ₘ 𝟙 W`, the inverse of `tensor.mapComp` followed by `⊗` applied
to `(𝟙, λ_ (𝟙 W))`. -/
def tensorRightComp {X Y Z : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (W : B) :
    (s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W) ≅ (s₁ ≫ s₂) ⊗ₘ 𝟙 W :=
  ((tensorFun B).mapComp (s₁ ×ₘ 𝟙 W) (s₂ ×ₘ 𝟙 W)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (s₁ ≫ s₂)) (λ_ (𝟙 W)))

/-- The tensorator for three 1-cells whiskered on the left by `X`:
`(𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≅ 𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃)`, two uses of `tensorLeftComp`. -/
def tensorLeftComp₃ (X : B) {Y Z W V : B} (s₁ : Y ⟶ Z) (s₂ : Z ⟶ W) (s₃ : W ⟶ V) :
    (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≅ 𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃) :=
  whiskerLeftIso (𝟙 X ⊗ₘ s₁) (tensorLeftComp X s₂ s₃) ≪≫ tensorLeftComp X s₁ (s₂ ≫ s₃)

/-- The tensorator for three 1-cells whiskered on the right by `V`:
`(s₁ ⊗ₘ 𝟙 V) ≫ (s₂ ⊗ₘ 𝟙 V) ≫ (s₃ ⊗ₘ 𝟙 V) ≅ (s₁ ≫ s₂ ≫ s₃) ⊗ₘ 𝟙 V`, two uses of `tensorRightComp`. -/
def tensorRightComp₃ {X Y Z W : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ W) (V : B) :
    (s₁ ⊗ₘ 𝟙 V) ≫ (s₂ ⊗ₘ 𝟙 V) ≫ (s₃ ⊗ₘ 𝟙 V) ≅ (s₁ ≫ s₂ ≫ s₃) ⊗ₘ 𝟙 V :=
  whiskerLeftIso (s₁ ⊗ₘ 𝟙 V) (tensorRightComp s₂ s₃ V) ≪≫ tensorRightComp s₁ (s₂ ≫ s₃) V

/-- A 2-isomorphism `e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂` whiskered on the left by the 0-cell `X`, as a 2-cell
between the composites of the whiskered factors: Stay's "`A e`", i.e. `𝟙 X ⊗ e` conjugated by the
tensorators `tensorLeftComp₃` and `tensorLeftComp`. -/
def tensorLeftIso₃₂ (X : B) {Y Z W V U : B} {s₁ : Y ⟶ Z} {s₂ : Z ⟶ W} {s₃ : W ⟶ V} {t₁ : Y ⟶ U}
    {t₂ : U ⟶ V} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂) :
    (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≅ (𝟙 X ⊗ₘ t₁) ≫ (𝟙 X ⊗ₘ t₂) :=
  tensorLeftComp₃ X s₁ s₂ s₃ ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) e) ≪≫
    (tensorLeftComp X t₁ t₂).symm

/-- A 2-isomorphism `e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂` whiskered on the right by the 0-cell `V`: Stay's
"`e E`", i.e. `e ⊗ 𝟙 V` conjugated by the tensorators `tensorRightComp₃` and `tensorRightComp`. -/
def tensorRightIso₃₂ {X Y Z W U : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W} {t₁ : X ⟶ U} {t₂ : U ⟶ W}
    (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂) (V : B) :
    (s₁ ⊗ₘ 𝟙 V) ≫ (s₂ ⊗ₘ 𝟙 V) ≫ (s₃ ⊗ₘ 𝟙 V) ≅ (t₁ ⊗ₘ 𝟙 V) ≫ (t₂ ⊗ₘ 𝟙 V) :=
  tensorRightComp₃ s₁ s₂ s₃ V ≪≫ (tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 V))) ≪≫
    (tensorRightComp t₁ t₂ V).symm

/-- A 2-isomorphism `e : s ≅ t₁ ≫ t₂` whiskered on the left by `X`: Stay's "`A e`", i.e. `𝟙 X ⊗ e`
followed by the inverse tensorator `tensorLeftComp`. -/
def tensorLeftIso₁₂ (X : B) {Y W U : B} {s : Y ⟶ W} {t₁ : Y ⟶ U} {t₂ : U ⟶ W} (e : s ≅ t₁ ≫ t₂) :
    𝟙 X ⊗ₘ s ≅ (𝟙 X ⊗ₘ t₁) ≫ (𝟙 X ⊗ₘ t₂) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) e) ≪≫ (tensorLeftComp X t₁ t₂).symm

/-- A 2-isomorphism `e : s ≅ t₁ ≫ t₂` whiskered on the right by `W`: Stay's "`e D`", i.e. `e ⊗ 𝟙 W`
followed by the inverse tensorator `tensorRightComp`. -/
def tensorRightIso₁₂ {X Y U : B} {s : X ⟶ Y} {t₁ : X ⟶ U} {t₂ : U ⟶ Y} (e : s ≅ t₁ ≫ t₂) (W : B) :
    s ⊗ₘ 𝟙 W ≅ (t₁ ⊗ₘ 𝟙 W) ≫ (t₂ ⊗ₘ 𝟙 W) :=
  (tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W))) ≪≫ (tensorRightComp t₁ t₂ W).symm

/-- The unit constraint of `⊗` on the left factor: `(𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s ≅ 𝟙 (X ⊗ Y) ⊗ₘ s`, i.e. `⊗` applied to
`(tensor.mapId (X, Y), 𝟙 s)`; it compares `U_X ⊗ U_Y` with `U_{X ⊗ Y}` where the naturality of `a` at
`(U_X, U_Y, s)` meets Stay's "`(A B) s`". -/
def tensorIdLeft (X Y : B) {Z W : B} (s : Z ⟶ W) :
    (𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s ≅ 𝟙 (X ⊗ Y) ⊗ₘ s :=
  (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (X, Y)) (Iso.refl s))

/-- The unit constraint of `⊗` on the right factor: `s ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y) ≅ s ⊗ₘ 𝟙 (X ⊗ Y)`, i.e. `⊗` applied
to `(𝟙 s, tensor.mapId (X, Y))`; it compares `U_X ⊗ U_Y` with `U_{X ⊗ Y}` where the naturality of `a` at
`(s, U_X, U_Y)` meets Stay's "`s (D E)`". -/
def tensorIdRight {Z W : B} (s : Z ⟶ W) (X Y : B) :
    s ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y) ≅ s ⊗ₘ 𝟙 (X ⊗ Y) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl s) ((tensorFun B).mapId (X, Y)))

/-- The naturality 2-isomorphism of a pseudonatural transformation `(−) ⊗ 1` built from one with
naturality `n : x ≫ s' ≅ s ≫ y` and whiskered on the right by `1_D`:
`(x ⊗ₘ k) ≫ (s' ⊗ₘ 𝟙 D') ≅ (s ⊗ₘ 𝟙 D) ≫ (y ⊗ₘ k)`, the inverse tensorator, `⊗` applied to
`(n, ρ_ k ≪≫ (λ_ k).symm)`, and the tensorator. It is the naturality of
`Cattrace.Pseudofunctor.StrongTrans.postcomp (StrongTrans.prod σ (StrongTrans.id _)) tensor` written
in components (the identity transformation has naturality `ρ_ ≪≫ λ_.symm`); Stay's "`a D`", "`l B`",
"`r B`" edges. -/
def whiskerNatRight {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) {D D' : B} (k : D ⟶ D') :
    (x ⊗ₘ k) ≫ (s' ⊗ₘ 𝟙 D') ≅ (s ⊗ₘ 𝟙 D) ≫ (y ⊗ₘ k) :=
  ((tensorFun B).mapComp (x ×ₘ k) (s' ×ₘ 𝟙 D')).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod n (ρ_ k ≪≫ (λ_ k).symm)) ≪≫
    (tensorFun B).mapComp (s ×ₘ 𝟙 D) (y ×ₘ k)

/-- The naturality 2-isomorphism of a pseudonatural transformation `1 ⊗ (−)` built from one with
naturality `n : x ≫ s' ≅ s ≫ y` and whiskered on the left by `1_A`:
`(f ⊗ₘ x) ≫ (𝟙 A' ⊗ₘ s') ≅ (𝟙 A ⊗ₘ s) ≫ (f ⊗ₘ y)`, the inverse tensorator, `⊗` applied to
`(ρ_ f ≪≫ (λ_ f).symm, n)`, and the tensorator (the naturality of the post-whiskering by `⊗` of
`StrongTrans.prod (StrongTrans.id _) σ`); Stay's "`A a`", "`A l`", "`A r`" edges. -/
def whiskerNatLeft {A A' : B} (f : A ⟶ A') {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y}
    {y : Y ⟶ Y'} (n : x ≫ s' ≅ s ≫ y) :
    (f ⊗ₘ x) ≫ (𝟙 A' ⊗ₘ s') ≅ (𝟙 A ⊗ₘ s) ≫ (f ⊗ₘ y) :=
  ((tensorFun B).mapComp (f ×ₘ x) (𝟙 A' ×ₘ s')).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) n) ≪≫
    (tensorFun B).mapComp (𝟙 A ×ₘ s) (f ×ₘ y)

/-- The naturality 2-isomorphism of a vertical composite of two pseudonatural transformations, from
those of the factors: for `n₁ : x ≫ s₁ ≅ t₁ ≫ y₁` and `n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y`,
`x ≫ (s₁ ≫ s₂) ≅ (t₁ ≫ t₂) ≫ y`, with the associators of `B` as in Mathlib's `StrongTrans.vcomp`
(`Mathlib/CategoryTheory/Bicategory/NaturalTransformation/Oplax.lean` lines 400-401). -/
def compNat {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    x ≫ (s₁ ≫ s₂) ≅ (t₁ ≫ t₂) ≫ y :=
  (α_ x s₁ s₂).symm ≪≫ whiskerRightIso n₁ s₂ ≪≫ α_ t₁ y₁ s₂ ≪≫ whiskerLeftIso t₁ n₂ ≪≫
    (α_ t₁ t₂ y).symm

end Structural

section AssocData

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The naturality 2-isomorphism of the adjoint inverse `a^•` of the associator at `(f, g, h)`:
`(f ⊗ (g ⊗ h)) ⊙ a^•_{X',Y',Z'} ≅ a^•_{X,Y,Z} ⊙ ((f ⊗ g) ⊗ h)` (the node's `(a^•)_{(f,g,h)}`;
`a^•` is pseudonatural as the inverse of a pseudonatural adjoint equivalence). -/
abbrev assocInvNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z' ≅ assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) :=
  (assocEquiv B).inv.naturality (f ×ₘ (g ×ₘ h))

/-- The unit `η^a_{X,Y,Z} : 𝟙 ≅ a_{X,Y,Z} ⊙ a^•_{X,Y,Z}` of the adjoint equivalence `a` at `(X, Y, Z)`
(Stay's `e` inverted, line 629; the node's `η_a`). -/
abbrev assocUnit (X Y Z : B) : 𝟙 ((X ⊗ Y) ⊗ Z) ≅ assoc X Y Z ≫ assocInv X Y Z :=
  Pseudofunctor.AdjEquiv.unitApp (assocEquiv B) (X, Y, Z)

/-- The counit `ε^a_{X,Y,Z} : a^•_{X,Y,Z} ⊙ a_{X,Y,Z} ≅ 𝟙` of the adjoint equivalence `a` at
`(X, Y, Z)` (Stay's `i`; the node's `ε_a`). -/
abbrev assocCounit (X Y Z : B) : assocInv X Y Z ≫ assoc X Y Z ≅ 𝟙 (X ⊗ (Y ⊗ Z)) :=
  Pseudofunctor.AdjEquiv.counitApp (assocEquiv B) (X, Y, Z)

/-- The unit of the whiskered adjoint equivalence `𝟙 X ⊗ₘ s` (with inverse `𝟙 X ⊗ₘ s'`) from the unit
`η : 𝟙 ≅ s ≫ s'` of `s`: the inverse unit constraint `tensor.mapId (X, Y)`, then `⊗` applied to
`(𝟙, η)`, then the inverse tensorator `tensorLeftComp` (the node: "`(X ⊗ f)^• = X ⊗ f^•`, unit and
counit `⊗` applied to `(1, η_f)`, `(1, ε_f)` conjugated by `⊗.mapId` and `⊗.mapComp`"). -/
def whiskerLeftEquivUnit (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    𝟙 (X ⊗ Y) ≅ (𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ s') :=
  ((tensorFun B).mapId (X, Y)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) η) ≪≫ (tensorLeftComp X s s').symm

/-- The counit of the whiskered adjoint equivalence `𝟙 X ⊗ₘ s` from the counit `ε : s' ≫ s ≅ 𝟙` of
`s`: the tensorator `tensorLeftComp`, `⊗` applied to `(𝟙, ε)`, the unit constraint `tensor.mapId`. -/
def whiskerLeftEquivCounit (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    (𝟙 X ⊗ₘ s') ≫ (𝟙 X ⊗ₘ s) ≅ 𝟙 (X ⊗ Z) :=
  tensorLeftComp X s' s ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) ε) ≪≫
    (tensorFun B).mapId (X, Z)

/-- The unit of the whiskered adjoint equivalence `s ⊗ₘ 𝟙 W` (with inverse `s' ⊗ₘ 𝟙 W`) from the unit
`η : 𝟙 ≅ s ≫ s'` of `s`: inverse unit constraint, `⊗` applied to `(η, 𝟙)`, inverse tensorator
`tensorRightComp` (the `η^{b⊗I}` of `lem_braiding_unit`). -/
def whiskerRightEquivUnit {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') (W : B) :
    𝟙 (Y ⊗ W) ≅ (s ⊗ₘ 𝟙 W) ≫ (s' ⊗ₘ 𝟙 W) :=
  ((tensorFun B).mapId (Y, W)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod η (Iso.refl (𝟙 W))) ≪≫ (tensorRightComp s s' W).symm

/-- The counit of the whiskered adjoint equivalence `s ⊗ₘ 𝟙 W` from the counit `ε : s' ≫ s ≅ 𝟙` of
`s`: tensorator `tensorRightComp`, `⊗` applied to `(ε, 𝟙)`, unit constraint. -/
def whiskerRightEquivCounit {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) (W : B) :
    (s' ⊗ₘ 𝟙 W) ≫ (s ⊗ₘ 𝟙 W) ≅ 𝟙 (Z ⊗ W) :=
  tensorRightComp s' s W ≪≫ (tensorFun B).map₂Iso (Iso.prod ε (Iso.refl (𝟙 W))) ≪≫
    (tensorFun B).mapId (Z, W)

/-- A 2-isomorphism `e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃` whiskered on the left by the 0-cell `X`
(Stay's "`A e`"): `𝟙 X ⊗ e` conjugated by the tensorators `tensorLeftComp₃` on both sides. -/
def tensorLeftIso₃₃ (X : B) {Y Z W V Z' W' : B} {s₁ : Y ⟶ Z} {s₂ : Z ⟶ W} {s₃ : W ⟶ V}
    {t₁ : Y ⟶ Z'} {t₂ : Z' ⟶ W'} {t₃ : W' ⟶ V} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≅ (𝟙 X ⊗ₘ t₁) ≫ (𝟙 X ⊗ₘ t₂) ≫ (𝟙 X ⊗ₘ t₃) :=
  tensorLeftComp₃ X s₁ s₂ s₃ ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) e) ≪≫
    (tensorLeftComp₃ X t₁ t₂ t₃).symm

/-- A 2-isomorphism `e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃` whiskered on the right by the 0-cell `V`
(Stay's "`e D`"): `e ⊗ 𝟙 V` conjugated by the tensorators `tensorRightComp₃` on both sides. -/
def tensorRightIso₃₃ {X Y Z W Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W} {t₁ : X ⟶ Y'}
    {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) (V : B) :
    (s₁ ⊗ₘ 𝟙 V) ≫ (s₂ ⊗ₘ 𝟙 V) ≫ (s₃ ⊗ₘ 𝟙 V) ≅ (t₁ ⊗ₘ 𝟙 V) ≫ (t₂ ⊗ₘ 𝟙 V) ≫ (t₃ ⊗ₘ 𝟙 V) :=
  tensorRightComp₃ s₁ s₂ s₃ V ≪≫ (tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 V))) ≪≫
    (tensorRightComp₃ t₁ t₂ t₃ V).symm

end AssocData

section TwoCells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The source 1-cell of the pentagonator at `(X, Y, Z, W)`: the component
`(a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W})` of the pseudonatural transformation
`[⊗ ∘ (a × 1)] ⊙ [a ∘ (1 × ⊗ × 1)] ⊙ [⊗ ∘ (1 × a)]` (node D7; Stay's lower path of the pentagon,
lines 703-720). -/
abbrev pentSrc (X Y Z W : B) : ((X ⊗ Y) ⊗ Z) ⊗ W ⟶ X ⊗ (Y ⊗ (Z ⊗ W)) :=
  (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W)

/-- The target 1-cell of the pentagonator at `(X, Y, Z, W)`: the component
`a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` of `[a ∘ (⊗ × 1 × 1)] ⊙ [a ∘ (1 × 1 × ⊗)]` (node D7; Stay's upper path). -/
abbrev pentTgt (X Y Z W : B) : ((X ⊗ Y) ⊗ Z) ⊗ W ⟶ X ⊗ (Y ⊗ (Z ⊗ W)) :=
  assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W)

/-- The naturality 2-isomorphism at the 1-cell `(f, g, h, k)` of the source transformation of the
pentagonator, `[⊗ ∘ (a × 1)] ⊙ [a ∘ (1 × ⊗ × 1)] ⊙ [⊗ ∘ (1 × a)]`: by `compNat` (the vertical composite)
from `whiskerNatRight (assocNat f g h) k` (the factor `a ⊗ 1`), `assocNat f (g ⊗ₘ h) k` (the factor
`a ∘ (1 × ⊗ × 1)`) and `whiskerNatLeft f (assocNat g h k)` (the factor `1 ⊗ a`). -/
def pentSrcNat {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    (((f ⊗ₘ g) ⊗ₘ h) ⊗ₘ k) ≫ pentSrc X' Y' Z' W' ≅ pentSrc X Y Z W ≫ (f ⊗ₘ (g ⊗ₘ (h ⊗ₘ k))) :=
  compNat (whiskerNatRight (assocNat f g h) k)
    (compNat (assocNat f (g ⊗ₘ h) k) (whiskerNatLeft f (assocNat g h k)))

/-- The naturality 2-isomorphism at `(f, g, h, k)` of the target transformation of the pentagonator,
`[a ∘ (⊗ × 1 × 1)] ⊙ [a ∘ (1 × 1 × ⊗)]`: `compNat` of `assocNat (f ⊗ₘ g) h k` and
`assocNat f g (h ⊗ₘ k)`. -/
def pentTgtNat {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    (((f ⊗ₘ g) ⊗ₘ h) ⊗ₘ k) ≫ pentTgt X' Y' Z' W' ≅ pentTgt X Y Z W ≫ (f ⊗ₘ (g ⊗ₘ (h ⊗ₘ k))) :=
  compNat (assocNat (f ⊗ₘ g) h k) (assocNat f g (h ⊗ₘ k))

/-- The source of the left 2-unitor `λ` at `(X, Y)`: `L_X ⊗ Y`, the component of `⊗ ∘ (L × 1)`
(node D8; Stay's edge `l B`, lines 843-851; paper `l ⊗ B`). -/
abbrev leftTwoUnitorSrc (X Y : B) : (unitObj B ⊗ X) ⊗ Y ⟶ X ⊗ Y :=
  lunit X ⊗ₘ 𝟙 Y

/-- The target of the left 2-unitor `λ` at `(X, Y)`: `a_{I,X,Y} ⊙ L_{X⊗Y}`, the component of
`[a ∘ (I, 1, 1)] ⊙ [L ∘ ⊗]` (node D8; Stay's path `a` then `l`; paper `l ∘ a`). -/
abbrev leftTwoUnitorTgt (X Y : B) : (unitObj B ⊗ X) ⊗ Y ⟶ X ⊗ Y :=
  assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)

/-- Naturality at `(f, g)` of the source transformation `⊗ ∘ (L × 1)` of `λ`:
`whiskerNatRight (lunitNat f) g`. -/
def leftTwoUnitorSrcNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ g) ≫ leftTwoUnitorSrc X' Y' ≅ leftTwoUnitorSrc X Y ≫ (f ⊗ₘ g) :=
  whiskerNatRight (lunitNat f) g

/-- Naturality at `(f, g)` of the target transformation `[a ∘ (I, 1, 1)] ⊙ [L ∘ ⊗]` of `λ`:
`compNat` of `assocNat (𝟙 I) f g` and `lunitNat (f ⊗ₘ g)`. -/
def leftTwoUnitorTgtNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ g) ≫ leftTwoUnitorTgt X' Y' ≅ leftTwoUnitorTgt X Y ≫ (f ⊗ₘ g) :=
  compNat (assocNat (𝟙 (unitObj B)) f g) (lunitNat (f ⊗ₘ g))

/-- The source of the middle 2-unitor `μ` at `(X, Y)`: `R_X ⊗ Y`, the component of `⊗ ∘ (R × 1)`
(node D8; Stay's edge `r B`, lines 853-862; paper `r ⊗ B`). -/
abbrev middleTwoUnitorSrc (X Y : B) : (X ⊗ unitObj B) ⊗ Y ⟶ X ⊗ Y :=
  runit X ⊗ₘ 𝟙 Y

/-- The target of the middle 2-unitor `μ` at `(X, Y)`: `a_{X,I,Y} ⊙ (X ⊗ L_Y)`, the component of
`[a ∘ (1, I, 1)] ⊙ [⊗ ∘ (1 × L)]` (node D8; Stay's path `a` then `A l`; paper `(A ⊗ l) ∘ a`). -/
abbrev middleTwoUnitorTgt (X Y : B) : (X ⊗ unitObj B) ⊗ Y ⟶ X ⊗ Y :=
  assoc X (unitObj B) Y ≫ (𝟙 X ⊗ₘ lunit Y)

/-- Naturality at `(f, g)` of the source transformation `⊗ ∘ (R × 1)` of `μ`:
`whiskerNatRight (runitNat f) g`. -/
def middleTwoUnitorSrcNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ g) ≫ middleTwoUnitorSrc X' Y' ≅ middleTwoUnitorSrc X Y ≫ (f ⊗ₘ g) :=
  whiskerNatRight (runitNat f) g

/-- Naturality at `(f, g)` of the target transformation `[a ∘ (1, I, 1)] ⊙ [⊗ ∘ (1 × L)]` of `μ`:
`compNat` of `assocNat f (𝟙 I) g` and `whiskerNatLeft f (lunitNat g)`. -/
def middleTwoUnitorTgtNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ g) ≫ middleTwoUnitorTgt X' Y' ≅ middleTwoUnitorTgt X Y ≫ (f ⊗ₘ g) :=
  compNat (assocNat f (𝟙 (unitObj B)) g) (whiskerNatLeft f (lunitNat g))

/-- The source of the right 2-unitor `ρ` at `(X, Y)`: `R_{X⊗Y}`, the component of `R ∘ ⊗` (node D8;
Stay's edge `r`, lines 864-873; paper `r`). -/
abbrev rightTwoUnitorSrc (X Y : B) : (X ⊗ Y) ⊗ unitObj B ⟶ X ⊗ Y :=
  runit (X ⊗ Y)

/-- The target of the right 2-unitor `ρ` at `(X, Y)`: `a_{X,Y,I} ⊙ (X ⊗ R_Y)`, the component of
`[a ∘ (1, 1, I)] ⊙ [⊗ ∘ (1 × R)]` (node D8; Stay's path `a` then `A r`; paper `(A ⊗ r) ∘ a`). -/
abbrev rightTwoUnitorTgt (X Y : B) : (X ⊗ Y) ⊗ unitObj B ⟶ X ⊗ Y :=
  assoc X Y (unitObj B) ≫ (𝟙 X ⊗ₘ runit Y)

/-- Naturality at `(f, g)` of the source transformation `R ∘ ⊗` of `ρ`: `runitNat (f ⊗ₘ g)`. -/
def rightTwoUnitorSrcNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ g) ⊗ₘ 𝟙 (unitObj B)) ≫ rightTwoUnitorSrc X' Y' ≅ rightTwoUnitorSrc X Y ≫ (f ⊗ₘ g) :=
  runitNat (f ⊗ₘ g)

/-- Naturality at `(f, g)` of the target transformation `[a ∘ (1, 1, I)] ⊙ [⊗ ∘ (1 × R)]` of `ρ`:
`compNat` of `assocNat f g (𝟙 I)` and `whiskerNatLeft f (runitNat g)`. -/
def rightTwoUnitorTgtNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ g) ⊗ₘ 𝟙 (unitObj B)) ≫ rightTwoUnitorTgt X' Y' ≅ rightTwoUnitorTgt X Y ≫ (f ⊗ₘ g) :=
  compNat (assocNat f g (𝟙 (unitObj B))) (whiskerNatLeft f (runitNat g))

end TwoCells

end MonoidalBicategory

end Cattrace
