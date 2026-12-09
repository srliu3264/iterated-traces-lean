import Cattrace.Bicategory.Monoidal.Gray
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor

/-!
# The quasistrict cast calculus

DAG node `lem_quasistrict_cast_calculus`. The tool module of the quasistrict change
(`coord/changes/quasistrict.md` §6.3): by the human's ruling of 2026-10-30 on `coord/HUMAN.md` question 1, read by the
maintainer as Schommer-Pries's Definition 2.28 in full (`literature/schommer-pries-classification-2d-etfts/src/chap2-SymBicat.tex`,
Definitions 2.26-2.28, lines 2352-2409; PDF pp. 144-145), the classes `Cattrace.MonoidalBicategory`,
`Cattrace.BraidedMonoidalBicategoryHexStruct` and `Cattrace.SyllepticMonoidalBicategoryStruct` carry the quasistrict
normalizations as `Prop` fields: every trivialized structure cell is a *cast*, `eqToHom h`/`eqToIso h` for an equality `h`
of 1-cells. This module is the only place where that strictness is turned into instances and simp lemmas, and it is
imported only by proofs that use it: the class modules themselves carry no instance and no simp attribute, so that no
landed module's `simp` set changes (`coord/changes/quasistrict.md` §5.3).

## Contents

* `Cattrace.IsCast θ`, `Cattrace.IsCastIso e`: "the 2-cell is a cast", with the closure lemmas (identity, `eqToHom`,
  composition, inverse, whiskering on both sides in any bicategory; unitors, associator and `⊗≫` in a strict
  2-category; `⊗` applied to a cast) and `IsCast.ext` (two casts between the same 1-cells are equal: proof
  irrelevance). Every uniqueness statement of the bookkeeping nodes is an induction whose cases are closure.
* `Cattrace.MonoidalBicategory.isGrayMonoid : IsGrayMonoid B`, a **theorem, not an instance**: every monoidal bicategory of
  the project is a Gray monoid (`def_gray_monoid`), field for field.
* The namespace `Cattrace.Quasistrict`: `open scoped Cattrace.Quasistrict` is all a proof writes to get the instances
  `Bicategory.Strict B` and `IsGrayMonoid B` (hence Gray.lean's kit as simp lemmas) and this module's simp set; a module
  that does not open it sees nothing of this. The explicit alternative is
  `attribute [local instance] Cattrace.MonoidalBicategory.strict Cattrace.MonoidalBicategory.isGrayMonoid`.
* One block per trivialized cell, three lemmas each (G4's convention): the 1-cell equation as a named theorem, `isCast_<cell>`,
  and `<cell>_hom_eqToHom` / `<cell>_inv_eqToHom` with closed proof terms (the rewrite rules). Monoidal cells (through
  Gray.lean's kit): `assocUnit`, `assocCounit`, the unit and counit of `L`, `R`, the naturality cells of `a`, `a^•`, `L`, `R`,
  the unit constraint `ι`, `π`, `λ`, `μ`, `ρ`, `tensorLeftComp`, `tensorRightComp`, `tensorIdLeft`, `tensorIdRight`, the
  interchanger at identities and at casts, `blockInterchange` at identities and casts. Braided cells: `hexR`, `hexS`, the
  braiding and its adjunction data at the unit, `braidNat` at an identity or a cast, the tensorator, `interchanger` and
  `blockInterchange` at a braiding. σ block: `syllepsis`, `braidUnit`, `braidCounit`, `syllepsisMate`.
* Schommer-Pries's Lemma `lma:QSbraidinggivenbyinterchange` (lines 2413-2447), `braidNat_eq_interchanger`: the two-argument
  naturality cell of the braiding is the interchanger, conjugated by casts.
* Reserved section "G2's lemmas" (`coord/changes/quasistrict.md` §6.3 item 5).

The `Words`-specific shapes (`tensorIsoR`, `tlIso`, `Cell.eval`) are G4's, in the wave after the landing. No `sorry`.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Basic` and `Braided`: composition diagrammatic, `X ⊗ Y`, `f ⊗ₘ g`, `b_{X,Y} = braid X Y`.
-/

universe w₂ v₂ u₂ w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace

/-! ### The predicate `IsCast` and its closure, in any bicategory -/

section IsCast

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 2-cell `θ : f ⟶ g` is a *cast* when `f = g` and `θ` is `eqToHom` of that equality (Mathlib's `Bicategory.Strict`
pattern for "`θ` is an identity"). -/
def IsCast {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) : Prop := ∃ h : f = g, θ = eqToHom h

/-- A 2-isomorphism is a cast when its `hom` is. -/
abbrev IsCastIso {X Y : B} {f g : X ⟶ Y} (e : f ≅ g) : Prop := IsCast e.hom

/-- Two casts between the same 1-cells are equal (proof irrelevance of the equality). -/
theorem IsCast.ext {X Y : B} {f g : X ⟶ Y} {θ θ' : f ⟶ g} (h : IsCast θ) (h' : IsCast θ') : θ = θ' := by
  obtain ⟨p, rfl⟩ := h; obtain ⟨q, rfl⟩ := h'; rfl

theorem IsCastIso.ext {X Y : B} {f g : X ⟶ Y} {e e' : f ≅ g} (h : IsCastIso e) (h' : IsCastIso e') : e = e' :=
  Iso.ext (IsCast.ext h h')

/-- A cast is `eqToHom` of its equality. -/
theorem IsCast.eq_eqToHom {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} (h : IsCast θ) : θ = eqToHom h.choose := h.choose_spec

theorem IsCast.eq_of {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} (h : IsCast θ) (p : f = g) : θ = eqToHom p := by
  obtain ⟨q, rfl⟩ := h; rfl

theorem IsCastIso.eq_eqToIso {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} (h : IsCastIso e) (p : f = g) : e = eqToIso p :=
  Iso.ext (h.eq_of p)

theorem IsCast.ofEq {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} (p : f = g) (hθ : θ = eqToHom p) : IsCast θ := ⟨p, hθ⟩
theorem IsCastIso.ofEq {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} (p : f = g) (he : e = eqToIso p) : IsCastIso e :=
  ⟨p, by rw [he]; rfl⟩
theorem IsCast.id {X Y : B} (f : X ⟶ Y) : IsCast (𝟙 f) := ⟨rfl, rfl⟩
theorem IsCastIso.refl {X Y : B} (f : X ⟶ Y) : IsCastIso (Iso.refl f) := ⟨rfl, rfl⟩
theorem IsCast.eqToHom {X Y : B} {f g : X ⟶ Y} (p : f = g) : IsCast (eqToHom p) := ⟨p, rfl⟩
theorem IsCastIso.eqToIso {X Y : B} {f g : X ⟶ Y} (p : f = g) : IsCastIso (eqToIso p) := ⟨p, rfl⟩

theorem IsCast.comp {X Y : B} {f g k : X ⟶ Y} {θ : f ⟶ g} {θ' : g ⟶ k} (h : IsCast θ) (h' : IsCast θ') :
    IsCast (θ ≫ θ') := by
  obtain ⟨p, rfl⟩ := h; obtain ⟨q, rfl⟩ := h'; exact ⟨p.trans q, by simp⟩

theorem IsCastIso.trans {X Y : B} {f g k : X ⟶ Y} {e : f ≅ g} {e' : g ≅ k} (h : IsCastIso e) (h' : IsCastIso e') :
    IsCastIso (e ≪≫ e') := IsCast.comp h h'

/-- A cast endo-isomorphism is the identity. -/
theorem IsCastIso.eq_refl {X Y : B} {f : X ⟶ Y} {e : f ≅ f} (h : IsCastIso e) : e = Iso.refl f := by
  obtain ⟨p, hp⟩ := h; exact Iso.ext (by simpa using hp)

theorem IsCastIso.symm {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} (h : IsCastIso e) : IsCastIso e.symm := by
  obtain ⟨p, hp⟩ := h; subst p
  rw [IsCastIso.eq_refl ⟨rfl, hp⟩]; exact ⟨rfl, rfl⟩

/-- The inverse of a cast isomorphism is a cast. -/
theorem IsCastIso.inv {X Y : B} {f g : X ⟶ Y} {e : f ≅ g} (h : IsCastIso e) : IsCast e.inv := h.symm

theorem IsCast.whiskerLeft {X Y Z : B} (u : X ⟶ Y) {f g : Y ⟶ Z} {θ : f ⟶ g} (h : IsCast θ) : IsCast (u ◁ θ) := by
  obtain ⟨p, rfl⟩ := h; subst p; exact ⟨rfl, by simp⟩

theorem IsCast.whiskerRight {X Y Z : B} {f g : X ⟶ Y} {θ : f ⟶ g} (h : IsCast θ) (u : Y ⟶ Z) : IsCast (θ ▷ u) := by
  obtain ⟨p, rfl⟩ := h; subst p; exact ⟨rfl, by simp⟩

theorem IsCastIso.whiskerLeftIso {X Y Z : B} (u : X ⟶ Y) {f g : Y ⟶ Z} {e : f ≅ g} (h : IsCastIso e) :
    IsCastIso (whiskerLeftIso u e) := IsCast.whiskerLeft u h

theorem IsCastIso.whiskerRightIso {X Y Z : B} {f g : X ⟶ Y} {e : f ≅ g} (h : IsCastIso e) (u : Y ⟶ Z) :
    IsCastIso (whiskerRightIso e u) := IsCast.whiskerRight h u

/-- A pseudofunctor applied to a cast 2-cell is a cast (`F.map₂_id`). -/
theorem IsCast.map₂ {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : CategoryTheory.Pseudofunctor B C) {X Y : B}
    {f g : X ⟶ Y} {θ : f ⟶ g} (h : IsCast θ) : IsCast (F.map₂ θ) := by
  obtain ⟨p, rfl⟩ := h; subst p; exact ⟨rfl, by simp⟩

theorem IsCastIso.map₂Iso {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : CategoryTheory.Pseudofunctor B C) {X Y : B}
    {f g : X ⟶ Y} {e : f ≅ g} (h : IsCastIso e) : IsCastIso (F.map₂Iso e) := IsCast.map₂ F h

/-- `⊗≫` of two casts is a cast when the inserted coherence isomorphism `⊗𝟙` is (it is, for every instance
Mathlib builds from `α_`, `λ_`, `ρ_` and whiskerings, by the lemmas above; the hypothesis `hc` is discharged case
by case). -/
theorem IsCast.bicategoricalComp {X Y : B} {f g k l : X ⟶ Y} [BicategoricalCoherence g k] {θ : f ⟶ g} {θ' : k ⟶ l}
    (h : IsCast θ) (hc : IsCastIso (⊗𝟙 : g ≅ k)) (h' : IsCast θ') : IsCast (θ ⊗≫ θ') :=
  IsCast.comp h (IsCast.comp hc h')

theorem IsCastIso.bicategoricalIsoComp {X Y : B} {f g k l : X ⟶ Y} [BicategoricalCoherence g k] {e : f ≅ g}
    {e' : k ≅ l} (h : IsCastIso e) (hc : IsCastIso (⊗𝟙 : g ≅ k)) (h' : IsCastIso e') : IsCastIso (e ≪⊗≫ e') :=
  IsCast.comp h (IsCast.comp hc h')

/-- The coherence isomorphisms Mathlib's instances build are casts in a strict 2-category: the base cases. -/
theorem IsCastIso.coherence_refl {X Y : B} (f : X ⟶ Y) : IsCastIso (⊗𝟙 : f ≅ f) := IsCastIso.refl f

theorem IsCastIso.coherence_whiskerLeft {X Y Z : B} (f : X ⟶ Y) {g k : Y ⟶ Z} [BicategoricalCoherence g k]
    (hc : IsCastIso (⊗𝟙 : g ≅ k)) : IsCastIso (⊗𝟙 : f ≫ g ≅ f ≫ k) := IsCastIso.whiskerLeftIso f hc

theorem IsCastIso.coherence_whiskerRight {X Y Z : B} {f g : X ⟶ Y} (k : Y ⟶ Z) [BicategoricalCoherence f g]
    (hc : IsCastIso (⊗𝟙 : f ≅ g)) : IsCastIso (⊗𝟙 : f ≫ k ≅ g ≫ k) := IsCastIso.whiskerRightIso hc k

section Strict

variable [Bicategory.Strict B]

theorem IsCastIso.leftUnitor {X Y : B} (f : X ⟶ Y) : IsCastIso (λ_ f) :=
  IsCastIso.ofEq _ (Bicategory.Strict.leftUnitor_eqToIso f)

theorem IsCastIso.rightUnitor {X Y : B} (f : X ⟶ Y) : IsCastIso (ρ_ f) :=
  IsCastIso.ofEq _ (Bicategory.Strict.rightUnitor_eqToIso f)

theorem IsCastIso.associator {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W) : IsCastIso (α_ f g k) :=
  IsCastIso.ofEq _ (Bicategory.Strict.associator_eqToIso f g k)

/-! #### The variations of a cell along adjoint equivalences preserve casts (`varSrcFirst`, ..., `fullMate`) -/

theorem isCast_varSrcFirst {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} {ε : e' ≫ e ≅ 𝟙 Y} {F' : Y ⟶ W} {G : X ⟶ W}
    {θ : e ≫ F' ≅ G} (hε : IsCastIso ε) (hθ : IsCastIso θ) : IsCastIso (varSrcFirst ε θ) :=
  (IsCastIso.leftUnitor _).symm.trans ((hε.symm.whiskerRightIso _).trans
    ((IsCastIso.associator _ _ _).trans (IsCastIso.whiskerLeftIso _ hθ)))
theorem isCast_varTgtFirst {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} {ε : e' ≫ e ≅ 𝟙 Y} {F : X ⟶ W} {G' : Y ⟶ W}
    {θ : F ≅ e ≫ G'} (hε : IsCastIso ε) (hθ : IsCastIso θ) : IsCastIso (varTgtFirst ε θ) :=
  (IsCastIso.whiskerLeftIso _ hθ).trans ((IsCastIso.associator _ _ _).symm.trans
    ((hε.whiskerRightIso _).trans (IsCastIso.leftUnitor _)))
theorem isCast_varSrcLast {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} {η : 𝟙 X ≅ e ≫ e'} {F' : W ⟶ X} {G : W ⟶ Y}
    {θ : F' ≫ e ≅ G} (hη : IsCastIso η) (hθ : IsCastIso θ) : IsCastIso (varSrcLast η θ) :=
  (IsCastIso.rightUnitor _).symm.trans ((IsCastIso.whiskerLeftIso _ hη).trans
    ((IsCastIso.associator _ _ _).symm.trans (hθ.whiskerRightIso _)))
theorem isCast_varTgtLast {X Y W : B} {e : X ⟶ Y} {e' : Y ⟶ X} {η : 𝟙 X ≅ e ≫ e'} {F : W ⟶ Y} {G' : W ⟶ X}
    {θ : F ≅ G' ≫ e} (hη : IsCastIso η) (hθ : IsCastIso θ) : IsCastIso (varTgtLast η θ) :=
  (hθ.whiskerRightIso _).trans ((IsCastIso.associator _ _ _).trans
    ((IsCastIso.whiskerLeftIso _ hη.symm).trans (IsCastIso.rightUnitor _)))
theorem isCast_fullMate {X Y : B} {F G : X ⟶ Y} {F' G' : Y ⟶ X} {εF : F' ≫ F ≅ 𝟙 Y} {ηG : 𝟙 X ≅ G ≫ G'} {Γ : F ≅ G}
    (hε : IsCastIso εF) (hη : IsCastIso ηG) (hΓ : IsCastIso Γ) : IsCastIso (fullMate εF ηG Γ) :=
  (IsCastIso.rightUnitor _).symm.trans ((IsCastIso.whiskerLeftIso _ hη).trans
    ((IsCastIso.associator _ _ _).symm.trans (((IsCastIso.whiskerLeftIso _ hΓ.symm).whiskerRightIso _).trans
      ((hε.whiskerRightIso _).trans (IsCastIso.leftUnitor _)))))


/-! #### Composite units and counits -/

theorem isCast_compUnit₂ {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} {η₁ : 𝟙 a ≅ s₁ ≫ t₁}
    {η₂ : 𝟙 b ≅ s₂ ≫ t₂} (h₁ : IsCastIso η₁) (h₂ : IsCastIso η₂) : IsCastIso (compUnit₂ η₁ η₂) :=
  h₁.trans ((IsCastIso.whiskerLeftIso _ ((IsCastIso.leftUnitor _).symm.trans
    ((h₂.whiskerRightIso _).trans (IsCastIso.associator _ _ _)))).trans (IsCastIso.associator _ _ _).symm)
theorem isCast_compCounit₂ {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} {ε₁ : t₁ ≫ s₁ ≅ 𝟙 b}
    {ε₂ : t₂ ≫ s₂ ≅ 𝟙 c} (h₁ : IsCastIso ε₁) (h₂ : IsCastIso ε₂) : IsCastIso (compCounit₂ ε₁ ε₂) :=
  (IsCastIso.associator _ _ _).trans ((IsCastIso.whiskerLeftIso _ ((IsCastIso.associator _ _ _).symm.trans
    ((h₁.whiskerRightIso _).trans (IsCastIso.leftUnitor _)))).trans h₂)


end Strict

end IsCast

/-! ### Every monoidal bicategory of the project is a Gray monoid -/

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

open MonoidalBicategory

/-- Every monoidal bicategory of this library is a Gray monoid (`def_gray_monoid`): the quasistrict fields of
`Cattrace.MonoidalBicategory` are those of `IsGrayMonoid`, field for field (Schommer-Pries's cubical condition in full
specializes to Gray.lean's GM0 at `f' := U_Z`, `g := U_Z`). **A theorem, not an instance** (`coord/changes/quasistrict.md`
§5.3): activate it with `open scoped Cattrace.Quasistrict` or
`attribute [local instance] Cattrace.MonoidalBicategory.isGrayMonoid`. -/
theorem MonoidalBicategory.isGrayMonoid : IsGrayMonoid B where
  strict := MonoidalBicategory.strict
  tensor_map_id := MonoidalBicategory.tensor_map_id
  tensor_mapId_eqToIso := MonoidalBicategory.tensor_mapId_eqToIso
  tensorHom_id_comp f f' Z := MonoidalBicategory.tensorHom_cubical_snd f f' (𝟙 Z)
  tensor_mapComp_id_right f f' Z := MonoidalBicategory.tensor_mapComp_cubical_snd f f' (𝟙 Z)
  tensorHom_comp_id := fun Z {_ _ _} g g' => MonoidalBicategory.tensorHom_cubical_fst (𝟙 Z) g g'
  tensor_mapComp_id_left := fun Z {_ _ _} g g' => MonoidalBicategory.tensor_mapComp_cubical_fst (𝟙 Z) g g'
  assocSource_eq := MonoidalBicategory.assocSource_eq
  leftUnitSource_eq := MonoidalBicategory.leftUnitSource_eq
  rightUnitSource_eq := MonoidalBicategory.rightUnitSource_eq
  assocEquiv_eq := MonoidalBicategory.assocEquiv_eq
  lunitEquiv_eq := MonoidalBicategory.lunitEquiv_eq
  runitEquiv_eq := MonoidalBicategory.runitEquiv_eq
  pentagonator_eqToIso := MonoidalBicategory.pentagonator_exists_eqToIso
  leftTwoUnitor_eqToIso := MonoidalBicategory.leftTwoUnitor_exists_eqToIso
  middleTwoUnitor_eqToIso := MonoidalBicategory.middleTwoUnitor_exists_eqToIso
  rightTwoUnitor_eqToIso := MonoidalBicategory.rightTwoUnitor_exists_eqToIso

namespace MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! #### The cubical condition in its 1-cell forms (Schommer-Pries, Definition 2.26 (3); Pstrągowski's "first the maps
on the left", line 207) -/

/-- `(g ⊗ g') ⊙ (U_{X'} ⊗ f') = g ⊗ (g' ⊙ f')`. -/
theorem tensorHom_comp_id_tensorHom {X X' Y Y' Y'' : B} (g : X ⟶ X') (g' : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    (g ⊗ₘ g') ≫ (𝟙 X' ⊗ₘ f') = g ⊗ₘ (g' ≫ f') := by
  rw [← MonoidalBicategory.tensorHom_cubical_fst]
  exact congrArg (tensorFun B).map (Prod.hom_ext (Bicategory.Strict.comp_id g) rfl)

/-- `(g ⊗ U_Y) ⊙ (f ⊗ f') = (g ⊙ f) ⊗ f'`. -/
theorem tensorHom_id_comp_tensorHom {X X' X'' Y Y' : B} (g : X ⟶ X') (f : X' ⟶ X'') (f' : Y ⟶ Y') :
    (g ⊗ₘ 𝟙 Y) ≫ (f ⊗ₘ f') = (g ≫ f) ⊗ₘ f' := by
  rw [← MonoidalBicategory.tensorHom_cubical_snd]
  exact congrArg (tensorFun B).map (Prod.hom_ext rfl (Bicategory.Strict.id_comp f'))

/-- "First the maps on the left": `h ⊗ k = (h ⊗ U_Y) ⊙ (U_{X'} ⊗ k)` in a quasistrict monoidal bicategory. -/
theorem tensorHom_eq_comp {X X' Y Y' : B} (h : X ⟶ X') (k : Y ⟶ Y') : h ⊗ₘ k = (h ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k) := by
  rw [tensorHom_id_comp_tensorHom, Bicategory.Strict.comp_id]

/-- `⊗` applied to a pair of casts is a cast (any monoidal bicategory whose tensor is strictly unitary). The hom-categories
of the pair are written explicitly, for the same reason as in `IsCastIso.tensor_map₂_prod`. -/
theorem tensor_map₂_eqToHom_eqToHom {X X' Y Y' : B} {a a' : X ⟶ X'} (p : a = a') {k k' : Y ⟶ Y'} (q : k = k') :
    (tensorFun B).map₂ (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k) (g := a' ×ₘ k')
        (Prod.mkHom (C := X ⟶ X') (D := Y ⟶ Y') (eqToHom p) (eqToHom q)) =
      eqToHom (congrArg (tensorFun B).map (show a ×ₘ k = a' ×ₘ k' by rw [p, q])) := by
  subst p; subst q
  change (tensorFun B).map₂ (𝟙 (a ×ₘ k)) = _
  rw [(tensorFun B).map₂_id]; rfl

/-! #### The trivialized monoidal cells, one block each: the named 1-cell equation (Gray.lean's), `isCast_<cell>`, and the
closed `hom`/`inv` rewrite rules -/

theorem isCast_assocUnit (X Y Z : B) : IsCastIso (assocUnit X Y Z) :=
  ⟨(assoc_comp_assocInv X Y Z).symm, assocEquiv_unitApp_hom X Y Z _⟩
theorem assocUnit_hom_eqToHom (X Y Z : B) : (assocUnit X Y Z).hom = eqToHom (assoc_comp_assocInv X Y Z).symm :=
  assocEquiv_unitApp_hom X Y Z _
theorem assocUnit_inv_eqToHom (X Y Z : B) : (assocUnit X Y Z).inv = eqToHom (assoc_comp_assocInv X Y Z) :=
  (isCast_assocUnit X Y Z).inv.eq_of _

theorem isCast_assocCounit (X Y Z : B) : IsCastIso (assocCounit X Y Z) :=
  ⟨assocInv_comp_assoc X Y Z, assocEquiv_counitApp_hom X Y Z _⟩
theorem assocCounit_hom_eqToHom (X Y Z : B) : (assocCounit X Y Z).hom = eqToHom (assocInv_comp_assoc X Y Z) :=
  assocEquiv_counitApp_hom X Y Z _
theorem assocCounit_inv_eqToHom (X Y Z : B) : (assocCounit X Y Z).inv = eqToHom (assocInv_comp_assoc X Y Z).symm :=
  (isCast_assocCounit X Y Z).inv.eq_of _

theorem isCast_lunitEquiv_unit (X : B) : IsCastIso ((lunitEquiv B).unitApp X) :=
  ⟨(lunit_comp_lunitInv X).symm, lunitEquiv_unitApp_hom X _⟩
theorem lunitEquiv_unitApp_hom_eqToHom (X : B) :
    ((lunitEquiv B).unitApp X).hom = eqToHom (lunit_comp_lunitInv X).symm := lunitEquiv_unitApp_hom X _
theorem isCast_lunitEquiv_counit (X : B) : IsCastIso ((lunitEquiv B).counitApp X) :=
  ⟨lunitInv_comp_lunit X, lunitEquiv_counitApp_hom X _⟩
theorem lunitEquiv_counitApp_hom_eqToHom (X : B) :
    ((lunitEquiv B).counitApp X).hom = eqToHom (lunitInv_comp_lunit X) := lunitEquiv_counitApp_hom X _
theorem isCast_runitEquiv_unit (X : B) : IsCastIso ((runitEquiv B).unitApp X) :=
  ⟨(runit_comp_runitInv X).symm, runitEquiv_unitApp_hom X _⟩
theorem runitEquiv_unitApp_hom_eqToHom (X : B) :
    ((runitEquiv B).unitApp X).hom = eqToHom (runit_comp_runitInv X).symm := runitEquiv_unitApp_hom X _
theorem isCast_runitEquiv_counit (X : B) : IsCastIso ((runitEquiv B).counitApp X) :=
  ⟨runitInv_comp_runit X, runitEquiv_counitApp_hom X _⟩
theorem runitEquiv_counitApp_hom_eqToHom (X : B) :
    ((runitEquiv B).counitApp X).hom = eqToHom (runitInv_comp_runit X) := runitEquiv_counitApp_hom X _

/-- The naturality 2-cells of `a` are casts, at any 1-cells. -/
theorem isCast_assocNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') : IsCastIso (assocNat f g h) :=
  ⟨tensorHom_assoc_comp_assoc f g h, assocNat_hom f g h _⟩
theorem assocNat_hom_eqToHom {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocNat f g h).hom = eqToHom (tensorHom_assoc_comp_assoc f g h) := assocNat_hom f g h _

/-- The underlying equation of the naturality of `a^•`. -/
theorem tensorHom_assoc_comp_assocInv {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z' = assocInv X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
  simp [tensorHom_assoc]

/-- The naturality 2-cells of `a^•` are casts, at any 1-cells. -/
theorem isCast_assocInvNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    IsCastIso (assocInvNat f g h) := by
  unfold assocInvNat assocInv
  rw [IsGrayMonoid.assocEquiv_eq]
  exact ⟨_, Pseudofunctor.AdjEquiv.castId_inv_naturality_hom _ _⟩
theorem assocInvNat_hom_eqToHom {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocInvNat f g h).hom = eqToHom (tensorHom_assoc_comp_assocInv f g h) := (isCast_assocInvNat f g h).eq_of _

theorem isCast_lunitNat {X X' : B} (f : X ⟶ X') : IsCastIso (lunitNat f) := ⟨id_tensorHom_comp_lunit f, lunitNat_hom f _⟩
theorem lunitNat_hom_eqToHom {X X' : B} (f : X ⟶ X') : (lunitNat f).hom = eqToHom (id_tensorHom_comp_lunit f) :=
  lunitNat_hom f _
theorem isCast_runitNat {X X' : B} (f : X ⟶ X') : IsCastIso (runitNat f) := ⟨tensorHom_id_comp_runit f, runitNat_hom f _⟩
theorem runitNat_hom_eqToHom {X X' : B} (f : X ⟶ X') : (runitNat f).hom = eqToHom (tensorHom_id_comp_runit f) :=
  runitNat_hom f _

/-- The unit constraint `ι` of `⊗` is a cast. -/
theorem isCast_mapId (P : B × B) : IsCastIso ((tensorFun B).mapId P) :=
  IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapId_eqToIso P)
theorem mapId_hom_eqToHom (P : B × B) : ((tensorFun B).mapId P).hom = eqToHom (MonoidalBicategory.tensor_map_id P) := by
  rw [MonoidalBicategory.tensor_mapId_eqToIso]; rfl
theorem mapId_inv_eqToHom (P : B × B) :
    ((tensorFun B).mapId P).inv = eqToHom (MonoidalBicategory.tensor_map_id P).symm := by
  rw [MonoidalBicategory.tensor_mapId_eqToIso]; rfl

theorem isCast_pentagonator (X Y Z W : B) : IsCastIso (pentagonator X Y Z W) :=
  IsCastIso.ofEq _ (pentagonator_eqToIso X Y Z W)
theorem pentagonator_hom_eqToHom (X Y Z W : B) : (pentagonator X Y Z W).hom = eqToHom (pentSrc_eq_pentTgt X Y Z W) := by
  rw [pentagonator_eqToIso]; rfl
theorem pentagonator_inv_eqToHom (X Y Z W : B) :
    (pentagonator X Y Z W).inv = eqToHom (pentSrc_eq_pentTgt X Y Z W).symm := by
  rw [pentagonator_eqToIso]; rfl
theorem isCast_leftTwoUnitor (X Y : B) : IsCastIso (leftTwoUnitor X Y) := IsCastIso.ofEq _ (leftTwoUnitor_eqToIso X Y)
theorem leftTwoUnitor_hom_eqToHom (X Y : B) :
    (leftTwoUnitor X Y).hom = eqToHom (leftTwoUnitorSrc_eq_leftTwoUnitorTgt X Y) := by rw [leftTwoUnitor_eqToIso]; rfl
theorem leftTwoUnitor_inv_eqToHom (X Y : B) :
    (leftTwoUnitor X Y).inv = eqToHom (leftTwoUnitorSrc_eq_leftTwoUnitorTgt X Y).symm := by
  rw [leftTwoUnitor_eqToIso]; rfl
theorem isCast_middleTwoUnitor (X Y : B) : IsCastIso (middleTwoUnitor X Y) :=
  IsCastIso.ofEq _ (middleTwoUnitor_eqToIso X Y)
theorem middleTwoUnitor_hom_eqToHom (X Y : B) :
    (middleTwoUnitor X Y).hom = eqToHom (middleTwoUnitorSrc_eq_middleTwoUnitorTgt X Y) := by
  rw [middleTwoUnitor_eqToIso]; rfl
theorem middleTwoUnitor_inv_eqToHom (X Y : B) :
    (middleTwoUnitor X Y).inv = eqToHom (middleTwoUnitorSrc_eq_middleTwoUnitorTgt X Y).symm := by
  rw [middleTwoUnitor_eqToIso]; rfl
theorem isCast_rightTwoUnitor (X Y : B) : IsCastIso (rightTwoUnitor X Y) :=
  IsCastIso.ofEq _ (rightTwoUnitor_eqToIso X Y)
theorem rightTwoUnitor_hom_eqToHom (X Y : B) :
    (rightTwoUnitor X Y).hom = eqToHom (rightTwoUnitorSrc_eq_rightTwoUnitorTgt X Y) := by
  rw [rightTwoUnitor_eqToIso]; rfl
theorem rightTwoUnitor_inv_eqToHom (X Y : B) :
    (rightTwoUnitor X Y).inv = eqToHom (rightTwoUnitorSrc_eq_rightTwoUnitorTgt X Y).symm := by
  rw [rightTwoUnitor_eqToIso]; rfl

/-- `⊗` applied to a pair of cast 2-cells is a cast (the `hom` of `(tensorFun B).map₂Iso (Iso.prod e e')`). The
hom-categories of `Iso.prod` are written `X ⟶ X'`, `Y ⟶ Y'` explicitly: elaborated from the pair `(X, Y)` alone they come out
as `(X, Y).1 ⟶ (X', Y').1`, a form `simp` never retrieves against a goal, whose projections it reduces (G4's finding,
2026-10-30). Its full name is `Cattrace.MonoidalBicategory.IsCastIso.tensor_map₂_prod` (declared in this namespace). -/
theorem IsCastIso.tensor_map₂_prod {X X' Y Y' : B} {a a' : X ⟶ X'} {e : a ≅ a'} {k k' : Y ⟶ Y'} {e' : k ≅ k'}
    (h : IsCastIso e) (h' : IsCastIso e') :
    IsCastIso ((tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (f := a ×ₘ k) (g := a' ×ₘ k')
      (Iso.prod (C := X ⟶ X') (D := Y ⟶ Y') e e')) := by
  obtain ⟨p, hp⟩ := h; obtain ⟨q, hq⟩ := h'
  rw [IsCastIso.eq_eqToIso ⟨p, hp⟩ p, IsCastIso.eq_eqToIso ⟨q, hq⟩ q]
  exact ⟨_, tensor_map₂_eqToHom_eqToHom p q⟩

/-- The tensorator whiskered on the left by a 0-cell (`tensorLeftComp`) is a cast. -/
theorem isCast_tensorLeftComp (X : B) {Y Z W : B} (s₁ : Y ⟶ Z) (s₂ : Z ⟶ W) : IsCastIso (tensorLeftComp X s₁ s₂) := by
  unfold tensorLeftComp
  refine IsCastIso.trans (IsCastIso.symm (IsCastIso.ofEq _ (IsGrayMonoid.tensor_mapComp_id_left X s₁ s₂))) ?_
  exact IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor _) (IsCastIso.refl _)

theorem isCast_tensorRightComp {X Y Z : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (W : B) : IsCastIso (tensorRightComp s₁ s₂ W) := by
  unfold tensorRightComp
  refine IsCastIso.trans (IsCastIso.symm (IsCastIso.ofEq _ (IsGrayMonoid.tensor_mapComp_id_right s₁ s₂ W))) ?_
  exact IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (IsCastIso.leftUnitor _)

theorem isCast_tensorLeftComp₃ (X : B) {Y Z W V : B} (s₁ : Y ⟶ Z) (s₂ : Z ⟶ W) (s₃ : W ⟶ V) :
    IsCastIso (tensorLeftComp₃ X s₁ s₂ s₃) :=
  IsCastIso.trans (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftComp X s₂ s₃)) (isCast_tensorLeftComp X s₁ _)

theorem isCast_tensorRightComp₃ {X Y Z W : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ W) (V : B) :
    IsCastIso (tensorRightComp₃ s₁ s₂ s₃ V) :=
  IsCastIso.trans (IsCastIso.whiskerLeftIso _ (isCast_tensorRightComp s₂ s₃ V)) (isCast_tensorRightComp s₁ _ V)

/-- The unit constraints `tensorIdLeft`, `tensorIdRight` of `⊗` are casts. -/
theorem isCast_tensorIdLeft (X Y : B) {Z W : B} (s : Z ⟶ W) : IsCastIso (tensorIdLeft X Y s) := by
  unfold tensorIdLeft
  rw [MonoidalBicategory.tensor_mapId_eqToIso]
  exact IsCastIso.tensor_map₂_prod (IsCastIso.eqToIso _) (IsCastIso.refl s)

theorem isCast_tensorIdRight {Z W : B} (s : Z ⟶ W) (X Y : B) : IsCastIso (tensorIdRight s X Y) := by
  unfold tensorIdRight
  rw [MonoidalBicategory.tensor_mapId_eqToIso]
  exact IsCastIso.tensor_map₂_prod (IsCastIso.refl s) (IsCastIso.eqToIso _)

/-- The underlying 1-cell equation of `interchanger (𝟙 X) k`. -/
theorem id_tensorHom_id_comp_id_tensorHom {Y Y' : B} (X : B) (k : Y ⟶ Y') :
    (𝟙 X ⊗ₘ 𝟙 Y) ≫ (𝟙 X ⊗ₘ k) = (𝟙 X ⊗ₘ k) ≫ (𝟙 X ⊗ₘ 𝟙 Y') := by
  rw [id_tensorHom_id, id_tensorHom_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

theorem tensorHom_id_comp_id_tensorHom_id {X X' : B} (f : X ⟶ X') (Y : B) :
    (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ 𝟙 Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ (f ⊗ₘ 𝟙 Y) := by
  rw [id_tensorHom_id, id_tensorHom_id, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]

/-- (GM3 of Gray.lean) The interchanger at an identity is a cast. -/
theorem isCast_interchanger_id_fst {Y Y' : B} (X : B) (k : Y ⟶ Y') : IsCastIso (interchanger (𝟙 X) k) :=
  ⟨_, interchanger_id_left_hom X k (id_tensorHom_id_comp_id_tensorHom X k)⟩
theorem isCast_interchanger_id_snd {X X' : B} (f : X ⟶ X') (Y : B) : IsCastIso (interchanger f (𝟙 Y)) :=
  ⟨_, interchanger_id_right_hom f Y (tensorHom_id_comp_id_tensorHom_id f Y)⟩

/-- The interchanger at a cast 1-cell is a cast. -/
theorem isCast_interchanger_eqToHom_fst {X X' Y Y' : B} (p : X = X') (k : Y ⟶ Y') :
    IsCastIso (interchanger (eqToHom p) k) := by
  subst p; exact isCast_interchanger_id_fst X k
theorem isCast_interchanger_eqToHom_snd {X X' Y Y' : B} (f : X ⟶ X') (q : Y = Y') :
    IsCastIso (interchanger f (eqToHom q)) := by
  subst q; exact isCast_interchanger_id_snd f Y

theorem isCast_whiskerLeftEquivUnit (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} {η : 𝟙 Y ≅ s ≫ s'} (h : IsCastIso η) :
    IsCastIso (whiskerLeftEquivUnit X η) :=
  (isCast_mapId _).symm.trans ((IsCastIso.tensor_map₂_prod (IsCastIso.refl _) h).trans (isCast_tensorLeftComp X s s').symm)
theorem isCast_whiskerLeftEquivCounit (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} {ε : s' ≫ s ≅ 𝟙 Z} (h : IsCastIso ε) :
    IsCastIso (whiskerLeftEquivCounit X ε) :=
  (isCast_tensorLeftComp X s' s).trans ((IsCastIso.tensor_map₂_prod (IsCastIso.refl _) h).trans (isCast_mapId _))
theorem isCast_whiskerRightEquivUnit {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} {η : 𝟙 Y ≅ s ≫ s'} (h : IsCastIso η) (W : B) :
    IsCastIso (whiskerRightEquivUnit η W) :=
  (isCast_mapId _).symm.trans ((IsCastIso.tensor_map₂_prod h (IsCastIso.refl _)).trans (isCast_tensorRightComp s s' W).symm)
theorem isCast_whiskerRightEquivCounit {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} {ε : s' ≫ s ≅ 𝟙 Z} (h : IsCastIso ε) (W : B) :
    IsCastIso (whiskerRightEquivCounit ε W) :=
  (isCast_tensorRightComp s' s W).trans ((IsCastIso.tensor_map₂_prod h (IsCastIso.refl _)).trans (isCast_mapId _))

/-- The pentagonator's reversal `π^•` and variations `π_1`-`π_4` are casts. -/
theorem isCast_pentRev (X Y Z W : B) : IsCastIso (pentRev X Y Z W) :=
  (IsCastIso.associator _ _ _).symm.trans (isCast_fullMate
    (isCast_compCounit₂ (isCast_whiskerRightEquivCounit (isCast_assocCounit _ _ _) _)
      (isCast_compCounit₂ (isCast_assocCounit _ _ _) (isCast_whiskerLeftEquivCounit _ (isCast_assocCounit _ _ _))))
    (isCast_compUnit₂ (isCast_assocUnit _ _ _) (isCast_assocUnit _ _ _)) (isCast_pentagonator X Y Z W))

end MonoidalBicategory

end Monoidal

/-! ### The braided cells: `R`, `S`, the braiding and its adjunction data at the unit, `b_{(f,g)}` at an identity or a
cast, the tensorator, `interchanger` and `blockInterchange` at a braiding -/

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace BraidedMonoidalBicategory

/- The fields of `BraidedMonoidalBicategoryHexStruct`, re-exported here so that `open BraidedMonoidalBicategory` reaches
them: `hexR_src_eq_tgt`, `hexS_src_eq_tgt`, `braid_unit_fst`, `braid_unit_snd`, `braidInv_unit_fst`, `braidInv_unit_snd`,
`braid_natural_id_fst`, `braid_natural_id_snd`, `tensorHom_braid_fst`, `tensorHom_braid_snd`. -/
export BraidedMonoidalBicategoryHexStruct (hexR_src_eq_tgt hexS_src_eq_tgt braid_unit_fst braid_unit_snd
  braidInv_unit_fst braidInv_unit_snd braid_natural_id_fst braid_natural_id_snd tensorHom_braid_fst tensorHom_braid_snd)

/-! #### `R` and `S` -/

theorem hexR_eqToIso (X Y Z : B) : hexR X Y Z = eqToIso (hexR_src_eq_tgt X Y Z) :=
  BraidedMonoidalBicategoryHexStruct.hexagonR_eqToIso X Y Z
theorem isCast_hexR (X Y Z : B) : IsCastIso (hexR X Y Z) := IsCastIso.ofEq _ (hexR_eqToIso X Y Z)
theorem hexR_hom_eqToHom (X Y Z : B) : (hexR X Y Z).hom = eqToHom (hexR_src_eq_tgt X Y Z) := by rw [hexR_eqToIso]; rfl
theorem hexR_inv_eqToHom (X Y Z : B) : (hexR X Y Z).inv = eqToHom (hexR_src_eq_tgt X Y Z).symm := by
  rw [hexR_eqToIso]; rfl

theorem hexS_eqToIso (X Y Z : B) : hexS X Y Z = eqToIso (hexS_src_eq_tgt X Y Z) :=
  BraidedMonoidalBicategoryHexStruct.hexagonS_eqToIso X Y Z
theorem isCast_hexS (X Y Z : B) : IsCastIso (hexS X Y Z) := IsCastIso.ofEq _ (hexS_eqToIso X Y Z)
theorem hexS_hom_eqToHom (X Y Z : B) : (hexS X Y Z).hom = eqToHom (hexS_src_eq_tgt X Y Z) := by rw [hexS_eqToIso]; rfl
theorem hexS_inv_eqToHom (X Y Z : B) : (hexS X Y Z).inv = eqToHom (hexS_src_eq_tgt X Y Z).symm := by
  rw [hexS_eqToIso]; rfl

/-! #### The braiding and its adjunction data at the unit -/

/-- `b_{I,I}` is the identity 1-cell of `I`. -/
theorem braid_unit_unit : braid (unitObj B) (unitObj B) = 𝟙 (unitObj B ⊗ unitObj B) := by
  rw [braid_unit_fst]; rfl

/-- `b_{I,X} ⊙ b^•_{I,X} = U` as 1-cells. -/
theorem braid_unit_comp_braidInv_unit_fst (X : B) :
    braid (unitObj B) X ≫ braidInv (unitObj B) X = 𝟙 (unitObj B ⊗ X) := by
  rw [braid_unit_fst, braidInv_unit_fst, eqToHom_trans, eqToHom_refl]
theorem braid_unit_comp_braidInv_unit_snd (X : B) :
    braid X (unitObj B) ≫ braidInv X (unitObj B) = 𝟙 (X ⊗ unitObj B) := by
  rw [braid_unit_snd, braidInv_unit_snd, eqToHom_trans, eqToHom_refl]
theorem braidInv_unit_comp_braid_unit_fst (X : B) :
    braidInv (unitObj B) X ≫ braid (unitObj B) X = 𝟙 (X ⊗ unitObj B) := by
  rw [braid_unit_fst, braidInv_unit_fst, eqToHom_trans, eqToHom_refl]
theorem braidInv_unit_comp_braid_unit_snd (X : B) :
    braidInv X (unitObj B) ≫ braid X (unitObj B) = 𝟙 (unitObj B ⊗ X) := by
  rw [braid_unit_snd, braidInv_unit_snd, eqToHom_trans, eqToHom_refl]

/-- `η^b_{I,X}` is the cast (the field with its canonical equation). -/
theorem braidUnit_unit_fst_hom_eqToHom (X : B) :
    (braidUnit (unitObj B) X).hom = eqToHom (braid_unit_comp_braidInv_unit_fst X).symm :=
  BraidedMonoidalBicategoryHexStruct.braidUnit_unit_fst_hom X _
theorem isCast_braidUnit_unit_fst (X : B) : IsCastIso (braidUnit (unitObj B) X) := ⟨_, braidUnit_unit_fst_hom_eqToHom X⟩
theorem braidUnit_unit_snd_hom_eqToHom (X : B) :
    (braidUnit X (unitObj B)).hom = eqToHom (braid_unit_comp_braidInv_unit_snd X).symm :=
  BraidedMonoidalBicategoryHexStruct.braidUnit_unit_snd_hom X _
theorem isCast_braidUnit_unit_snd (X : B) : IsCastIso (braidUnit X (unitObj B)) := ⟨_, braidUnit_unit_snd_hom_eqToHom X⟩
theorem braidCounit_unit_fst_hom_eqToHom (X : B) :
    (braidCounit (unitObj B) X).hom = eqToHom (braidInv_unit_comp_braid_unit_fst X) :=
  BraidedMonoidalBicategoryHexStruct.braidCounit_unit_fst_hom X _
theorem isCast_braidCounit_unit_fst (X : B) : IsCastIso (braidCounit (unitObj B) X) :=
  ⟨_, braidCounit_unit_fst_hom_eqToHom X⟩
theorem braidCounit_unit_snd_hom_eqToHom (X : B) :
    (braidCounit X (unitObj B)).hom = eqToHom (braidInv_unit_comp_braid_unit_snd X) :=
  BraidedMonoidalBicategoryHexStruct.braidCounit_unit_snd_hom X _
theorem isCast_braidCounit_unit_snd (X : B) : IsCastIso (braidCounit X (unitObj B)) :=
  ⟨_, braidCounit_unit_snd_hom_eqToHom X⟩

/-! #### `b_{(f,g)}` at an identity or at a cast (Schommer-Pries (QS.2)) -/

theorem braidNat_id_fst_eqToIso {X Y Y' : B} (g : Y ⟶ Y') : braidNat (𝟙 X) g = eqToIso (braid_natural_id_fst g) :=
  BraidedMonoidalBicategoryHexStruct.braidNat_id_fst g
theorem isCast_braidNat_id_fst {X Y Y' : B} (g : Y ⟶ Y') : IsCastIso (braidNat (𝟙 X) g) :=
  IsCastIso.ofEq _ (braidNat_id_fst_eqToIso g)
theorem braidNat_id_fst_hom_eqToHom {X Y Y' : B} (g : Y ⟶ Y') :
    (braidNat (𝟙 X) g).hom = eqToHom (braid_natural_id_fst g) := by rw [braidNat_id_fst_eqToIso]; rfl
theorem braidNat_id_fst_inv_eqToHom {X Y Y' : B} (g : Y ⟶ Y') :
    (braidNat (𝟙 X) g).inv = eqToHom (braid_natural_id_fst g).symm := by rw [braidNat_id_fst_eqToIso]; rfl

theorem braidNat_id_snd_eqToIso {X X' Y : B} (f : X ⟶ X') : braidNat f (𝟙 Y) = eqToIso (braid_natural_id_snd f) :=
  BraidedMonoidalBicategoryHexStruct.braidNat_id_snd f
theorem isCast_braidNat_id_snd {X X' Y : B} (f : X ⟶ X') : IsCastIso (braidNat f (𝟙 Y)) :=
  IsCastIso.ofEq _ (braidNat_id_snd_eqToIso f)
theorem braidNat_id_snd_hom_eqToHom {X X' Y : B} (f : X ⟶ X') :
    (braidNat f (𝟙 Y)).hom = eqToHom (braid_natural_id_snd f) := by rw [braidNat_id_snd_eqToIso]; rfl
theorem braidNat_id_snd_inv_eqToHom {X X' Y : B} (f : X ⟶ X') :
    (braidNat f (𝟙 Y)).inv = eqToHom (braid_natural_id_snd f).symm := by rw [braidNat_id_snd_eqToIso]; rfl

theorem isCast_braidNat_id_id (X Y : B) : IsCastIso (braidNat (𝟙 X) (𝟙 Y)) := isCast_braidNat_id_fst (𝟙 Y)

/-- `b_{(f, U)}` at a cast 1-cell `f` is a cast (by `subst`, the identity case). -/
theorem isCast_braidNat_eqToHom_fst {X X' Y : B} (p : X = X') : IsCastIso (braidNat (eqToHom p) (𝟙 Y)) := by
  subst p; exact isCast_braidNat_id_snd (𝟙 X)
theorem isCast_braidNat_eqToHom_snd {X Y Y' : B} (q : Y = Y') : IsCastIso (braidNat (𝟙 X) (eqToHom q)) := by
  subst q; exact isCast_braidNat_id_fst (𝟙 Y)

/-! #### The tensorator, `interchanger` and `blockInterchange` at a braiding (Schommer-Pries (QS.3)) -/

theorem isCast_tensor_mapComp_braid_fst {X Y Y' Y'' a b : B} (g : X ⟶ a ⊗ b) (g' : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    IsCastIso ((tensorFun B).mapComp (g ×ₘ g') (braid a b ×ₘ f')) :=
  IsCastIso.ofEq _ (BraidedMonoidalBicategoryHexStruct.tensor_mapComp_braid_fst g g' f')
theorem isCast_tensor_mapComp_braid_snd {X X' X'' Y a b : B} (g : X ⟶ X') (f : X' ⟶ X'') (f' : b ⊗ a ⟶ Y) :
    IsCastIso ((tensorFun B).mapComp (g ×ₘ braid a b) (f ×ₘ f')) :=
  IsCastIso.ofEq _ (BraidedMonoidalBicategoryHexStruct.tensor_mapComp_braid_snd g f f')

/-- The tensorator at a cubical pair (Schommer-Pries, Definition 2.26 (3)), as `IsCastIso`. -/
theorem isCast_tensor_mapComp_cubical_fst {X X' Y Y' Y'' : B} (g : X ⟶ X') (g' : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    IsCastIso ((tensorFun B).mapComp (g ×ₘ g') (𝟙 X' ×ₘ f')) :=
  IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_fst g g' f')
theorem isCast_tensor_mapComp_cubical_snd {X X' X'' Y Y' : B} (g : X ⟶ X') (f : X' ⟶ X'') (f' : Y ⟶ Y') :
    IsCastIso ((tensorFun B).mapComp (g ×ₘ 𝟙 Y) (f ×ₘ f')) :=
  IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_snd g f f')

/-- The interchanger `Σ_{b_{a,b}, g}` at a braiding is a cast: `interchanger (braid a b) g` is the inverse tensorator at
`(b, U), (U, g)` (cubical), `⊗` of unitors (casts in the strict 2-category), and the tensorator at `(U, g), (b, U)` (QS.3). -/
theorem isCast_interchanger_braid_fst {Y Y' a b : B} (g : Y ⟶ Y') : IsCastIso (interchanger (braid a b) g) := by
  unfold interchanger
  refine IsCastIso.trans (IsCastIso.symm (isCast_tensor_mapComp_cubical_snd _ _ _)) (IsCastIso.trans ?_ ?_)
  · exact IsCastIso.tensor_map₂_prod (IsCastIso.trans (IsCastIso.rightUnitor _) (IsCastIso.leftUnitor _).symm)
      (IsCastIso.trans (IsCastIso.leftUnitor _) (IsCastIso.rightUnitor _).symm)
  · exact isCast_tensor_mapComp_braid_fst _ _ _

theorem isCast_interchanger_braid_snd {X X' a b : B} (f : X ⟶ X') : IsCastIso (interchanger f (braid a b)) := by
  unfold interchanger
  refine IsCastIso.trans (IsCastIso.symm (isCast_tensor_mapComp_cubical_snd _ _ _)) (IsCastIso.trans ?_ ?_)
  · exact IsCastIso.tensor_map₂_prod (IsCastIso.trans (IsCastIso.rightUnitor _) (IsCastIso.leftUnitor _).symm)
      (IsCastIso.trans (IsCastIso.leftUnitor _) (IsCastIso.rightUnitor _).symm)
  · exact isCast_tensor_mapComp_braid_snd _ _ _

/-- `unitBlockMerge f g` and `blockUnitMerge f g` are casts when `f` or `g` is an identity, a cast or a braiding. -/
theorem isCast_unitBlockMerge_of {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : IsCastIso ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y'))) : IsCastIso (unitBlockMerge f g) :=
  IsCastIso.trans h.symm (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor f) (IsCastIso.rightUnitor g))
theorem isCast_blockUnitMerge_of {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : IsCastIso ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g))) : IsCastIso (blockUnitMerge f g) :=
  IsCastIso.trans h.symm (IsCastIso.tensor_map₂_prod (IsCastIso.rightUnitor f) (IsCastIso.leftUnitor g))

theorem isCast_blockInterchange_id_fst {Y Y' : B} (X : B) (g : Y ⟶ Y') : IsCastIso (blockInterchange (𝟙 X) g) :=
  IsCastIso.trans (isCast_unitBlockMerge_of _ _ (isCast_tensor_mapComp_cubical_fst _ _ _))
    (isCast_blockUnitMerge_of _ _ (isCast_tensor_mapComp_cubical_fst _ _ _)).symm
theorem isCast_blockInterchange_id_snd {X X' : B} (f : X ⟶ X') (Y : B) : IsCastIso (blockInterchange f (𝟙 Y)) :=
  IsCastIso.trans (isCast_unitBlockMerge_of _ _ (isCast_tensor_mapComp_cubical_snd _ _ _))
    (isCast_blockUnitMerge_of _ _ (isCast_tensor_mapComp_cubical_snd _ _ _)).symm
theorem isCast_blockInterchange_eqToHom_fst {X X' Y Y' : B} (p : X = X') (g : Y ⟶ Y') :
    IsCastIso (blockInterchange (eqToHom p) g) := by subst p; exact isCast_blockInterchange_id_fst X g
theorem isCast_blockInterchange_eqToHom_snd {X X' Y Y' : B} (f : X ⟶ X') (q : Y = Y') :
    IsCastIso (blockInterchange f (eqToHom q)) := by subst q; exact isCast_blockInterchange_id_snd f Y
theorem isCast_blockInterchange_braid_fst {Y Y' a b : B} (g : Y ⟶ Y') : IsCastIso (blockInterchange (braid a b) g) :=
  IsCastIso.trans (isCast_unitBlockMerge_of _ _ (isCast_tensor_mapComp_braid_fst _ _ _))
    (isCast_blockUnitMerge_of _ _ (isCast_tensor_mapComp_cubical_snd _ _ _)).symm
theorem isCast_blockInterchange_braid_snd {X X' a b : B} (f : X ⟶ X') : IsCastIso (blockInterchange f (braid a b)) :=
  IsCastIso.trans (isCast_unitBlockMerge_of _ _ (isCast_tensor_mapComp_braid_snd _ _ _))
    (isCast_blockUnitMerge_of _ _ (isCast_tensor_mapComp_cubical_snd _ _ _)).symm

/-- `S'_1 = hexSVarFirst` is a cast (`varSrcFirst` of the cast `S` along the cast unit of `a`). -/
theorem isCast_hexSVarFirst (X Y Z : B) : IsCastIso (hexSVarFirst X Y Z) :=
  isCast_varSrcFirst (isCast_assocUnit X Y Z).symm (isCast_hexS X Y Z)

end BraidedMonoidalBicategory

end Braided

/-! ### The σ block: the syllepsis and the adjunction data of `b` are casts (Schommer-Pries (QS.1) for `σ`; the
maintainer's ruling of 2026-10-30, the human's confirmation pending). Dropped with the block. -/

section SigmaBlock

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace SyllepticMonoidalBicategory

/- The fields of the σ block, re-exported: `braid_braid_eq_id`, `braidInv_eq_braid`. -/
export SyllepticMonoidalBicategoryStruct (braid_braid_eq_id braidInv_eq_braid)

theorem syllepsis_eq_eqToIso (X Y : B) : syllepsis X Y = eqToIso (braid_braid_eq_id X Y) :=
  SyllepticMonoidalBicategoryStruct.syllepsis_eqToIso X Y
theorem isCast_syllepsis (X Y : B) : IsCastIso (syllepsis X Y) := IsCastIso.ofEq _ (syllepsis_eq_eqToIso X Y)
theorem syllepsis_hom_eqToHom (X Y : B) : (syllepsis X Y).hom = eqToHom (braid_braid_eq_id X Y) := by
  rw [syllepsis_eq_eqToIso]; rfl
theorem syllepsis_inv_eqToHom (X Y : B) : (syllepsis X Y).inv = eqToHom (braid_braid_eq_id X Y).symm := by
  rw [syllepsis_eq_eqToIso]; rfl

/-- `b_{X,Y} ⊙ b^•_{X,Y} = U` and `b^•_{X,Y} ⊙ b_{X,Y} = U` as 1-cells. -/
theorem braid_comp_braidInv (X Y : B) : braid X Y ≫ braidInv X Y = 𝟙 (X ⊗ Y) := by
  rw [braidInv_eq_braid, braid_braid_eq_id]
theorem braidInv_comp_braid (X Y : B) : braidInv X Y ≫ braid X Y = 𝟙 (Y ⊗ X) := by
  rw [braidInv_eq_braid, braid_braid_eq_id]

theorem braidUnit_hom_eqToHom (X Y : B) : (braidUnit X Y).hom = eqToHom (braid_comp_braidInv X Y).symm :=
  SyllepticMonoidalBicategoryStruct.braidUnit_hom X Y _
theorem isCast_braidUnit (X Y : B) : IsCastIso (braidUnit X Y) := ⟨_, braidUnit_hom_eqToHom X Y⟩
theorem braidUnit_inv_eqToHom (X Y : B) : (braidUnit X Y).inv = eqToHom (braid_comp_braidInv X Y) :=
  (isCast_braidUnit X Y).inv.eq_of _
theorem braidCounit_hom_eqToHom (X Y : B) : (braidCounit X Y).hom = eqToHom (braidInv_comp_braid X Y) :=
  SyllepticMonoidalBicategoryStruct.braidCounit_hom X Y _
theorem isCast_braidCounit (X Y : B) : IsCastIso (braidCounit X Y) := ⟨_, braidCounit_hom_eqToHom X Y⟩
theorem braidCounit_inv_eqToHom (X Y : B) : (braidCounit X Y).inv = eqToHom (braidInv_comp_braid X Y).symm :=
  (isCast_braidCounit X Y).inv.eq_of _

/-- Stay's syllepsis `v_{X,Y} = syllepsisMate X Y : b_{X,Y} ≅ b^•_{Y,X}` is a cast. -/
theorem isCast_syllepsisMate (X Y : B) : IsCastIso (syllepsisMate X Y) :=
  (isCast_varSrcLast (isCast_braidUnit Y X) (isCast_syllepsis X Y)).trans (IsCastIso.leftUnitor _)

/-- `R^• = hexRRev` and `S^• = hexSRev` are casts (full mates of the casts `R`, `S` with cast adjunction data). -/
theorem isCast_hexRRev (X Y Z : B) : IsCastIso (hexRRev X Y Z) :=
  (IsCastIso.associator _ _ _).symm.trans ((isCast_fullMate
    (isCast_compCounit₂ (isCast_assocCounit _ _ _) (isCast_compCounit₂ (isCast_braidCounit _ _) (isCast_assocCounit _ _ _)))
    (isCast_compUnit₂ (isCast_whiskerRightEquivUnit (isCast_braidUnit _ _) _)
      (isCast_compUnit₂ (isCast_assocUnit _ _ _) (isCast_whiskerLeftEquivUnit _ (isCast_braidUnit _ _))))
    (isCast_hexR X Y Z)).trans (IsCastIso.associator _ _ _))

end SyllepticMonoidalBicategory

end SigmaBlock

/-! ### The scope `Cattrace.Quasistrict`: the instances on demand and the 2-cell rewrite rules

`open scoped Cattrace.Quasistrict` is all a proof writes. It activates `Bicategory.Strict B` (hence Mathlib's `Category B`
and the `eqToHom` calculus on 1-cells) and `IsGrayMonoid B` (hence Gray.lean's kit, as it is, as simp lemmas), and the
`hom`/`inv` rewrite rules of this module as simp lemmas. No equality of 1-cells is a simp lemma here (it would rewrite
inside the types of 2-cells): `braid_unit_*`, `braidInv_unit_*`, `hexR_src_eq_tgt`, ..., `braid_braid_eq_id`,
`braidInv_eq_braid` stay plain theorems for `rw`. A module that wants `Strict` without Gray.lean's kit writes
`attribute [local instance] Cattrace.MonoidalBicategory.strict` instead of opening the scope. Nothing here is active in a
module that does not open the scope (`coord/changes/quasistrict.md` §5.3). -/

namespace Quasistrict

scoped instance (priority := 100) toStrict {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] :
    Bicategory.Strict B := MonoidalBicategory.strict

scoped instance (priority := 100) toIsGrayMonoid {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] :
    IsGrayMonoid B := MonoidalBicategory.isGrayMonoid

attribute [scoped simp] MonoidalBicategory.assocUnit_hom_eqToHom MonoidalBicategory.assocUnit_inv_eqToHom
  MonoidalBicategory.assocCounit_hom_eqToHom MonoidalBicategory.assocCounit_inv_eqToHom
  MonoidalBicategory.lunitEquiv_unitApp_hom_eqToHom MonoidalBicategory.lunitEquiv_counitApp_hom_eqToHom
  MonoidalBicategory.runitEquiv_unitApp_hom_eqToHom MonoidalBicategory.runitEquiv_counitApp_hom_eqToHom
  MonoidalBicategory.assocNat_hom_eqToHom MonoidalBicategory.assocInvNat_hom_eqToHom
  MonoidalBicategory.lunitNat_hom_eqToHom MonoidalBicategory.runitNat_hom_eqToHom
  MonoidalBicategory.mapId_hom_eqToHom MonoidalBicategory.mapId_inv_eqToHom
  MonoidalBicategory.pentagonator_hom_eqToHom MonoidalBicategory.pentagonator_inv_eqToHom
  MonoidalBicategory.leftTwoUnitor_hom_eqToHom MonoidalBicategory.leftTwoUnitor_inv_eqToHom
  MonoidalBicategory.middleTwoUnitor_hom_eqToHom MonoidalBicategory.middleTwoUnitor_inv_eqToHom
  MonoidalBicategory.rightTwoUnitor_hom_eqToHom MonoidalBicategory.rightTwoUnitor_inv_eqToHom
  BraidedMonoidalBicategory.hexR_hom_eqToHom BraidedMonoidalBicategory.hexR_inv_eqToHom
  BraidedMonoidalBicategory.hexS_hom_eqToHom BraidedMonoidalBicategory.hexS_inv_eqToHom
  BraidedMonoidalBicategory.braidUnit_unit_fst_hom_eqToHom BraidedMonoidalBicategory.braidUnit_unit_snd_hom_eqToHom
  BraidedMonoidalBicategory.braidCounit_unit_fst_hom_eqToHom BraidedMonoidalBicategory.braidCounit_unit_snd_hom_eqToHom
  BraidedMonoidalBicategory.braidNat_id_fst_hom_eqToHom BraidedMonoidalBicategory.braidNat_id_fst_inv_eqToHom
  BraidedMonoidalBicategory.braidNat_id_snd_hom_eqToHom BraidedMonoidalBicategory.braidNat_id_snd_inv_eqToHom
  SyllepticMonoidalBicategory.syllepsis_hom_eqToHom SyllepticMonoidalBicategory.syllepsis_inv_eqToHom
  SyllepticMonoidalBicategory.braidUnit_hom_eqToHom SyllepticMonoidalBicategory.braidUnit_inv_eqToHom
  SyllepticMonoidalBicategory.braidCounit_hom_eqToHom SyllepticMonoidalBicategory.braidCounit_inv_eqToHom

end Quasistrict

/-! ### G2's lemmas

Reserved for the rows of G2's statement list (`lean/.sandbox/G2/quasistrict/CAST_TOOLS_PROPOSAL.md`) that the sections above
do not already cover, merged by the designer as G2 sends them through the G1 lead (`coord/changes/quasistrict.md` §6.3
item 5). Covered above: T1-T4 (Mathlib under the local `Strict`; `IsCast.comp`, `whiskerLeft`, `whiskerRight`), T5
(`IsCast.map₂`), T7 (Gray.lean's `eqToHom_tensorHom_id`, `id_tensorHom_eqToHom` through `isGrayMonoid`), T8-T9 (Gray.lean's
`assoc_eqToHom`, ...), T10 (`assocUnit_hom_eqToHom`, ...), T11 (`assocNat_hom_eqToHom`, ...), T12 (`pentagonator_hom_eqToHom`, ...),
T13 (`mapId_hom_eqToHom`), T14 (`isCast_tensorLeftComp`, ...), T15 (`isCast_blockInterchange_eqToHom_*`), T16
(`isCast_braidNat_eqToHom_*`), T23 (the `*_hom_eqToHom` forms of the unit fields), T28 (`braidNat_id_*_hom_eqToHom`), T29
(`isCast_blockInterchange_braid_*`). Not here: T6 and T17 (`Words`-specific: G4), T18 (`braid_congr_eqToHom`: below), T24
(`braidUnitUIso`, `braidUnitZetaIso` casts) and T25 (`hexRVar₁`, `hexSVar₁`, `hexSVarLast`: through `≪⊗≫`, whose coherence
isomorphism needs a cast proof per instance; `hexSVarFirst` is above), T26 (a field under the σ block), T30
(Schommer-Pries's Lemma 2.29, `braidNat_eq_interchanger`: its own node, see the record). -/

section G2

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict

/-- (T18) Congruence of the braiding along equalities of 0-cells. -/
theorem BraidedMonoidalBicategory.braid_congr_eqToHom {X X' Y Y' : B} (h₁ : X = X') (h₂ : Y = Y') :
    braid X Y = eqToHom (by rw [h₁, h₂]) ≫ braid X' Y' ≫ eqToHom (by rw [h₁, h₂]) := by
  subst h₁; subst h₂
  simp

end G2

end Cattrace
