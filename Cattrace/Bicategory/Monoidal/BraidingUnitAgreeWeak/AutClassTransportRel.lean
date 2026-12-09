import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassTransport

/-!
# Transport of classes, part 2: the `relClass` unit-tensor transport and the behaviour of `autTransport` under isomorphism, identity, composition

Companion of `lem_braiding_unit_agree_weak_aut_class_transport` (G3; NL, 2026-11-17, on the lead's word of 21:21Z for BL's B3c part 2).

* `relClass_tensorRightUnit`, `relClass_tensorLeftUnit`: for a 2-cell `θ : f ≅ g` between different 1-cells read through reference isos
  `ρ₁ : f ≅ V`, `ρ₂ : g ≅ V` to an invertible `V`, `relCl_{V⊗U} (θ ⊗ U) = tr_{R_X} (relCl_V θ)` and the `L` mirror — needed for the faces
  `S ⊗ U`, `U ⊗ S`, `R⁻¹ ⊗ U`, `U ⊗ R⁻¹` of (H) and for Φ3/Φ'3 of (W), whose hexagons are not automorphisms. From the functoriality of
  `− ⊗ U_I` on isos (`map₂Iso_tensorRightUnit_trans`, `map₂Iso_tensorRightUnit_symm`, mirrors) and `autClass_tensorRightUnit`.
* `autTransport_eq_of_iso`: the transport along `T` depends on `T` only up to an invertible 2-cell `Π : T ≅ T'` (`autClass_conj`, the
  interchange law, unitor naturality). `autTransport_id`: the transport along `𝟙 X` is the identity. `autTransport_comp`: `tr_{T ⊙ V} = tr_T ∘ tr_V`
  (`autClass_whiskerLeft`). `autTransport_eq_self_of_iso_id`: **for an endo-1-cell `V : X ⟶ X` ISOMORPHIC TO `𝟙 X` by an invertible 2-cell, `tr_V = id`**.
  Hence transports along two equivalences `X ⟶ Y` agree as soon as the loop they form is isomorphic to the identity (path independence).

WARNING (recorded for B3c, BL's design §1): `tr_V = id` is NOT true for an arbitrary endo-equivalence `V`. Counter-model: the one-object
bicategory of `(A, A)`-bimodules over an algebra `A` with an automorphism `σ` moving the centre `Z(A)` (e.g. `A = k[x] ⊗ (noncommutative)`,
`σ(x) = x + 1`); `Aut(𝟙) = Z(A)^×`-ish, and transport along the invertible bimodule `A_σ` (`a · m · b = a m σ(b)`) sends `z` to `σ(z) ≠ z`.
So a loop of unit-word equivalences has `tr = id` only through an explicit 2-cell to `𝟙` (the unit coherence cells provide one at the unit words).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

open Cattrace.Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {X Y : B}

/-- `(a ⊗ U) ; (b ⊗ U) = (a ; b) ⊗ U` on isos (`map₂_comp` of `⊗`, componentwise), over `[MonoidalBicategoryStruct B]`. The library's twin
`map₂Iso_prod_trans_refl` (`Weak/CyclicShiftBraidNaturality.lean`) is bound to `[SyllepticMonoidalBicategoryStructWeak B]`: a different statement, not reused. -/
theorem map₂Iso_tensorRightUnit_trans {s t u : X ⟶ Y} (a : s ≅ t) (b : t ≅ u) :
    (tensorFun B).map₂Iso (a := (X, unitObj B)) (b := (Y, unitObj B)) (Iso.prod a (Iso.refl (𝟙 (unitObj B)))) ≪≫
        (tensorFun B).map₂Iso (a := (X, unitObj B)) (b := (Y, unitObj B)) (Iso.prod b (Iso.refl (𝟙 (unitObj B)))) =
      (tensorFun B).map₂Iso (a := (X, unitObj B)) (b := (Y, unitObj B)) (Iso.prod (a ≪≫ b) (Iso.refl (𝟙 (unitObj B)))) := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- `(a ⊗ U)⁻¹ = a⁻¹ ⊗ U` on isos, over `[MonoidalBicategoryStruct B]`. (The library's `map₂Iso_prod_refl_symm`, `SlotUnitForms/Unnest.lean`, is the
MIRROR statement `(U ⊗ a)⁻¹` under the quasistrict `[MonoidalBicategory B]` — the library names `Iso.prod (Iso.refl k) a` "prod_refl"; hence the
`tensorRightUnit`/`tensorLeftUnit` names here.) -/
theorem map₂Iso_tensorRightUnit_symm {s t : X ⟶ Y} (a : s ≅ t) :
    ((tensorFun B).map₂Iso (a := (X, unitObj B)) (b := (Y, unitObj B)) (Iso.prod a (Iso.refl (𝟙 (unitObj B))))).symm =
      (tensorFun B).map₂Iso (a := (X, unitObj B)) (b := (Y, unitObj B)) (Iso.prod a.symm (Iso.refl (𝟙 (unitObj B)))) := by
  ext
  simp

/-- `(U ⊗ a) ; (U ⊗ b) = U ⊗ (a ; b)` on isos, over `[MonoidalBicategoryStruct B]`. The library's twins `map₂Iso_refl_prod_trans`
(`SlotUnitForms/JumpSquares.lean`, quasistrict `[MonoidalBicategory B]`; `Weak/CyclicShiftMirrorBraidNaturality.lean`, sylleptic-weak) are bound to
stronger classes: different statements, not reused. -/
theorem map₂Iso_tensorLeftUnit_trans {s t u : X ⟶ Y} (a : s ≅ t) (b : t ≅ u) :
    (tensorFun B).map₂Iso (a := (unitObj B, X)) (b := (unitObj B, Y)) (Iso.prod (Iso.refl (𝟙 (unitObj B))) a) ≪≫
        (tensorFun B).map₂Iso (a := (unitObj B, X)) (b := (unitObj B, Y)) (Iso.prod (Iso.refl (𝟙 (unitObj B))) b) =
      (tensorFun B).map₂Iso (a := (unitObj B, X)) (b := (unitObj B, Y)) (Iso.prod (Iso.refl (𝟙 (unitObj B))) (a ≪≫ b)) := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- `(U ⊗ a)⁻¹ = U ⊗ a⁻¹` on isos, over `[MonoidalBicategoryStruct B]` (the library's `map₂Iso_prod_refl_symm` of `SlotUnitForms/Unnest.lean` is this
statement under the quasistrict class). -/
theorem map₂Iso_tensorLeftUnit_symm {s t : X ⟶ Y} (a : s ≅ t) :
    ((tensorFun B).map₂Iso (a := (unitObj B, X)) (b := (unitObj B, Y)) (Iso.prod (Iso.refl (𝟙 (unitObj B))) a)).symm =
      (tensorFun B).map₂Iso (a := (unitObj B, X)) (b := (unitObj B, Y)) (Iso.prod (Iso.refl (𝟙 (unitObj B))) a.symm) := by
  ext
  simp

/-- The relative class of `θ ⊗ U_I` through the tensored reference isos is the transport along `R_X` of the relative class of `θ`. -/
theorem relClass_tensorRightUnit {V : X ⟶ Y} {V' : Y ⟶ X} (εV : V ≫ V' ≅ 𝟙 X) (ηV : 𝟙 Y ≅ V' ≫ V)
    {f g : X ⟶ Y} (ρ₁ : f ≅ V) (ρ₂ : g ≅ V) (θ : f ≅ g) :
    relClass (whiskerRightEquivCounit εV (unitObj B))
        ((tensorFun B).map₂Iso (Iso.prod ρ₁ (Iso.refl (𝟙 (unitObj B)))))
        ((tensorFun B).map₂Iso (Iso.prod ρ₂ (Iso.refl (𝟙 (unitObj B)))))
        ((tensorFun B).map₂Iso (Iso.prod θ (Iso.refl (𝟙 (unitObj B))))) =
      autTransport (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).symm (relClass εV ρ₁ ρ₂ θ) := by
  unfold relClass
  refine Eq.trans ?_ (autClass_tensorRightUnit εV ηV (ρ₁.symm ≪≫ θ ≪≫ ρ₂))
  congr 1
  rw [map₂Iso_tensorRightUnit_symm, map₂Iso_tensorRightUnit_trans, map₂Iso_tensorRightUnit_trans]

/-- The mirror along `L_X` for `U_I ⊗ θ`. -/
theorem relClass_tensorLeftUnit {V : X ⟶ Y} {V' : Y ⟶ X} (εV : V ≫ V' ≅ 𝟙 X) (ηV : 𝟙 Y ≅ V' ≫ V)
    {f g : X ⟶ Y} (ρ₁ : f ≅ V) (ρ₂ : g ≅ V) (θ : f ≅ g) :
    relClass (whiskerLeftEquivCounit (unitObj B) εV)
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) ρ₁))
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) ρ₂))
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) θ)) =
      autTransport (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).symm (relClass εV ρ₁ ρ₂ θ) := by
  unfold relClass
  refine Eq.trans ?_ (autClass_tensorLeftUnit εV ηV (ρ₁.symm ≪≫ θ ≪≫ ρ₂))
  congr 1
  rw [map₂Iso_tensorLeftUnit_symm, map₂Iso_tensorLeftUnit_trans, map₂Iso_tensorLeftUnit_trans]

end Cattrace.MonoidalBicategory

namespace Cattrace.Bicategory

section TransportLaws

variable {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y Z : C}

/-- The transport along `T` depends on `T` only up to an invertible 2-cell: for `Π : T ≅ T'` (and any inverse data with a unit for `T`),
`tr_T u = tr_{T'} u`. By `autClass_conj` and `(T ◁ u)` conjugated by `Π ▷ 𝟙` (interchange law, unitor naturality). -/
theorem autTransport_eq_of_iso {T T' : X ⟶ Y} {Ti Ti' : Y ⟶ X} (ε : T ≫ Ti ≅ 𝟙 X) (ε' : T' ≫ Ti' ≅ 𝟙 X)
    (η : 𝟙 Y ≅ Ti ≫ T) (Pi₀ : T ≅ T') (u : 𝟙 Y ≅ 𝟙 Y) : autTransport ε u = autTransport ε' u := by
  unfold autTransport
  rw [← autClass_conj ε ε' η Pi₀ ((ρ_ T').symm ≪≫ whiskerLeftIso T' u ≪≫ ρ_ T')]
  congr 1
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The transport along the identity 1-cell is the identity (with the inverse data `λ_{𝟙 X}`; any other by `autClass_eq_of_counit`). -/
theorem autTransport_id (u : 𝟙 X ≅ 𝟙 X) : autTransport (λ_ (𝟙 X)) u = u := by
  ext
  simp only [autTransport_hom]
  bicategory

theorem autTransport_id' (ε : 𝟙 X ≫ 𝟙 X ≅ 𝟙 X) (u : 𝟙 X ≅ 𝟙 X) : autTransport ε u = u := by
  unfold autTransport
  rw [autClass_eq_of_counit ε (λ_ (𝟙 X))]
  exact autTransport_id u

/-- Functoriality: `tr_{T ⊙ V} = tr_T ∘ tr_V` (with the composite inverse data `compCounit`). -/
theorem autTransport_comp {T : X ⟶ Y} {T' : Y ⟶ X} (εT : T ≫ T' ≅ 𝟙 X) {V : Y ⟶ Z} {V' : Z ⟶ Y}
    (εV : V ≫ V' ≅ 𝟙 Y) (u : 𝟙 Z ≅ 𝟙 Z) :
    autTransport (compCounit εT εV) u = autTransport εT (autTransport εV u) := by
  show autClass (compCounit εT εV) ((ρ_ (T ≫ V)).symm ≪≫ whiskerLeftIso (T ≫ V) u ≪≫ ρ_ (T ≫ V)) =
    autTransport εT (autClass εV ((ρ_ V).symm ≪≫ whiskerLeftIso V u ≪≫ ρ_ V))
  rw [← autClass_whiskerLeft εT εV ((ρ_ V).symm ≪≫ whiskerLeftIso V u ≪≫ ρ_ V)]
  congr 1
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

/-- **Transport along an endo-1-cell isomorphic to the identity is the identity**: for `V : X ⟶ X` with inverse data `(V', ε, η)` and an
invertible 2-cell `Π : V ≅ 𝟙 X`, `tr_V u = u` (`autTransport_eq_of_iso`, `autTransport_id`). This is the path-independence input of B3c: two
equivalences whose loop is isomorphic to `𝟙` give the same transport. It does NOT hold for arbitrary endo-equivalences (module docstring). -/
theorem autTransport_eq_self_of_iso_id {V V' : X ⟶ X} (ε : V ≫ V' ≅ 𝟙 X) (η : 𝟙 X ≅ V' ≫ V) (Pi₀ : V ≅ 𝟙 X)
    (u : 𝟙 X ≅ 𝟙 X) : autTransport ε u = u := by
  rw [autTransport_eq_of_iso ε (λ_ (𝟙 X)) η Pi₀ u]
  exact autTransport_id u

end TransportLaws

end Cattrace.Bicategory
