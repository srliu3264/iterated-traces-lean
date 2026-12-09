import Cattrace.Paper.DualTriangleEvents.Adjunctions
import Cattrace.Bicategory.AdjunctionTransport

/-!
# Transports of adjunctions along isomorphisms of their adjoints: the laws

The second generic part of `def_dual_triangle_events_cells` (0 `sorry`): the laws of `adjOfIsoLeft` and `adjOfIsoRight`
(`Cattrace.Paper.DualTriangleEvents.Adjunctions`) — how transports compose, commute and pass through the composite of
adjunctions — together with the identities of adjunctions they express: the associativity and unit laws of `Adjunction.comp`
up to transport (`comp_assoc_eq`, `comp_assoc_eq'`, `id_comp_eq`), an adjoint equivalence composed with its inverse
(`symm_adj_comp_adj`), a pseudofunctor on a composite adjunction (`mapAdjunction_comp_eq'`), and the mate lemma
`adj_eq_transport_conj`: two adjunctions between the same objects are transports of each other along any isomorphism of the left
adjoints and its conjugate. The bridging lemmas of `Cattrace.Paper.DualTriangleEvents` (`Counit`, `Unit`) are assembled from these.

The section `Transports₂` adds what `Conjugate` needs: a transport along an isomorphism of right adjoints determines the
isomorphism (`adjOfIsoRight_inj`), a transport equation read backwards (`adjOfIso_symm_eq`), the congruence `adjOfIso_congr`,
the interchange of whiskered isomorphisms (`whiskerLeftIso_trans_whiskerRightIso`), and a pseudofunctor on a transport and on
the identity adjunction (`mapAdjunction_adjOfIsoLeft`, `mapAdjunction_adjOfIsoRight`, `mapAdjunction_id_eq`); the section
`TensorRightTransports` restates the last three for `− ⊗ W` with the 1-cells written as `⊗ₘ` and the 2-cells through `tensorFun`,
so that the transport laws rewrite through them (`tensorRight` is not reducible).
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

section Transports

variable {B : Type u} [Bicategory.{w, v} B]
variable {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂)

/-- A transport of the left adjoint of the first factor is a transport of the composite. -/
theorem adjOfIsoLeft_comp_left {f₁' : a ⟶ b} (e : f₁ ≅ f₁') :
    (adjOfIsoLeft adj₁ e).comp adj₂ = adjOfIsoLeft (adj₁.comp adj₂) (whiskerRightIso e f₂) := by
  apply Adjunction.ext'
  · simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, adjOfIsoLeft, Bicategory.whiskerRightIso_hom]
    calc _ = 𝟙 _ ⊗≫ adj₁.unit ⊗≫ (e.hom ▷ (𝟙 b ≫ g₁) ≫ f₁' ◁ (adj₂.unit ▷ g₁)) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ adj₁.unit ⊗≫ (f₁ ◁ (adj₂.unit ▷ g₁) ≫ e.hom ▷ ((f₂ ≫ g₂) ≫ g₁)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = _ := by bicategory
  · simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, adjOfIsoLeft, Bicategory.whiskerRightIso_inv]
    bicategory

/-- A transport of the left adjoint of the second factor is a transport of the composite. -/
theorem adjOfIsoLeft_comp_right {f₂' : b ⟶ c} (e : f₂ ≅ f₂') :
    adj₁.comp (adjOfIsoLeft adj₂ e) = adjOfIsoLeft (adj₁.comp adj₂) (whiskerLeftIso f₁ e) := by
  apply Adjunction.ext'
  · simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, adjOfIsoLeft, Bicategory.whiskerLeftIso_hom]
    bicategory
  · simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, adjOfIsoLeft, Bicategory.whiskerLeftIso_inv]
    calc _ = 𝟙 _ ⊗≫ g₂ ◁ (adj₁.counit ▷ f₂' ≫ 𝟙 b ◁ e.inv) ⊗≫ adj₂.counit := by bicategory
      _ = 𝟙 _ ⊗≫ g₂ ◁ ((g₁ ≫ f₁) ◁ e.inv ≫ adj₁.counit ▷ f₂) ⊗≫ adj₂.counit := by rw [← whisker_exchange]
      _ = _ := by bicategory

/-- A transport of the right adjoint of the first factor is a transport of the composite. -/
theorem adjOfIsoRight_comp_left {g₁' : b ⟶ a} (e : g₁ ≅ g₁') :
    (adjOfIsoRight adj₁ e).comp adj₂ = adjOfIsoRight (adj₁.comp adj₂) (whiskerLeftIso g₂ e) := by
  apply Adjunction.ext'
  · simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, adjOfIsoRight, Bicategory.whiskerLeftIso_hom]
    calc _ = 𝟙 _ ⊗≫ adj₁.unit ⊗≫ f₁ ◁ (𝟙 b ◁ e.hom ≫ adj₂.unit ▷ g₁') ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ adj₁.unit ⊗≫ f₁ ◁ (adj₂.unit ▷ g₁ ≫ (f₂ ≫ g₂) ◁ e.hom) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by bicategory
  · simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, adjOfIsoRight, Bicategory.whiskerLeftIso_inv]
    bicategory

/-- A transport of the right adjoint of the second factor is a transport of the composite. -/
theorem adjOfIsoRight_comp_right {g₂' : c ⟶ b} (e : g₂ ≅ g₂') :
    adj₁.comp (adjOfIsoRight adj₂ e) = adjOfIsoRight (adj₁.comp adj₂) (whiskerRightIso e g₁) := by
  apply Adjunction.ext'
  · simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, adjOfIsoRight, Bicategory.whiskerRightIso_hom]
    bicategory
  · simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, adjOfIsoRight, Bicategory.whiskerRightIso_inv]
    calc _ = 𝟙 _ ⊗≫ (g₂' ◁ (adj₁.counit ▷ f₂) ≫ e.inv ▷ (𝟙 b ≫ f₂)) ⊗≫ adj₂.counit := by bicategory
      _ = 𝟙 _ ⊗≫ (e.inv ▷ ((g₁ ≫ f₁) ≫ f₂) ≫ g₂ ◁ (adj₁.counit ▷ f₂)) ⊗≫ adj₂.counit := by rw [whisker_exchange]
      _ = _ := by bicategory

variable {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)

theorem adjOfIsoLeft_refl : adjOfIsoLeft adj (Iso.refl f) = adj := by
  apply Adjunction.ext' <;> simp [adjOfIsoLeft]

theorem adjOfIsoRight_refl : adjOfIsoRight adj (Iso.refl g) = adj := by
  apply Adjunction.ext' <;> simp [adjOfIsoRight]

theorem adjOfIsoLeft_trans {f' f'' : a ⟶ b} (e : f ≅ f') (e' : f' ≅ f'') :
    adjOfIsoLeft (adjOfIsoLeft adj e) e' = adjOfIsoLeft adj (e ≪≫ e') := by
  apply Adjunction.ext' <;> simp [adjOfIsoLeft]

theorem adjOfIsoRight_trans {g' g'' : b ⟶ a} (e : g ≅ g') (e' : g' ≅ g'') :
    adjOfIsoRight (adjOfIsoRight adj e) e' = adjOfIsoRight adj (e ≪≫ e') := by
  apply Adjunction.ext' <;> simp [adjOfIsoRight]

theorem adjOfIsoLeft_adjOfIsoRight {f' : a ⟶ b} {g' : b ⟶ a} (e : f ≅ f') (e' : g ≅ g') :
    adjOfIsoLeft (adjOfIsoRight adj e') e = adjOfIsoRight (adjOfIsoLeft adj e) e' := by
  apply Adjunction.ext'
  · simp only [adjOfIsoLeft, adjOfIsoRight, Category.assoc]; rw [whisker_exchange]
  · simp only [adjOfIsoLeft, adjOfIsoRight, Category.assoc]; rw [← Category.assoc, whisker_exchange, Category.assoc]

/-- The associativity of the composite of adjunctions, as a transport along the associators. -/
theorem comp_assoc_eq {e : B} {f₃ : c ⟶ e} {g₃ : e ⟶ c} (adj₃ : f₃ ⊣ g₃) :
    (adj₁.comp adj₂).comp adj₃ =
      adjOfIsoRight (adjOfIsoLeft (adj₁.comp (adj₂.comp adj₃)) (α_ f₁ f₂ f₃).symm) (α_ g₃ g₂ g₁) := by
  apply Adjunction.ext'
  · simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, adjOfIsoLeft, adjOfIsoRight, Iso.symm_hom]
    bicategory
  · simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, adjOfIsoLeft, adjOfIsoRight, Iso.symm_inv]
    bicategory


/-- Generic: two adjunctions between the same objects are related by the transport along an isomorphism of the left adjoints and its
conjugate (mate) on the right adjoints: `adj₁ = adjOfIsoRight (adjOfIsoLeft adj₂ α) (conjugateIsoEquiv adj₁ adj₂ α).symm`. -/
theorem adj_eq_transport_conj {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ≅ l₁) :
    adj₁ = adjOfIsoRight (adjOfIsoLeft adj₂ α) (conjugateIsoEquiv adj₁ adj₂ α).symm := by
  apply Adjunction.ext_of_counit
  simp only [adjOfIsoLeft, adjOfIsoRight, Iso.symm_inv, conjugateIsoEquiv_apply_hom, conjugateEquiv_apply']
  symm
  calc _ = 𝟙 _ ⊗≫ r₁ ◁ (adj₂.unit ▷ l₁) ⊗≫ r₁ ◁ (α.hom ▷ (r₂ ≫ l₁)) ⊗≫
          (adj₁.counit ▷ (r₂ ≫ l₁) ≫ 𝟙 b ◁ (r₂ ◁ α.inv)) ⊗≫ adj₂.counit := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ (adj₂.unit ▷ l₁) ⊗≫ r₁ ◁ (α.hom ▷ (r₂ ≫ l₁)) ⊗≫
          ((r₁ ≫ l₁) ◁ (r₂ ◁ α.inv) ≫ adj₁.counit ▷ (r₂ ≫ l₂)) ⊗≫ adj₂.counit := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ r₁ ◁ (adj₂.unit ▷ l₁) ⊗≫ r₁ ◁ (α.hom ▷ (r₂ ≫ l₁) ≫ l₁ ◁ (r₂ ◁ α.inv)) ⊗≫
          adj₁.counit ▷ (r₂ ≫ l₂) ⊗≫ adj₂.counit := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ (adj₂.unit ▷ l₁) ⊗≫ r₁ ◁ (l₂ ◁ (r₂ ◁ α.inv) ≫ α.hom ▷ (r₂ ≫ l₂)) ⊗≫
          adj₁.counit ▷ (r₂ ≫ l₂) ⊗≫ adj₂.counit := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ r₁ ◁ (adj₂.unit ▷ l₁ ≫ (l₂ ≫ r₂) ◁ α.inv) ⊗≫ r₁ ◁ (α.hom ▷ (r₂ ≫ l₂)) ⊗≫
          adj₁.counit ▷ (r₂ ≫ l₂) ⊗≫ adj₂.counit := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ (𝟙 a ◁ α.inv ≫ adj₂.unit ▷ l₂) ⊗≫ r₁ ◁ (α.hom ▷ (r₂ ≫ l₂)) ⊗≫
          adj₁.counit ▷ (r₂ ≫ l₂) ⊗≫ adj₂.counit := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ r₁ ◁ α.inv ⊗≫ r₁ ◁ (adj₂.unit ▷ l₂) ⊗≫ r₁ ◁ (α.hom ▷ (r₂ ≫ l₂)) ⊗≫
          (adj₁.counit ▷ (r₂ ≫ l₂) ≫ 𝟙 b ◁ adj₂.counit) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ α.inv ⊗≫ r₁ ◁ (adj₂.unit ▷ l₂) ⊗≫ r₁ ◁ (α.hom ▷ (r₂ ≫ l₂)) ⊗≫
          ((r₁ ≫ l₁) ◁ adj₂.counit ≫ adj₁.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ r₁ ◁ α.inv ⊗≫ r₁ ◁ (adj₂.unit ▷ l₂) ⊗≫ r₁ ◁ (α.hom ▷ (r₂ ≫ l₂) ≫ l₁ ◁ adj₂.counit) ⊗≫
          adj₁.counit ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ α.inv ⊗≫ r₁ ◁ (adj₂.unit ▷ l₂) ⊗≫ r₁ ◁ (l₂ ◁ adj₂.counit ≫ α.hom ▷ 𝟙 b) ⊗≫
          adj₁.counit ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ r₁ ◁ α.inv ⊗≫ r₁ ◁ leftZigzag adj₂.unit adj₂.counit ⊗≫ r₁ ◁ α.hom ⊗≫ adj₁.counit := by
          unfold leftZigzag; bicategory
    _ = r₁ ◁ (α.inv ≫ α.hom) ≫ adj₁.counit := by rw [adj₂.left_triangle]; bicategory
    _ = adj₁.counit := by rw [α.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- Generic: a pseudofunctor on a composite adjunction is the composite of the carried adjunctions, carried along `mapComp`. -/
theorem mapAdjunction_comp_eq' {C : Type u'} [Bicategory.{w', v'} C] (F : B ⥤ᵖ C) :
    F.mapAdjunction (adj₁.comp adj₂) =
      adjOfIsoRight (adjOfIsoLeft ((F.mapAdjunction adj₁).comp (F.mapAdjunction adj₂))
        (F.mapComp f₁ f₂).symm) (F.mapComp g₂ g₁).symm := by
  apply Adjunction.ext'
  · rw [mapAdjunction_comp_unit]
    simp only [adjOfIsoRight, adjOfIsoLeft, Iso.symm_hom, Category.assoc]
    rw [← whisker_exchange]
  · rw [mapAdjunction_comp_counit]
    simp only [adjOfIsoRight, adjOfIsoLeft, Iso.symm_inv, Category.assoc]



/-- Generic: the identity adjunction composed with an adjunction is that adjunction, transported along the unitors. -/
theorem id_comp_eq {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (Bicategory.Adjunction.id a).comp adj = adjOfIsoRight (adjOfIsoLeft adj (λ_ f).symm) (ρ_ g).symm := by
  apply Adjunction.ext'
  · simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, adjOfIsoLeft, adjOfIsoRight, Iso.symm_hom,
      Bicategory.Adjunction.id]
    bicategory
  · simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, adjOfIsoLeft, adjOfIsoRight, Iso.symm_inv,
      Bicategory.Adjunction.id]
    bicategory

/-- Generic: the associativity of the composite of adjunctions, read the other way. -/
theorem comp_assoc_eq' {e : B} {f₃ : c ⟶ e} {g₃ : e ⟶ c} (adj₃ : f₃ ⊣ g₃) :
    adj₁.comp (adj₂.comp adj₃) =
      adjOfIsoRight (adjOfIsoLeft ((adj₁.comp adj₂).comp adj₃) (α_ f₁ f₂ f₃)) (α_ g₃ g₂ g₁).symm := by
  rw [comp_assoc_eq, adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  simp only [Iso.symm_self_id, Iso.self_symm_id, adjOfIsoLeft_refl, adjOfIsoRight_refl]

/-- Generic: the inverse of the unit of an adjoint equivalence, whiskered, through its right triangle identity. -/
theorem whiskerLeft_unit_inv_eq {X Y : B} (e : X ≌ Y) :
    e.inv ◁ e.unit.inv = (α_ _ _ _).inv ≫ e.counit.hom ▷ e.inv ≫ (λ_ e.inv).hom ≫ (ρ_ e.inv).inv := by
  rw [← cancel_epi (e.inv ◁ e.unit.hom), ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  have h := e.right_triangle_hom
  rw [rightZigzag] at h
  calc 𝟙 _ = ((e.inv ◁ e.unit.hom ⊗≫ e.counit.hom ▷ e.inv) ≫ (λ_ e.inv).hom ≫ (ρ_ e.inv).inv) := by rw [h]; simp
    _ = _ := by bicategory

/-- Generic: an adjoint equivalence composed with its inverse is the identity adjunction, transported along its counit. -/
theorem symm_adj_comp_adj {X Y : B} (e : X ≌ Y) :
    e.symm.adj.comp e.adj = adjOfIsoRight (adjOfIsoLeft (Bicategory.Adjunction.id Y) e.counit.symm) e.counit.symm := by
  apply Adjunction.ext_of_counit
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, adjOfIsoLeft, adjOfIsoRight, Iso.symm_inv,
    Bicategory.Equivalence.adj, Bicategory.Equivalence.symm_counit, Bicategory.Equivalence.symm_hom, Bicategory.Equivalence.symm_inv,
    Bicategory.Adjunction.id, Iso.symm_hom]
  calc _ = 𝟙 _ ⊗≫ (e.inv ◁ e.unit.inv) ▷ e.hom ⊗≫ e.counit.hom := by bicategory
    _ = _ := by rw [whiskerLeft_unit_inv_eq]; bicategory

end Transports

section Transports₂

variable {B : Type u} [Bicategory.{w, v} B]

/-- Generic: the transport of an adjunction along an isomorphism of its right adjoint determines the isomorphism. -/
theorem adjOfIsoRight_inj {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} {adj : f ⊣ g} {e e' : g ≅ g'}
    (h : adjOfIsoRight adj e = adjOfIsoRight adj e') : e = e' := by
  have hu : adj.unit ≫ f ◁ e.hom = adj.unit ≫ f ◁ e'.hom := congrArg Bicategory.Adjunction.unit h
  have key : ∀ x : g ⟶ g',
      x = (ρ_ g).inv ≫ g ◁ (adj.unit ≫ f ◁ x) ≫ (α_ g f g').inv ≫ adj.counit ▷ g' ≫ (λ_ g').hom := by
    intro x
    have ht : g ◁ adj.unit ⊗≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv := adj.right_triangle
    calc x = (ρ_ g).inv ≫ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (λ_ g).hom ≫ x := by simp
      _ = (ρ_ g).inv ≫ (g ◁ adj.unit ⊗≫ adj.counit ▷ g) ≫ (λ_ g).hom ≫ x := by rw [ht]
      _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ (adj.counit ▷ g ≫ 𝟙 _ ◁ x) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ ((g ≫ f) ◁ x ≫ adj.counit ▷ g') ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
      _ = _ := by bicategory
  ext
  calc e.hom = (ρ_ g).inv ≫ g ◁ (adj.unit ≫ f ◁ e.hom) ≫ (α_ g f g').inv ≫ adj.counit ▷ g' ≫ (λ_ g').hom := key _
    _ = (ρ_ g).inv ≫ g ◁ (adj.unit ≫ f ◁ e'.hom) ≫ (α_ g f g').inv ≫ adj.counit ▷ g' ≫ (λ_ g').hom := by rw [hu]
    _ = e'.hom := (key _).symm

/-- Generic: a transport equation read backwards. -/
theorem adjOfIso_symm_eq {a b : B} {f f' : a ⟶ b} {g g' : b ⟶ a} {X : f ⊣ g} {Y : f' ⊣ g'} {e : f ≅ f'} {e' : g ≅ g'}
    (h : Y = adjOfIsoRight (adjOfIsoLeft X e) e') : X = adjOfIsoRight (adjOfIsoLeft Y e.symm) e'.symm := by
  rw [h]
  simp only [adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans, Iso.self_symm_id, adjOfIsoLeft_refl,
    adjOfIsoRight_refl]

/-- Generic: the interchange of whiskered isomorphisms on two strands (`whisker_exchange`). -/
theorem whiskerLeftIso_trans_whiskerRightIso {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c} (η : f ≅ g) (θ : h ≅ i) :
    whiskerLeftIso f θ ≪≫ whiskerRightIso η i = whiskerRightIso η h ≪≫ whiskerLeftIso g θ := by
  ext
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, whisker_exchange]

/-- Generic: a transport is determined by its two isomorphisms. -/
theorem adjOfIso_congr {a b : B} {f f' : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) {e e₁ : f ≅ f'} {e' e₁' : g ≅ g'}
    (h : e = e₁) (h' : e' = e₁') :
    adjOfIsoRight (adjOfIsoLeft adj e) e' = adjOfIsoRight (adjOfIsoLeft adj e₁) e₁' := by
  rw [h, h']

variable {C : Type u'} [Bicategory.{w', v'} C] (F : B ⥤ᵖ C)

/-- Generic: a pseudofunctor carries the transport along an isomorphism of left adjoints to the transport along its image. -/
theorem mapAdjunction_adjOfIsoLeft {a b : B} {f f' : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (e : f ≅ f') :
    F.mapAdjunction (adjOfIsoLeft adj e) = adjOfIsoLeft (F.mapAdjunction adj) (F.map₂Iso e) := by
  apply Adjunction.ext_of_counit
  simp only [Pseudofunctor.mapAdjunction_counit, adjOfIsoLeft, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    PrelaxFunctor.map₂Iso_inv, Category.assoc, Iso.inv_hom_id_assoc]

/-- Generic: a pseudofunctor carries the transport along an isomorphism of right adjoints to the transport along its image. -/
theorem mapAdjunction_adjOfIsoRight {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (e : g ≅ g') :
    F.mapAdjunction (adjOfIsoRight adj e) = adjOfIsoRight (F.mapAdjunction adj) (F.map₂Iso e) := by
  apply Adjunction.ext_of_counit
  simp only [Pseudofunctor.mapAdjunction_counit, adjOfIsoRight, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    PrelaxFunctor.map₂Iso_inv, Category.assoc, Iso.inv_hom_id_assoc]

/-- Generic: a pseudofunctor on the identity adjunction is the identity adjunction transported along its unit constraint. -/
theorem mapAdjunction_id_eq (a : B) :
    F.mapAdjunction (Bicategory.Adjunction.id a) =
      adjOfIsoRight (adjOfIsoLeft (Bicategory.Adjunction.id (F.obj a)) (F.mapId a).symm) (F.mapId a).symm := by
  apply Adjunction.ext_of_counit
  simp only [Pseudofunctor.mapAdjunction_counit, adjOfIsoLeft, adjOfIsoRight, Bicategory.Adjunction.id, Iso.symm_inv,
    Pseudofunctor.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← rightUnitor_naturality, ← Category.assoc, whisker_exchange, Category.assoc]

end Transports₂

section TensorRightTransports

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] (W : B)

/-- `− ⊗ W` on a transport along an isomorphism of left adjoints, with the 1-cells written as `⊗ₘ`. -/
theorem tensorRight_mapAdjunction_adjOfIsoLeft {a b : B} {f f' : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (e : f ≅ f') :
    (tensorRight W).mapAdjunction (adjOfIsoLeft adj e) =
      @adjOfIsoLeft B _ (a ⊗ W) (b ⊗ W) (f ⊗ₘ 𝟙 W) (f' ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W) ((tensorRight W).mapAdjunction adj)
        ((tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W)))) :=
  mapAdjunction_adjOfIsoLeft (tensorRight W) adj e

/-- `− ⊗ W` on a transport along an isomorphism of right adjoints, with the 1-cells written as `⊗ₘ`. -/
theorem tensorRight_mapAdjunction_adjOfIsoRight {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (e : g ≅ g') :
    (tensorRight W).mapAdjunction (adjOfIsoRight adj e) =
      @adjOfIsoRight B _ (a ⊗ W) (b ⊗ W) (f ⊗ₘ 𝟙 W) (g ⊗ₘ 𝟙 W) (g' ⊗ₘ 𝟙 W) ((tensorRight W).mapAdjunction adj)
        ((tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W)))) :=
  mapAdjunction_adjOfIsoRight (tensorRight W) adj e

/-- `− ⊗ W` on the identity dual pair: the identity dual pair at `a ⊗ W` transported along the unit constraint of `⊗`. -/
theorem tensorRight_mapAdjunction_id_eq (a : B) :
    (tensorRight W).mapAdjunction (Bicategory.Adjunction.id a) =
      @adjOfIsoRight B _ (a ⊗ W) (a ⊗ W) (𝟙 a ⊗ₘ 𝟙 W) (𝟙 (a ⊗ W)) (𝟙 a ⊗ₘ 𝟙 W)
        (@adjOfIsoLeft B _ (a ⊗ W) (a ⊗ W) (𝟙 (a ⊗ W)) (𝟙 a ⊗ₘ 𝟙 W) (𝟙 (a ⊗ W)) (Bicategory.Adjunction.id (a ⊗ W))
          ((tensorFun B).mapId (a, W)).symm)
        ((tensorFun B).mapId (a, W)).symm := by
  rw [mapAdjunction_id_eq, tensorRight_mapId]
  rfl

end TensorRightTransports

end TwoDualizableData

end Cattrace
