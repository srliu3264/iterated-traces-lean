import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# The slot bricks at the closed slot, part `Syllepsis`: the syllepsis of a bundle split by the hexagons (L1a)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (a36fb's L1a).

The sylleptic axiom (3) of `Cattrace.SyllepticMonoidalBicategory` (`syllepsis_hexS`, Stay's "interaction of the syllepsis with
the (2,1) braiding") is stated in Stay's mate form: `S_{X,Y,Z}` equals the full reversal `R^•_{Z,X,Y}` of the hexagon `R` with
`b^•` in place of `b`, conjugated by the mates `v = syllepsisMate : b_{A,B} ≅ b^•_{B,A}`. The generated necklace programs use
the component form `ν = syllepsis : b_{A,B} ⊙ b_{B,A} ≅ 𝟙` and the variations `hexRVar₁`, `hexSVar₁` of the hexagons, so the
axiom is de-mated here:

* `syllepsisMate_demate`: `(v_{X,Y} ▷ b_{Y,X}) ; ε_{Y,X} = ν_{X,Y}` (the triangle identity of `b`);
* `fullMate_whiskerRight_demate`: a full reversal `Γ^•` (`fullMate`) satisfies `(Γ^• ▷ F) ; (G' ◁ Γ) ; ε_G = ε_F` as soon as the
  target composite has the triangle identity; `adjOfTriangle`, `compUnit₂_left_triangle`, `whiskerLeftEquiv_left_triangle`,
  `whiskerRightEquiv_left_triangle`, `hexRTgt_left_triangle` supply it for the composites of adjoint equivalences the hexagons
  are built from (Mathlib's `Adjunction.comp` and `Pseudofunctor.mapAdjunction` on `⊗`); `compCounit₂_conj` converts the
  inverse factors of a composite counit;
* `syllepsis_tensor_left` (L1a): in the hexagon frame, `ν_{u⊗t,Z}` (`bundleSyllepsisFrame`) equals the hexagon `S_{u,t,Z}`
  splitting `b_{u⊗t,Z}`, the hexagon `R_{Z,u,t}` splitting `b_{Z,u⊗t}`, and the syllepses `ν_{u,Z}`, `ν_{t,Z}` of the single
  strands (`strandsSyllepsisFrame`): the input of the Ξ-stretch squares of `gamma1Slot_eq` (a pair jumping under the two
  strands of a source against the source carried across its crossing), where two single jumps carry two syllepses and the
  bundle one. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

/-- The triangle identity of the braiding's adjoint equivalence at `(X, Y)`, in the explicit form
`(η_{X,Y} ▷ b_{X,Y}) ; a° ; (b_{X,Y} ◁ ε_{X,Y}) = l° ; r°⁻¹` (Mathlib's `left_triangle` of the component equivalence). -/
theorem braid_left_triangle (X Y : B) :
    (braidUnit X Y).hom ▷ braid X Y ≫ (α_ _ _ _).hom ≫ braid X Y ◁ (braidCounit X Y).hom =
      (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv := by
  exact (Pseudofunctor.AdjEquiv.app (braidEquiv B) (X, Y)).adj.left_triangle_explicit

/-- De-mating Stay's `v_{X,Y} : b_{X,Y} ≅ b^•_{Y,X}` (`syllepsisMate`) along the counit of `b_{Y,X}` gives back the
component `ν_{X,Y}` of the syllepsis: `(v_{X,Y} ▷ b_{Y,X}) ; ε_{Y,X} = ν_{X,Y}`. -/
theorem syllepsisMate_demate (X Y : B) :
    (syllepsisMate X Y).hom ▷ braid Y X ≫ (braidCounit Y X).hom = (syllepsis X Y).hom := by
  simp only [syllepsisMate, varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Bicategory.comp_whiskerRight]
  calc _ = (ρ_ (braid X Y)).inv ▷ braid Y X ≫ (braid X Y ◁ (braidUnit Y X).hom) ▷ braid Y X ≫
        (α_ (braid X Y) (braid Y X) (braidInv Y X)).inv ▷ braid Y X ≫
        (α_ (braid X Y ≫ braid Y X) (braidInv Y X) (braid Y X)).hom ≫
        ((braid X Y ≫ braid Y X) ◁ (braidCounit Y X).hom ≫ (syllepsis X Y).hom ▷ 𝟙 _) ≫ (ρ_ _).hom := by
        rw [whisker_exchange]; bicategory
    _ = (ρ_ (braid X Y)).inv ▷ braid Y X ≫ (α_ (braid X Y) (𝟙 _) (braid Y X)).hom ≫
        braid X Y ◁ ((braidUnit Y X).hom ▷ braid Y X ≫ (α_ _ _ _).hom ≫ braid Y X ◁ (braidCounit Y X).hom) ≫
        (α_ (braid X Y) (braid Y X) (𝟙 _)).inv ≫ (ρ_ _).hom ≫ (syllepsis X Y).hom := by
        bicategory
    _ = (syllepsis X Y).hom := by
        rw [braid_left_triangle]; bicategory

end BraidedMonoidalBicategory

section FullMate

variable {C : Type u} [Bicategory.{w, v} C] {X Y : C}

/-- De-mating a full reversal (`MonoidalBicategory.fullMate`): for `Γ : F ≅ G` between composites of adjoint
equivalences `F, G : X → Y` with adjoint inverses `F', G'`, counit `εF` of `F`, unit `ηG` and counit `εG` of `G`
satisfying the triangle identity, `(Γ^• ▷ F) ; (G' ◁ Γ) ; εG = εF` as 2-cells `F' ⊙ F ⟶ 𝟙`: the full reversal is the
mate of `Γ`. -/
theorem fullMate_whiskerRight_demate {F G : X ⟶ Y} {F' G' : Y ⟶ X} (εF : F' ≫ F ≅ 𝟙 Y)
    (ηG : 𝟙 X ≅ G ≫ G') (εG : G' ≫ G ≅ 𝟙 Y)
    (tri : ηG.hom ▷ G ≫ (α_ G G' G).hom ≫ G ◁ εG.hom = (λ_ G).hom ≫ (ρ_ G).inv) (Γ : F ≅ G) :
    (fullMate εF ηG Γ).hom ▷ F ≫ G' ◁ Γ.hom ≫ εG.hom = εF.hom := by
  rw [← whisker_exchange_assoc]
  -- the counit `εG` past `εF ▷ G'` and `(F' ◁ Γ⁻¹) ▷ G'`, which act on the other factors
  have h1 : (εF.hom ▷ G') ▷ G ≫ (λ_ G').hom ▷ G ≫ εG.hom =
      (α_ (F' ≫ F) G' G).hom ≫ (F' ≫ F) ◁ εG.hom ≫ (ρ_ (F' ≫ F)).hom ≫ εF.hom := by
    calc _ = (α_ (F' ≫ F) G' G).hom ≫ (εF.hom ▷ (G' ≫ G) ≫ 𝟙 Y ◁ εG.hom) ≫ (λ_ (𝟙 Y)).hom := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  have h2 : ((F' ◁ Γ.inv) ▷ G') ▷ G ≫ (α_ (F' ≫ F) G' G).hom ≫ (F' ≫ F) ◁ εG.hom =
      (α_ (F' ≫ G) G' G).hom ≫ (F' ≫ G) ◁ εG.hom ≫ (F' ◁ Γ.inv) ▷ 𝟙 Y := by
    calc _ = (α_ (F' ≫ G) G' G).hom ≫ ((F' ◁ Γ.inv) ▷ (G' ≫ G) ≫ (F' ≫ F) ◁ εG.hom) := by bicategory
      _ = _ := by rw [← whisker_exchange]
  simp only [fullMate, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Bicategory.comp_whiskerRight]
  rw [h1, reassoc_of% h2]
  -- the triangle identity of `G` under `F' ◁ −`
  have h3 : (F' ◁ ηG.hom) ▷ G ≫ (α_ F' G G').inv ▷ G ≫ (α_ (F' ≫ G) G' G).hom ≫ (F' ≫ G) ◁ εG.hom =
      (α_ F' (𝟙 X) G).hom ≫ F' ◁ (ηG.hom ▷ G ≫ (α_ G G' G).hom ≫ G ◁ εG.hom) ≫ (α_ F' G (𝟙 Y)).inv := by
    bicategory
  rw [reassoc_of% h3, tri]
  have h4 : (ρ_ F').inv ▷ G ≫ (α_ F' (𝟙 X) G).hom ≫ F' ◁ ((λ_ G).hom ≫ (ρ_ G).inv) ≫ (α_ F' G (𝟙 Y)).inv ≫
      (F' ◁ Γ.inv) ▷ 𝟙 Y ≫ (ρ_ (F' ≫ F)).hom = F' ◁ Γ.inv := by
    bicategory
  rw [reassoc_of% h4, ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
    Category.id_comp]

/-- An adjoint equivalence `(s, t, η, ε)` given with the explicit left triangle identity, as a Mathlib `Adjunction`
(the right triangle follows, `right_triangle_of_left_triangle`). -/
def adjOfTriangle {a b : C} {s : a ⟶ b} {t : b ⟶ a} (η : 𝟙 a ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 b)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) : s ⊣ t where
  unit := η.hom
  counit := ε.hom
  left_triangle := by
    have : leftZigzag η.hom ε.hom = η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom := by
      simp only [leftZigzag, bicategoricalComp]; bicategory
    rw [this, tri]
  right_triangle := by
    apply right_triangle_of_left_triangle η ε
    have : leftZigzag η.hom ε.hom = η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom := by
      simp only [leftZigzag, bicategoricalComp]; bicategory
    rw [this, tri]

/-- The composite `(s₁ ≫ s₂, t₂ ≫ t₁)` of two adjoint equivalences with `compUnit₂`, `compCounit₂` satisfies the left
triangle identity when its factors do (Mathlib's `Adjunction.comp`, the units and counits matched by coherence). -/
theorem compUnit₂_left_triangle {a b c : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b}
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c)
    (tri₁ : η₁.hom ▷ s₁ ≫ (α_ s₁ t₁ s₁).hom ≫ s₁ ◁ ε₁.hom = (λ_ s₁).hom ≫ (ρ_ s₁).inv)
    (tri₂ : η₂.hom ▷ s₂ ≫ (α_ s₂ t₂ s₂).hom ≫ s₂ ◁ ε₂.hom = (λ_ s₂).hom ≫ (ρ_ s₂).inv) :
    (compUnit₂ η₁ η₂).hom ▷ (s₁ ≫ s₂) ≫ (α_ (s₁ ≫ s₂) (t₂ ≫ t₁) (s₁ ≫ s₂)).hom ≫
        (s₁ ≫ s₂) ◁ (compCounit₂ ε₁ ε₂).hom = (λ_ (s₁ ≫ s₂)).hom ≫ (ρ_ (s₁ ≫ s₂)).inv := by
  have h := (Bicategory.Adjunction.comp (adjOfTriangle η₁ ε₁ tri₁) (adjOfTriangle η₂ ε₂ tri₂)).left_triangle_explicit
  have hu : (compUnit₂ η₁ η₂).hom = Bicategory.Adjunction.compUnit (adjOfTriangle η₁ ε₁ tri₁) (adjOfTriangle η₂ ε₂ tri₂) := by
    simp only [compUnit₂, Bicategory.Adjunction.compUnit, adjOfTriangle, bicategoricalComp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hc : (compCounit₂ ε₁ ε₂).hom = Bicategory.Adjunction.compCounit (adjOfTriangle η₁ ε₁ tri₁) (adjOfTriangle η₂ ε₂ tri₂) := by
    simp only [compCounit₂, Bicategory.Adjunction.compCounit, adjOfTriangle, bicategoricalComp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [hu, hc]
  simpa [Bicategory.Adjunction.comp] using h

/-- `compCounit₂` with the inverse factors converted: `compCounit₂ ((φ₁ ▷ s₁) ; ε₁) ((φ₂ ▷ s₂) ; ε₂)` is the conversions
`(φ₂ ▷ t₁') ; (t₂ ◁ φ₁)` of `t₂' ≫ t₁'` followed by `compCounit₂ ε₁ ε₂`. -/
theorem compCounit₂_conj {a b c : C} {s₁ : a ⟶ b} {t₁ t₁' : b ⟶ a} {s₂ : b ⟶ c} {t₂ t₂' : c ⟶ b}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) (φ₁ : t₁' ≅ t₁) (φ₂ : t₂' ≅ t₂) :
    (compCounit₂ (whiskerRightIso φ₁ s₁ ≪≫ ε₁) (whiskerRightIso φ₂ s₂ ≪≫ ε₂)).hom =
      (φ₂.hom ▷ t₁' ≫ t₂ ◁ φ₁.hom) ▷ (s₁ ≫ s₂) ≫ (compCounit₂ ε₁ ε₂).hom := by
  simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [whisker_exchange_assoc]
  bicategory

/-- `compCounit₂_conj` with only the second counit converted. -/
theorem compCounit₂_conj_right {a b c : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ t₂' : c ⟶ b}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) (φ₂ : t₂' ≅ t₂) :
    (compCounit₂ ε₁ (whiskerRightIso φ₂ s₂ ≪≫ ε₂)).hom =
      (φ₂.hom ▷ t₁) ▷ (s₁ ≫ s₂) ≫ (compCounit₂ ε₁ ε₂).hom := by
  simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [whisker_exchange_assoc]
  bicategory

end FullMate

section Whiskered

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

open MonoidalBicategory

/-- The adjoint equivalence `(𝟙 X ×ₘ s, 𝟙 X ×ₘ t)` of `B × B` from one of `B` (the identity adjunction on `𝟙 X` with the
unitor cells on the first coordinate). -/
def adjProdLeft (X : B) {Y Z : B} {s : Y ⟶ Z} {t : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 Z)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) :
    (𝟙 X ×ₘ s) ⊣ (𝟙 X ×ₘ t) :=
  adjOfTriangle (Iso.prod (λ_ (𝟙 X)).symm η) (Iso.prod (λ_ (𝟙 X)) ε) (by
    refine Prod.ext ?_ ?_
    · simp only [prod_comp, Iso.prod_hom, Iso.symm_hom]
      simp
    · simpa using tri)

/-- The left triangle identity of the whiskered adjoint equivalence `(U_X ⊗ s, U_X ⊗ t)` with the unit and counit
`whiskerLeftEquivUnit`, `whiskerLeftEquivCounit`: the pseudofunctor `⊗` carries the adjunction `adjProdLeft`
(`Pseudofunctor.mapAdjunction`), whose unit and counit are these cells. -/
theorem whiskerLeftEquiv_left_triangle (X : B) {Y Z : B} {s : Y ⟶ Z} {t : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ t)
    (ε : t ≫ s ≅ 𝟙 Z) (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) :
    (whiskerLeftEquivUnit X η).hom ▷ (𝟙 X ⊗ₘ s) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ s) ◁ (whiskerLeftEquivCounit X ε).hom =
      (λ_ (𝟙 X ⊗ₘ s)).hom ≫ (ρ_ (𝟙 X ⊗ₘ s)).inv := by
  have h := ((tensorFun B).mapAdjunction (adjProdLeft X η ε tri)).left_triangle_explicit
  have hu : (whiskerLeftEquivUnit X η).hom = ((tensorFun B).mapAdjunction (adjProdLeft X η ε tri)).unit := by
    simp only [whiskerLeftEquivUnit, tensorLeftComp, Pseudofunctor.mapAdjunction_unit, adjProdLeft, adjOfTriangle,
      Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
      Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    rw [← PrelaxFunctor.map₂_comp_assoc,
      show (𝟙 (𝟙 X) ×ₘ η.hom) ≫ ((λ_ (𝟙 X)).inv ×ₘ 𝟙 (s ≫ t)) = (λ_ (𝟙 X)).inv ×ₘ η.hom from
        Prod.ext (by simp) (by simp)]
  have hc : (whiskerLeftEquivCounit X ε).hom = ((tensorFun B).mapAdjunction (adjProdLeft X η ε tri)).counit := by
    simp only [whiskerLeftEquivCounit, tensorLeftComp, Pseudofunctor.mapAdjunction_counit, adjProdLeft, adjOfTriangle,
      Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
    rw [← PrelaxFunctor.map₂_comp_assoc,
      show ((λ_ (𝟙 X)).hom ×ₘ 𝟙 (t ≫ s)) ≫ (𝟙 (𝟙 X) ×ₘ ε.hom) = (λ_ (𝟙 X)).hom ×ₘ ε.hom from
        Prod.ext (by simp) (by simp)]
  rw [hu, hc]
  exact h

/-- The adjoint equivalence `(s ×ₘ 𝟙 W, t ×ₘ 𝟙 W)` of `B × B` from one of `B`. -/
def adjProdRight {Y Z : B} {s : Y ⟶ Z} {t : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 Z)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) (W : B) :
    (s ×ₘ 𝟙 W) ⊣ (t ×ₘ 𝟙 W) :=
  adjOfTriangle (Iso.prod η (λ_ (𝟙 W)).symm) (Iso.prod ε (λ_ (𝟙 W))) (by
    refine Prod.ext ?_ ?_
    · simpa using tri
    · simp only [prod_comp, Iso.prod_hom, Iso.symm_hom]
      simp)

/-- The left triangle identity of the whiskered adjoint equivalence `(s ⊗ U_W, t ⊗ U_W)` with `whiskerRightEquivUnit`,
`whiskerRightEquivCounit`. -/
theorem whiskerRightEquiv_left_triangle {Y Z : B} {s : Y ⟶ Z} {t : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 Z)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) (W : B) :
    (whiskerRightEquivUnit η W).hom ▷ (s ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫ (s ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit ε W).hom =
      (λ_ (s ⊗ₘ 𝟙 W)).hom ≫ (ρ_ (s ⊗ₘ 𝟙 W)).inv := by
  have h := ((tensorFun B).mapAdjunction (adjProdRight η ε tri W)).left_triangle_explicit
  have hu : (whiskerRightEquivUnit η W).hom = ((tensorFun B).mapAdjunction (adjProdRight η ε tri W)).unit := by
    simp only [whiskerRightEquivUnit, tensorRightComp, Pseudofunctor.mapAdjunction_unit, adjProdRight, adjOfTriangle,
      Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
      Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    rw [← PrelaxFunctor.map₂_comp_assoc,
      show (η.hom ×ₘ 𝟙 (𝟙 W)) ≫ (𝟙 (s ≫ t) ×ₘ (λ_ (𝟙 W)).inv) = η.hom ×ₘ (λ_ (𝟙 W)).inv from
        Prod.ext (by simp) (by simp)]
  have hc : (whiskerRightEquivCounit ε W).hom = ((tensorFun B).mapAdjunction (adjProdRight η ε tri W)).counit := by
    simp only [whiskerRightEquivCounit, tensorRightComp, Pseudofunctor.mapAdjunction_counit, adjProdRight, adjOfTriangle,
      Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
    rw [← PrelaxFunctor.map₂_comp_assoc,
      show (𝟙 (t ≫ s) ×ₘ (λ_ (𝟙 W)).hom) ≫ (ε.hom ×ₘ 𝟙 (𝟙 W)) = ε.hom ×ₘ (λ_ (𝟙 W)).hom from
        Prod.ext (by simp) (by simp)]
  rw [hu, hc]
  exact h

end Whiskered


namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section AssocLeftTriangle

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The triangle identity of the associator's adjoint equivalence at `(X, Y, Z)`, explicit form. -/
theorem assoc_left_triangle (X Y Z : B) :
    (assocUnit X Y Z).hom ▷ assoc X Y Z ≫ (α_ _ _ _).hom ≫ assoc X Y Z ◁ (assocCounit X Y Z).hom =
      (λ_ (assoc X Y Z)).hom ≫ (ρ_ (assoc X Y Z)).inv :=
  (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).adj.left_triangle_explicit

end AssocLeftTriangle

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

/-- The unit of the target composite `hexRTgt X Y Z = (b_{X,Y} ⊗ Z) ⊙ a ⊙ (Y ⊗ b_{X,Z})` of the hexagon `R`, as `hexRRev`
uses it (`compUnit₂` of the whiskered and the associator units). -/
abbrev hexRTgtUnit (X Y Z : B) :=
  compUnit₂ (whiskerRightEquivUnit (braidUnit X Y) Z)
    (compUnit₂ (assocUnit Y X Z) (whiskerLeftEquivUnit Y (braidUnit X Z)))

/-- The matching counit of `hexRTgt X Y Z` (`compCounit₂` of the whiskered and the associator counits). -/
abbrev hexRTgtCounit (X Y Z : B) :=
  compCounit₂ (whiskerRightEquivCounit (braidCounit X Y) Z)
    (compCounit₂ (assocCounit Y X Z) (whiskerLeftEquivCounit Y (braidCounit X Z)))

/-- `hexRTgt X Y Z` with `hexRTgtUnit`, `hexRTgtCounit` satisfies the left triangle identity. -/
theorem hexRTgt_left_triangle (X Y Z : B) :
    (hexRTgtUnit X Y Z).hom ▷ hexRTgt X Y Z ≫ (α_ _ _ _).hom ≫ hexRTgt X Y Z ◁ (hexRTgtCounit X Y Z).hom =
      (λ_ (hexRTgt X Y Z)).hom ≫ (ρ_ (hexRTgt X Y Z)).inv :=
  compUnit₂_left_triangle _ _ _ _
    (whiskerRightEquiv_left_triangle (braidUnit X Y) (braidCounit X Y) (braid_left_triangle X Y) Z)
    (compUnit₂_left_triangle _ _ _ _ (assoc_left_triangle Y X Z)
      (whiskerLeftEquiv_left_triangle Y (braidUnit X Z) (braidCounit X Z) (braid_left_triangle X Z)))

/-- The syllepsis of the bundle `u ⊗ t` against `Z` in the hexagon frame: `hexSSrc u t Z ⊙ hexRSrc Z u t ≅ 𝟙`, the
counits of the two associators and `ν_{u⊗t,Z}` in the middle. -/
def bundleSyllepsisFrame (u t Z : B) : hexSSrc u t Z ≫ hexRSrc Z u t ≅ 𝟙 (u ⊗ (t ⊗ Z)) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (assocCounit Z u t) (compCounit₂ (syllepsis (u ⊗ t) Z) (assocCounit u t Z))

/-- The syllepses of the single strands `u`, `t` against `Z` in the hexagon frame: `hexSTgt u t Z ⊙ hexRTgt Z u t ≅ 𝟙`,
`ν_{u,Z} ⊗ U_t`, the associator's counit and `U_u ⊗ ν_{t,Z}`. -/
def strandsSyllepsisFrame (u t Z : B) : hexSTgt u t Z ≫ hexRTgt Z u t ≅ 𝟙 (u ⊗ (t ⊗ Z)) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerRightEquivCounit (syllepsis u Z) t)
      (compCounit₂ (assocCounit u Z t) (whiskerLeftEquivCounit u (syllepsis t Z)))

/-- Stay's `v_{t,Z}` under `U_u ⊗ −` composed with the whiskered counit of `b_{Z,t}` is the whiskered syllepsis
(`syllepsisMate_demate` inside `⊗`). -/
theorem whiskerLeftEquivCounit_syllepsisMate (u t Z : B) :
    (tensorLeftIso₁₁ u (syllepsisMate t Z)).hom ▷ (𝟙 u ⊗ₘ braid Z t) ≫
        (whiskerLeftEquivCounit u (braidCounit Z t)).hom = (whiskerLeftEquivCounit u (syllepsis t Z)).hom := by
  have nat : (tensorFun B).map₂ (𝟙 (𝟙 u) ×ₘ (syllepsisMate t Z).hom) ▷ (𝟙 u ⊗ₘ braid Z t) ≫
      ((tensorFun B).mapComp (𝟙 u ×ₘ braidInv Z t) (𝟙 u ×ₘ braid Z t)).inv =
      ((tensorFun B).mapComp (𝟙 u ×ₘ braid t Z) (𝟙 u ×ₘ braid Z t)).inv ≫
        (tensorFun B).map₂ ((𝟙 (𝟙 u) ×ₘ (syllepsisMate t Z).hom) ▷ (𝟙 u ×ₘ braid Z t)) := by
    rw [(tensorFun B).map₂_whisker_right, Iso.inv_hom_id_assoc]
  simp only [whiskerLeftEquivCounit, tensorLeftComp, tensorLeftIso₁₁, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [reassoc_of% nat, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc,
    ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simpa using syllepsisMate_demate t Z)

/-- Stay's `v_{u,Z}` under `− ⊗ U_t` composed with the whiskered counit of `b_{Z,u}` is the whiskered syllepsis. -/
theorem whiskerRightEquivCounit_syllepsisMate (u t Z : B) :
    (tensorRightIso₁₁ (syllepsisMate u Z) t).hom ▷ (braid Z u ⊗ₘ 𝟙 t) ≫
        (whiskerRightEquivCounit (braidCounit Z u) t).hom = (whiskerRightEquivCounit (syllepsis u Z) t).hom := by
  have nat : (tensorFun B).map₂ ((syllepsisMate u Z).hom ×ₘ 𝟙 (𝟙 t)) ▷ (braid Z u ⊗ₘ 𝟙 t) ≫
      ((tensorFun B).mapComp (braidInv Z u ×ₘ 𝟙 t) (braid Z u ×ₘ 𝟙 t)).inv =
      ((tensorFun B).mapComp (braid u Z ×ₘ 𝟙 t) (braid Z u ×ₘ 𝟙 t)).inv ≫
        (tensorFun B).map₂ (((syllepsisMate u Z).hom ×ₘ 𝟙 (𝟙 t)) ▷ (braid Z u ×ₘ 𝟙 t)) := by
    rw [(tensorFun B).map₂_whisker_right, Iso.inv_hom_id_assoc]
  simp only [whiskerRightEquivCounit, tensorRightComp, tensorRightIso₁₁, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [reassoc_of% nat, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc,
    ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simpa using syllepsisMate_demate u Z) (by simp)

/-- `whiskerLeftEquivCounit_syllepsisMate` as isomorphisms. -/
theorem whiskerLeftEquivCounit_syllepsis_eq (u t Z : B) :
    whiskerLeftEquivCounit u (syllepsis t Z) =
      whiskerRightIso (tensorLeftIso₁₁ u (syllepsisMate t Z)) (𝟙 u ⊗ₘ braid Z t) ≪≫
        whiskerLeftEquivCounit u (braidCounit Z t) :=
  Iso.ext (by simpa using (whiskerLeftEquivCounit_syllepsisMate u t Z).symm)

/-- `whiskerRightEquivCounit_syllepsisMate` as isomorphisms. -/
theorem whiskerRightEquivCounit_syllepsis_eq (u t Z : B) :
    whiskerRightEquivCounit (syllepsis u Z) t =
      whiskerRightIso (tensorRightIso₁₁ (syllepsisMate u Z) t) (braid Z u ⊗ₘ 𝟙 t) ≪≫
        whiskerRightEquivCounit (braidCounit Z u) t :=
  Iso.ext (by simpa using (whiskerRightEquivCounit_syllepsisMate u t Z).symm)

end BraidedMonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- **(L1a) The syllepsis of a bundle against a strand, split by the hexagons** (the sylleptic axiom (3) `syllepsis_hexS`
de-mated): `ν_{u⊗t,Z}` in the hexagon frame equals the hexagon `S_{u,t,Z}` (splitting `b_{u⊗t,Z}`), the hexagon `R_{Z,u,t}`
(splitting `b_{Z,u⊗t}`) and the syllepses `ν_{u,Z}`, `ν_{t,Z}` of the single strands. -/
theorem syllepsis_tensor_left (u t Z : B) :
    (hexS u t Z).hom ▷ hexRSrc Z u t ≫ hexSTgt u t Z ◁ (hexR Z u t).hom ≫ (strandsSyllepsisFrame u t Z).hom =
      (bundleSyllepsisFrame u t Z).hom := by
  -- the pieces of the axiom
  set A := assocInv u t Z ◁ ((syllepsisMate (u ⊗ t) Z).hom ▷ assocInv Z u t) with hA_def
  set V₁ := (tensorLeftIso₁₁ u (syllepsisMate t Z).symm).hom ▷ (assocInv u Z t ≫ (braidInv Z u ⊗ₘ 𝟙 t)) with hV₁
  set V₂ := (𝟙 u ⊗ₘ braid t Z) ◁ assocInv u Z t ◁ (tensorRightIso₁₁ (syllepsisMate u Z).symm t).hom with hV₂
  set M := fullMate (compCounit₂ (assocCounit Z u t) (compCounit₂ (braidCounit Z (u ⊗ t)) (assocCounit u t Z)))
    (hexRTgtUnit Z u t) (hexR Z u t) with hM
  have ax : (hexS u t Z).hom = A ≫ ((α_ _ _ _).inv ≫ M.hom ≫ (α_ _ _ _).hom) ≫ V₁ ≫ V₂ :=
    SyllepticMonoidalBicategory.syllepsis_hexS u t Z
  -- (i) the conversions `V₁ V₂` of the single crossings pass `hexR` by the interchange law
  have hx : ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexRSrc Z u t ≫ hexSTgt u t Z ◁ (hexR Z u t).hom =
      (((𝟙 u ⊗ₘ braidInv Z t) ≫ assocInv u Z t) ≫ (braidInv Z u ⊗ₘ 𝟙 t)) ◁ (hexR Z u t).hom ≫
        ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexRTgt Z u t := (whisker_exchange _ _).symm
  -- (ii) the single syllepses in the frame are the counits of `hexRTgt` after the conversions
  have hV : ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexRTgt Z u t ≫ (strandsSyllepsisFrame u t Z).hom =
      (hexRTgtCounit Z u t).hom := by
    have inner : compCounit₂ (assocCounit u Z t) (whiskerLeftEquivCounit u (syllepsis t Z)) =
        whiskerRightIso (whiskerRightIso (tensorLeftIso₁₁ u (syllepsisMate t Z)) (assocInv u Z t)) _ ≪≫
          compCounit₂ (assocCounit u Z t) (whiskerLeftEquivCounit u (braidCounit Z t)) := by
      ext
      rw [whiskerLeftEquivCounit_syllepsis_eq, compCounit₂_conj_right]
      simp
    simp only [strandsSyllepsisFrame, inner, whiskerRightEquivCounit_syllepsis_eq, Iso.trans_hom,
      whiskerRightIso_hom, Iso.symm_hom]
    rw [compCounit₂_conj]
    simp only [hV₁, hV₂, hexRTgtCounit, whiskerRightIso_hom, Category.assoc, Bicategory.comp_whiskerRight]
    -- the conversions `V₁ V₂` (to `b`) and their inverses in the frame (back to `b^•`) cancel
    have e₁ : (tensorLeftIso₁₁ u (syllepsisMate t Z).symm).hom = (tensorLeftIso₁₁ u (syllepsisMate t Z)).inv := by
      simp [tensorLeftIso₁₁]
    have e₂ : (tensorRightIso₁₁ (syllepsisMate u Z).symm t).hom = (tensorRightIso₁₁ (syllepsisMate u Z) t).inv := by
      simp [tensorRightIso₁₁]
    have cancel : (α_ (𝟙 u ⊗ₘ braidInv Z t) (assocInv u Z t) (braidInv Z u ⊗ₘ 𝟙 t)).hom ≫
        (tensorLeftIso₁₁ u (syllepsisMate t Z).symm).hom ▷ (assocInv u Z t ≫ (braidInv Z u ⊗ₘ 𝟙 t)) ≫
        ((𝟙 u ⊗ₘ braid t Z) ◁ assocInv u Z t ◁ (tensorRightIso₁₁ (syllepsisMate u Z).symm t).hom) ≫
        (α_ (𝟙 u ⊗ₘ braid t Z) (assocInv u Z t) (braid u Z ⊗ₘ 𝟙 t)).inv ≫
        (tensorLeftIso₁₁ u (syllepsisMate t Z)).hom ▷ assocInv u Z t ▷ (braid u Z ⊗ₘ 𝟙 t) ≫
        (((𝟙 u ⊗ₘ braidInv Z t) ≫ assocInv u Z t) ◁ (tensorRightIso₁₁ (syllepsisMate u Z) t).hom) = 𝟙 _ := by
      rw [e₁, e₂]
      calc _ = (α_ _ _ _).hom ≫
            (tensorLeftIso₁₁ u (syllepsisMate t Z)).inv ▷ (assocInv u Z t ≫ (braidInv Z u ⊗ₘ 𝟙 t)) ≫ (α_ _ _ _).inv ≫
            (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ (tensorRightIso₁₁ (syllepsisMate u Z) t).inv ≫
              (tensorLeftIso₁₁ u (syllepsisMate t Z)).hom ▷ assocInv u Z t ▷ (braid u Z ⊗ₘ 𝟙 t)) ≫
            (((𝟙 u ⊗ₘ braidInv Z t) ≫ assocInv u Z t) ◁ (tensorRightIso₁₁ (syllepsisMate u Z) t).hom) := by
            bicategory
        _ = (α_ _ _ _).hom ≫
            (tensorLeftIso₁₁ u (syllepsisMate t Z)).inv ▷ (assocInv u Z t ≫ (braidInv Z u ⊗ₘ 𝟙 t)) ≫ (α_ _ _ _).inv ≫
            (tensorLeftIso₁₁ u (syllepsisMate t Z)).hom ▷ assocInv u Z t ▷ (braidInv Z u ⊗ₘ 𝟙 t) ≫
            (((𝟙 u ⊗ₘ braidInv Z t) ≫ assocInv u Z t) ◁ (tensorRightIso₁₁ (syllepsisMate u Z) t).inv ≫
              ((𝟙 u ⊗ₘ braidInv Z t) ≫ assocInv u Z t) ◁ (tensorRightIso₁₁ (syllepsisMate u Z) t).hom) := by
            rw [whisker_exchange]; simp only [Category.assoc]
        _ = 𝟙 _ := by
            rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id,
              Bicategory.whiskerRight_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
              Iso.hom_inv_id_assoc, ← Bicategory.comp_whiskerRight, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
              Bicategory.id_whiskerRight, Bicategory.id_whiskerRight]
    calc _ = ((α_ (𝟙 u ⊗ₘ braidInv Z t) (assocInv u Z t) (braidInv Z u ⊗ₘ 𝟙 t)).hom ≫
            (tensorLeftIso₁₁ u (syllepsisMate t Z).symm).hom ▷ (assocInv u Z t ≫ (braidInv Z u ⊗ₘ 𝟙 t)) ≫
            ((𝟙 u ⊗ₘ braid t Z) ◁ assocInv u Z t ◁ (tensorRightIso₁₁ (syllepsisMate u Z).symm t).hom) ≫
            (α_ (𝟙 u ⊗ₘ braid t Z) (assocInv u Z t) (braid u Z ⊗ₘ 𝟙 t)).inv ≫
            (tensorLeftIso₁₁ u (syllepsisMate t Z)).hom ▷ assocInv u Z t ▷ (braid u Z ⊗ₘ 𝟙 t) ≫
            (((𝟙 u ⊗ₘ braidInv Z t) ≫ assocInv u Z t) ◁ (tensorRightIso₁₁ (syllepsisMate u Z) t).hom)) ▷
              hexRTgt Z u t ≫
          (compCounit₂ (whiskerRightEquivCounit (braidCounit Z u) t)
            (compCounit₂ (assocCounit u Z t) (whiskerLeftEquivCounit u (braidCounit Z t)))).hom := by
          simp only [Bicategory.comp_whiskerRight, Category.assoc]
      _ = _ := by rw [cancel, Bicategory.id_whiskerRight, Category.id_comp]
  -- (iii) the bundle syllepsis in the frame is the counit of `hexRSrc` after the conversion `A`
  have hA : A ▷ hexRSrc Z u t ≫ (α_ _ _ _).inv ▷ hexRSrc Z u t ≫
      (compCounit₂ (assocCounit Z u t) (compCounit₂ (braidCounit Z (u ⊗ t)) (assocCounit u t Z))).hom =
      (bundleSyllepsisFrame u t Z).hom := by
    simp only [bundleSyllepsisFrame, compCounit₂, hA_def, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    rw [← syllepsisMate_demate (u ⊗ t) Z]
    calc _ = (α_ _ _ _).inv ▷ hexRSrc Z u t ≫ (α_ _ _ _).hom ≫
          ((assocInv u t Z ◁ (syllepsisMate (u ⊗ t) Z).hom) ▷ (assocInv Z u t ≫ hexRSrc Z u t) ≫
            (assocInv u t Z ≫ braidInv Z (u ⊗ t)) ◁ ((α_ _ _ _).inv ≫ (assocCounit Z u t).hom ▷ _ ≫ (λ_ _).hom)) ≫
          (α_ _ _ _).hom ≫ assocInv u t Z ◁ ((α_ _ _ _).inv ≫ (braidCounit Z (u ⊗ t)).hom ▷ assoc u t Z ≫ (λ_ _).hom) ≫
          (assocCounit u t Z).hom := by
          bicategory
      _ = _ := by
          rw [← whisker_exchange]
          bicategory
  -- assembly
  have hP2 := fullMate_whiskerRight_demate
    (compCounit₂ (assocCounit Z u t) (compCounit₂ (braidCounit Z (u ⊗ t)) (assocCounit u t Z)))
    (hexRTgtUnit Z u t) (hexRTgtCounit Z u t) (hexRTgt_left_triangle Z u t) (hexR Z u t)
  rw [ax]
  calc _ = A ▷ hexRSrc Z u t ≫ (α_ _ _ _).inv ▷ hexRSrc Z u t ≫ M.hom ▷ hexRSrc Z u t ≫
        (((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexRSrc Z u t ≫ hexSTgt u t Z ◁ (hexR Z u t).hom) ≫
          (strandsSyllepsisFrame u t Z).hom := by
        simp only [Bicategory.comp_whiskerRight, Category.assoc]
    _ = A ▷ hexRSrc Z u t ≫ (α_ _ _ _).inv ▷ hexRSrc Z u t ≫ M.hom ▷ hexRSrc Z u t ≫
        (((𝟙 u ⊗ₘ braidInv Z t) ≫ assocInv u Z t) ≫ (braidInv Z u ⊗ₘ 𝟙 t)) ◁ (hexR Z u t).hom ≫
          (hexRTgtCounit Z u t).hom := by
        rw [hx, Category.assoc, hV]
    _ = _ := by rw [hP2, hA]

end BraidedMonoidalBicategory

end Cattrace
