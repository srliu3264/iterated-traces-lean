import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.VerticalMate

/-!
# The demate calculus (brick G of `pentRev_associahedron`, node lem_pentrev_associahedron; G3 hand UE, 2026-11-15)

Generic, in any bicategory. For 1-cells `F, G : X ⟶ Y` with adjoint inverses `F', G' : Y ⟶ X` and units `ηF : 𝟙 X ≅ F ≫ F'`, `ηG : 𝟙 X ≅ G ≫ G'`, a
2-cell `θ : F' ⟶ G'` and a 2-cell `θ' : G ⟶ F` are *demates* when `G ◁ θ ≫ ηG⁻¹ = θ' ▷ F' ≫ ηF⁻¹` (as 2-cells `G ≫ F' ⟶ 𝟙 X`); `θ` is then the full mate
of `θ'⁻¹` (`fullMate_whiskerLeft_demate`). The relation composes contravariantly (`demate_comp`), passes to a context letter on either side with the
`compUnit₂` units (`demate_whiskerLeft_ctx`, `demate_whiskerRight_ctx`; whisker exchanges only, no triangle law), and determines `θ` (`demate_injective`).
`compUnit₂_assoc_inv` regroups a three-letter nest. These are the glue of PLAN.md §1: the nine faces of `pentRev_associahedron` are demates of the
nine faces of the class axiom (bricks L1–L5), the context letters are added by the whisker lemmas, the composite is `demate_comp`, and the axiom in
inverse form (brick A) closes.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

section Demate

variable {C : Type u} [Bicategory.{w, v} C]

/-- Demates compose contravariantly: from `Dm(θ₁, θ₁')` (`F' → G'` against `G → F`) and `Dm(θ₂, θ₂')` (`G' → H'` against `H → G`),
`Dm(θ₁ ≫ θ₂, θ₂' ≫ θ₁')`. One `whisker_exchange`. -/
theorem demate_comp {X Y : C} {F G H : X ⟶ Y} {F' G' H' : Y ⟶ X}
    (ηF : 𝟙 X ≅ F ≫ F') (ηG : 𝟙 X ≅ G ≫ G') (ηH : 𝟙 X ≅ H ≫ H')
    {θ₁ : F' ⟶ G'} {θ₁' : G ⟶ F} {θ₂ : G' ⟶ H'} {θ₂' : H ⟶ G}
    (h₁ : G ◁ θ₁ ≫ ηG.inv = θ₁' ▷ F' ≫ ηF.inv) (h₂ : H ◁ θ₂ ≫ ηH.inv = θ₂' ▷ G' ≫ ηG.inv) :
    H ◁ (θ₁ ≫ θ₂) ≫ ηH.inv = (θ₂' ≫ θ₁') ▷ F' ≫ ηF.inv := by
  rw [whiskerLeft_comp, Category.assoc, h₂, ← Category.assoc, whisker_exchange θ₂' θ₁, Category.assoc, h₁,
    ← Category.assoc, ← comp_whiskerRight]

/-- A context letter `L` on the left of the a-words (`L'` on the right of the a•-words): `Dm(θ, θ')` gives `Dm(θ ▷ L', L ◁ θ')` with the
`compUnit₂ ηL −` units. Coherence and one `whisker_exchange`; no triangle law. -/
theorem demate_whiskerLeft_ctx {X Y Z : C} {L : Z ⟶ X} {L' : X ⟶ Z} (ηL : 𝟙 Z ≅ L ≫ L')
    {F G : X ⟶ Y} {F' G' : Y ⟶ X} (ηF : 𝟙 X ≅ F ≫ F') (ηG : 𝟙 X ≅ G ≫ G')
    {θ : F' ⟶ G'} {θ' : G ⟶ F} (h : G ◁ θ ≫ ηG.inv = θ' ▷ F' ≫ ηF.inv) :
    (L ≫ G) ◁ (θ ▷ L') ≫ (compUnit₂ ηL ηG).inv = (L ◁ θ') ▷ (F' ≫ L') ≫ (compUnit₂ ηL ηF).inv := by
  have e₁ : (L ≫ G) ◁ (θ ▷ L') ≫ (compUnit₂ ηL ηG).inv =
      (α_ L G (F' ≫ L')).hom ≫ L ◁ ((α_ G F' L').inv ≫ (G ◁ θ ≫ ηG.inv) ▷ L' ≫ (λ_ L').hom) ≫ ηL.inv := by
    simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      comp_whiskerRight, Category.assoc]
    bicategory
  have e₂ : (L ◁ θ') ▷ (F' ≫ L') ≫ (compUnit₂ ηL ηF).inv =
      (α_ L G (F' ≫ L')).hom ≫ L ◁ ((α_ G F' L').inv ≫ (θ' ▷ F' ≫ ηF.inv) ▷ L' ≫ (λ_ L').hom) ≫ ηL.inv := by
    simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      comp_whiskerRight, Category.assoc]
    bicategory
  rw [e₁, e₂, h]

/-- A context letter `R` on the right of the a-words (`R'` on the left of the a•-words): `Dm(θ, θ')` gives `Dm(R' ◁ θ, θ' ▷ R)` with the
`compUnit₂ − ηR` units. Coherence and two `whisker_exchange`s; no triangle law. -/
theorem demate_whiskerRight_ctx {X Y Z : C} {R : Y ⟶ Z} {R' : Z ⟶ Y} (ηR : 𝟙 Y ≅ R ≫ R')
    {F G : X ⟶ Y} {F' G' : Y ⟶ X} (ηF : 𝟙 X ≅ F ≫ F') (ηG : 𝟙 X ≅ G ≫ G')
    {θ : F' ⟶ G'} {θ' : G ⟶ F} (h : G ◁ θ ≫ ηG.inv = θ' ▷ F' ≫ ηF.inv) :
    (G ≫ R) ◁ (R' ◁ θ) ≫ (compUnit₂ ηG ηR).inv = (θ' ▷ R) ▷ (R' ≫ F') ≫ (compUnit₂ ηF ηR).inv := by
  have e₁ : (G ≫ R) ◁ (R' ◁ θ) ≫ (compUnit₂ ηG ηR).inv =
      (α_ G R (R' ≫ F')).hom ≫ G ◁ ((α_ R R' F').inv ≫ ((R ≫ R') ◁ θ ≫ ηR.inv ▷ G') ≫ (λ_ G').hom) ≫ ηG.inv := by
    simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc]
    bicategory
  have e₂ : (α_ G R (R' ≫ F')).hom ≫ G ◁ ((α_ R R' F').inv ≫ (ηR.inv ▷ F' ≫ 𝟙 Y ◁ θ) ≫ (λ_ G').hom) ≫ ηG.inv =
      (α_ G R (R' ≫ F')).hom ≫ (G ◁ ((α_ R R' F').inv ≫ ηR.inv ▷ F' ≫ (λ_ F').hom) ≫ (G ◁ θ ≫ ηG.inv)) := by
    bicategory
  have e₃ : (θ' ▷ R) ▷ (R' ≫ F') ≫ (compUnit₂ ηF ηR).inv =
      (α_ G R (R' ≫ F')).hom ≫
        (θ' ▷ (R ≫ R' ≫ F') ≫ F ◁ ((α_ R R' F').inv ≫ ηR.inv ▷ F' ≫ (λ_ F').hom)) ≫ ηF.inv := by
    simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc]
    bicategory
  rw [e₁, whisker_exchange ηR.inv θ, e₂, h, e₃, ← whisker_exchange θ' ((α_ R R' F').inv ≫ ηR.inv ▷ F' ≫ (λ_ F').hom)]
  simp only [Category.assoc]

/-- Regrouping a three-letter nest of units: the left-nested `compUnit₂` is the right-nested one up to the associators of `C` (coherence). -/
theorem compUnit₂_assoc_inv {a b c d : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} {s₃ : c ⟶ d} {t₃ : d ⟶ c}
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) (η₃ : 𝟙 c ≅ s₃ ≫ t₃) :
    (compUnit₂ (compUnit₂ η₁ η₂) η₃).inv = 𝟙 _ ⊗≫ (compUnit₂ η₁ (compUnit₂ η₂ η₃)).inv := by
  simp only [compUnit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The demate determines the cell: `T ◁ − ≫ ηT⁻¹` is injective on 2-cells `S' ⟶ T'` (`whiskerLeft_injective_of_counit` with a counit of `T`,
then the iso `ηT⁻¹` cancelled). -/
theorem demate_injective {X Y : C} {T : X ⟶ Y} {T' : Y ⟶ X} (ηT : 𝟙 X ≅ T ≫ T') (εT : T' ≫ T ≅ 𝟙 Y)
    {S' : Y ⟶ X} {θ₁ θ₂ : S' ⟶ T'} (h : T ◁ θ₁ ≫ ηT.inv = T ◁ θ₂ ≫ ηT.inv) : θ₁ = θ₂ := by
  exact whiskerLeft_injective_of_counit εT ((cancel_mono ηT.inv).mp h)

/-- A demate relation stated with `⊗≫` at type-exact junctions (the two-letter bricks L3, L4, L5) is the relation with `≫`. -/
theorem demate_of_refl {X Y : C} {F G : X ⟶ Y} {F' G' : Y ⟶ X} (ηF : 𝟙 X ≅ F ≫ F') (ηG : 𝟙 X ≅ G ≫ G')
    {θ : F' ⟶ G'} {θ' : G ⟶ F} (h : G ◁ θ ⊗≫ ηG.inv = θ' ▷ F' ⊗≫ ηF.inv) :
    G ◁ θ ≫ ηG.inv = θ' ▷ F' ≫ ηF.inv := by
  calc G ◁ θ ≫ ηG.inv = G ◁ θ ⊗≫ ηG.inv := by bicategory
    _ = θ' ▷ F' ⊗≫ ηF.inv := h
    _ = θ' ▷ F' ≫ ηF.inv := by bicategory

/-- A demate relation whose `⊗≫` hides the associator of a three-letter source word (the pentRev bricks L1, L2, L2': the a•-word of the
`compUnit₂` nest is `(t₃ ≫ t₂) ≫ t₁`, the cell's source `t₃ ≫ t₂ ≫ t₁`) is the relation with `≫` for the cell preceded by that associator. -/
theorem demate_of_assoc {X Y c d : C} {F G : X ⟶ Y} {G' : Y ⟶ X} {t₃ : Y ⟶ c} {t₂ : c ⟶ d} {t₁ : d ⟶ X}
    (ηF : 𝟙 X ≅ F ≫ ((t₃ ≫ t₂) ≫ t₁)) (ηG : 𝟙 X ≅ G ≫ G') {θ : t₃ ≫ t₂ ≫ t₁ ⟶ G'} {θ' : G ⟶ F}
    (h : G ◁ θ ⊗≫ ηG.inv = θ' ▷ (t₃ ≫ t₂ ≫ t₁) ⊗≫ ηF.inv) :
    G ◁ ((α_ t₃ t₂ t₁).hom ≫ θ) ≫ ηG.inv = θ' ▷ ((t₃ ≫ t₂) ≫ t₁) ≫ ηF.inv := by
  calc G ◁ ((α_ t₃ t₂ t₁).hom ≫ θ) ≫ ηG.inv = G ◁ (α_ t₃ t₂ t₁).hom ≫ (G ◁ θ ⊗≫ ηG.inv) := by bicategory
    _ = G ◁ (α_ t₃ t₂ t₁).hom ≫ (θ' ▷ (t₃ ≫ t₂ ≫ t₁) ⊗≫ ηF.inv) := by rw [h]
    _ = (G ◁ (α_ t₃ t₂ t₁).hom ≫ θ' ▷ (t₃ ≫ t₂ ≫ t₁)) ≫ F ◁ (α_ t₃ t₂ t₁).inv ≫ ηF.inv := by bicategory
    _ = (θ' ▷ ((t₃ ≫ t₂) ≫ t₁) ≫ F ◁ (α_ t₃ t₂ t₁).hom) ≫ F ◁ (α_ t₃ t₂ t₁).inv ≫ ηF.inv := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end Demate

end Cattrace.MonoidalBicategory
