import Cattrace.Bicategory.Monoidal.Gray

/-!
# The interchanger of a 2-category as a conjugated cast

DAG node `lem_gray_interchanger_hom_eqToHom`, in its own module (one module per node); split off from the
proof of `lem_gray_interchanger_comp` (stage 3, G1, 2026-10-25) because GM1 (`Gray.InterchangerNaturality`),
GM2 (`Gray.InterchangerComp`) and GM4 (`Gray.InterchangerTensor`) all begin by writing the interchanger this
way. Hypotheses: only `[Bicategory.Strict B] [MonoidalBicategoryStruct B]`, a monoidal bicategory structure
(`def_monoidal_bicategory`) whose underlying bicategory is a 2-category, so in particular every Gray monoid
(`IsGrayMonoid.toStrict`); no Gray field is used, so the three modules can import this one without importing
each other. Source of the interchanger: Pstrągowski, *On dualizable objects in monoidal bicategories*,
`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`,
Conventions line 208, `Σ_{f,g} : (1 ⊗ g)(f ⊗ 1) ⇒ (f ⊗ 1)(1 ⊗ g)`; the Lean definition is
`Cattrace.MonoidalBicategory.interchanger` (`def_gray_monoid`'s module). The statement is the agent's.

## Statement

Let `B` be a 2-category with a monoidal bicategory structure, `f : X → X'`, `g : Y → Y'`.
(i) In the 2-category `B × B` the two 1-cells that `Σ_{f,g}` connects are equal:
`(f, U_Y) ⊙ (U_{X'}, g) = (f ⊙ U, U ⊙ g) = (U ⊙ f, g ⊙ U) = (U_X, g) ⊙ (f, U_{Y'})` (`interchanger_eq`).
(ii) The interchanger `Σ_{f,g} = χ⁻¹_{(f,U_Y),(U_{X'},g)} ; ⊗(r_f ; l_f⁻¹, l_g ; r_g⁻¹) ; χ_{(U_X,g),(f,U_{Y'})}`
has hom 2-cell `χ⁻¹_{(f,U_Y),(U_{X'},g)} ; ⊗.map₂ (eqToHom (i)) ; χ_{(U_X,g),(f,U_{Y'})}`: its middle factor,
`⊗` applied to the pair of unitor 2-cells, is `⊗.map₂` of the cast of `B × B` along (i)
(`interchanger_hom_eq`). So in a Gray monoid the interchanger is the conjugate of a cast by two tensorators,
and every identity about it is an identity about tensorators and casts.

## Proof

1. (i): componentwise in `B × B` (`Prod.hom_ext`), `f ⊙ U_{X'} = f = U_X ⊙ f` and `U_Y ⊙ g = g = g ⊙ U_{Y'}`
   are the strict unit laws of the 2-category `B` (`Bicategory.Strict.id_comp`, `comp_id`).
2. In a 2-category the unitors are casts (`Bicategory.Strict.leftUnitor_eqToIso`, `rightUnitor_eqToIso`), so
   `r_f ; l_f⁻¹` and `l_g ; r_g⁻¹` are casts of `B` (`eqToHom_trans`); a pair of casts is the cast of `B × B`
   (componentwise, `Prod.eqToHom_fst`, `Prod.eqToHom_snd`), so `⊗(r_f ; l_f⁻¹, l_g ; r_g⁻¹)`, i.e.
   `(Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm)).hom`, is `eqToHom (i)`.
3. Unfold `interchanger`: its `hom` is `χ⁻¹ ≫ ⊗.map₂ (pair) ≫ χ` (`Iso.trans_hom`, `Iso.symm_hom`,
   `PrelaxFunctor.map₂Iso_hom`); substitute step 2.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- In a 2-category `B`, the two 1-cells of `B × B` that the interchanger connects are equal:
`(f, U_Y) ≫ (U_{X'}, g) = (f ≫ U, U ≫ g) = (U ≫ f, g ≫ U) = (U_X, g) ≫ (f, U_{Y'})` (componentwise, the strict
unit laws of `B`). -/
theorem interchanger_eq {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ g) = (𝟙 X ×ₘ g) ≫ (f ×ₘ 𝟙 Y') :=
  Prod.hom_ext (by simp) (by simp)

variable [MonoidalBicategoryStruct B]

/-- When the underlying bicategory is a 2-category (so in a Gray monoid), the middle 2-cell of
`interchanger f g`, `⊗` of the unitor pair `(ρ_ f ≪≫ (λ_ f).symm, λ_ g ≪≫ (ρ_ g).symm)`, is `⊗.map₂` of the
cast `interchanger_eq f g` of `B × B` (whose unitors are casts, Mathlib's `Strict (B × C)`), so
`Σ_{f,g} = χ⁻¹_{(f,U),(U,g)} ≫ ⊗.map₂ (eqToHom _) ≫ χ_{(U,g),(f,U)}`. Proof: the unitors of `B` are casts
(`Strict.leftUnitor_eqToIso`, `rightUnitor_eqToIso`) and a pair of casts is the cast of `B × B`
(`Prod.hom_ext`, `Prod.eqToHom_fst`, `Prod.eqToHom_snd`); then unfold `interchanger`. -/
theorem interchanger_hom_eq {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (interchanger f g).hom =
      ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)).inv ≫
        (tensorFun B).map₂ (eqToHom (interchanger_eq f g)) ≫
        ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')).hom := by
  have h : (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm)).hom =
      eqToHom (interchanger_eq f g) := by
    apply Prod.hom_ext
    · simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
    · simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
  simp only [interchanger, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, h]

end Cattrace.MonoidalBicategory
