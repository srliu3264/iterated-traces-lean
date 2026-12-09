import Cattrace.Bicategory.TransportSquare
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.BraidingNaturality

/-!
# The naturality of the structure cells, as transport squares

A companion of `Cattrace.Bicategory.TransportSquare` with no DAG node of its own: every theorem here is a
one-line repackaging, in the form `Cattrace.Transports e e' ξ ζ` (`lem_transport_square_calculus`), of a
naturality statement that the library or Mathlib already proves:

* the naturality of the tensorator cells `tensorRightComp`, `tensorIdRight`, `unitBlockMerge`,
  `blockUnitMerge`, `blockInterchange` of `Cattrace.Bicategory.Monoidal.ShadowRearrangement` in their 1-cell
  arguments, proved in G3's `Cattrace.Bicategory.Monoidal.TensoratorCellsNatural` (DAG node
  `lem_tensorator_cells_natural`); a two-variable form of `blockUnitMerge`'s naturality is assembled from the two
  one-variable ones;
* the naturality in 2-cells of the pseudonaturality cells of the unitors `L`, `R`, their adjoint inverses `L•`,
  `R•`, the associator `a`, its adjoint inverse `a•` and the braiding `b`: Mathlib's axiom
  `StrongTrans.naturality_naturality` of a pseudonatural transformation (`mathlib_pseudonatural_transformation`),
  through `Transports.naturality`, and `braidNat_natural` (`lem_braiding_naturality_2cell_natural`);
* `U_X ⊗ −` and `− ⊗ U_W` on 2-cells carry transport squares to transport squares (`Transports.map₂` and
  `Transports.prod`).

Conventions: composition diagrammatic (`f ≫ g` is "`f` then `g`"), `𝟙 X ⊗ₘ s` the 1-cell `U_X ⊗ s`, and for a
2-cell `η : s ⟶ s'` the 2-cell `U_X ⊗ η` is `(tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η)`, `η ⊗ U_Y` is
`(tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y))`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

section Units

variable {Y Z W V : B}

/-- `U_X ⊗ −` on 2-cells carries transport squares to transport squares: `U_X ⊗ e`, `U_X ⊗ e'`
(`(tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) e)`) transport `U_X ⊗ ξ` to `U_X ⊗ ζ`. -/
theorem tensorLeftMap₂_transports (X : B) {s s' t t' : Y ⟶ Z} {e : s ≅ t} {e' : s' ≅ t'} {ξ : s ⟶ s'}
    {ζ : t ⟶ t'} (h : Transports e e' ξ ζ) :
    Transports ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) e))
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) e'))
      ((tensorFun B).map₂ ((𝟙 (𝟙 X) ×ₘ ξ : (𝟙 X ×ₘ s) ⟶ (𝟙 X ×ₘ s'))))
      ((tensorFun B).map₂ ((𝟙 (𝟙 X) ×ₘ ζ : (𝟙 X ×ₘ t) ⟶ (𝟙 X ×ₘ t')))) :=
  Transports.map₂ _ ((Transports.refl _).prod h)

/-- `− ⊗ U_W` on 2-cells carries transport squares to transport squares. -/
theorem tensorRightMap₂_transports {s s' t t' : Y ⟶ Z} {e : s ≅ t} {e' : s' ≅ t'} {ξ : s ⟶ s'}
    {ζ : t ⟶ t'} (h : Transports e e' ξ ζ) (W : B) :
    Transports ((tensorFun B).map₂Iso (Iso.prod e (Iso.refl (𝟙 W))))
      ((tensorFun B).map₂Iso (Iso.prod e' (Iso.refl (𝟙 W))))
      ((tensorFun B).map₂ ((ξ ×ₘ 𝟙 (𝟙 W) : (s ×ₘ 𝟙 W) ⟶ (s' ×ₘ 𝟙 W))))
      ((tensorFun B).map₂ ((ζ ×ₘ 𝟙 (𝟙 W) : (t ×ₘ 𝟙 W) ⟶ (t' ×ₘ 𝟙 W)))) :=
  Transports.map₂ _ (h.prod (Transports.refl _))

end Units

section Pseudonaturality

variable {X X' Y Y' Z Z' : B}

/-- The pseudonaturality 2-cell `lunitNat f : (U_I ⊗ f) ⊙ L_Y ≅ L_X ⊙ f` of the left unitor is natural in
`f`: it carries `(U_I ⊗ η) ▷ L_Y` to `L_X ◁ η` (`StrongTrans.naturality_naturality`). -/
theorem lunitNat_transports {f f' : X ⟶ Y} (η : f ⟶ f') :
    Transports (lunitNat f) (lunitNat f')
      ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ η) ▷ lunit Y) (lunit X ◁ η) :=
  Transports.naturality (lunitEquiv B).hom η

/-- `runitNat f : (f ⊗ U_I) ⊙ R_Y ≅ R_X ⊙ f` is natural in `f`: it carries `(η ⊗ U_I) ▷ R_Y` to
`R_X ◁ η` (`runitNat_natural`). -/
theorem runitNat_transports {f f' : X ⟶ Y} (η : f ⟶ f') :
    Transports (runitNat f) (runitNat f')
      ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit Y) (runit X ◁ η) :=
  Transports.naturality (runitEquiv B).hom η

/-- The naturality 2-cell `f ⊙ L•_Y ≅ L•_X ⊙ (U_I ⊗ f)` of the adjoint inverse `L•` is natural in `f`: it
carries `η ▷ L•_Y` to `L•_X ◁ (U_I ⊗ η)` (`lunitInvNat_natural`). -/
theorem lunitInvNat_transports {f f' : X ⟶ Y} (η : f ⟶ f') :
    Transports ((lunitEquiv B).inv.naturality f) ((lunitEquiv B).inv.naturality f')
      (η ▷ lunitInv Y) (lunitInv X ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ η)) :=
  Transports.naturality (lunitEquiv B).inv η

/-- The naturality 2-cell `f ⊙ R•_Y ≅ R•_X ⊙ (f ⊗ U_I)` of the adjoint inverse `R•` is natural in `f`: it
carries `η ▷ R•_Y` to `R•_X ◁ (η ⊗ U_I)`. -/
theorem runitInvNat_transports {f f' : X ⟶ Y} (η : f ⟶ f') :
    Transports ((runitEquiv B).inv.naturality f) ((runitEquiv B).inv.naturality f')
      (η ▷ runitInv Y) (runitInv X ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 (unitObj B)))) :=
  Transports.naturality (runitEquiv B).inv η

/-- `assocNat f g h : ((f ⊗ g) ⊗ h) ⊙ a ≅ a ⊙ (f ⊗ (g ⊗ h))` is natural in `(f, g, h)`: it carries
`((φ ⊗ γ) ⊗ θ) ▷ a` to `a ◁ (φ ⊗ (γ ⊗ θ))`. -/
theorem assocNat_transports {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} {h h' : Z ⟶ Z'} (φ : f ⟶ f') (γ : g ⟶ g')
    (θ : h ⟶ h') :
    Transports (assocNat f g h) (assocNat f' g' h')
      ((tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ γ) ×ₘ θ) ▷ assoc X' Y' Z')
      (assoc X Y Z ◁ (tensorFun B).map₂ (φ ×ₘ (tensorFun B).map₂ (γ ×ₘ θ))) :=
  Transports.naturality (assocEquiv B).hom (f := f ×ₘ (g ×ₘ h)) (g := f' ×ₘ (g' ×ₘ h')) (φ ×ₘ (γ ×ₘ θ))

/-- `assocInvNat f g h : (f ⊗ (g ⊗ h)) ⊙ a• ≅ a• ⊙ ((f ⊗ g) ⊗ h)` is natural in `(f, g, h)`: it carries
`(φ ⊗ (γ ⊗ θ)) ▷ a•` to `a• ◁ ((φ ⊗ γ) ⊗ θ)`. -/
theorem assocInvNat_transports {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} {h h' : Z ⟶ Z'} (φ : f ⟶ f')
    (γ : g ⟶ g') (θ : h ⟶ h') :
    Transports (assocInvNat f g h) (assocInvNat f' g' h')
      ((tensorFun B).map₂ (φ ×ₘ (tensorFun B).map₂ (γ ×ₘ θ)) ▷ assocInv X' Y' Z')
      (assocInv X Y Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ γ) ×ₘ θ)) :=
  Transports.naturality (assocEquiv B).inv (f := f ×ₘ (g ×ₘ h)) (g := f' ×ₘ (g' ×ₘ h')) (φ ×ₘ (γ ×ₘ θ))

end Pseudonaturality

end Struct

section Cells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X X' Y Y' Z : B}

/-- `tensorRightComp s₁ s₂ W` is natural in `s₁` (`tensorRightComp_natural_left`). -/
theorem tensorRightComp_transports_left {s₁ s₁' : X ⟶ Y} (η : s₁ ⟶ s₁') (s₂ : Y ⟶ Z) (W : B) :
    Transports (tensorRightComp s₁ s₂ W) (tensorRightComp s₁' s₂ W)
      ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 W)) ▷ (s₂ ⊗ₘ 𝟙 W)) ((tensorFun B).map₂ ((η ▷ s₂) ×ₘ 𝟙 (𝟙 W))) :=
  Transports.of_eq (tensorRightComp_natural_left η s₂ W)

/-- `tensorRightComp s₁ s₂ W` is natural in `s₂` (`tensorRightComp_natural_right`). -/
theorem tensorRightComp_transports_right (s₁ : X ⟶ Y) {s₂ s₂' : Y ⟶ Z} (θ : s₂ ⟶ s₂') (W : B) :
    Transports (tensorRightComp s₁ s₂ W) (tensorRightComp s₁ s₂' W)
      ((s₁ ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W))) ((tensorFun B).map₂ ((s₁ ◁ θ) ×ₘ 𝟙 (𝟙 W))) :=
  Transports.of_eq (tensorRightComp_natural_right s₁ θ W)

/-- `tensorIdRight s X Y : s ⊗ (U_X ⊗ U_Y) ≅ s ⊗ U_{X⊗Y}` is natural in `s` (`tensorIdRight_natural`). -/
theorem tensorIdRight_transports {s s' : Z ⟶ X'} (θ : s ⟶ s') (X Y : B) :
    Transports (tensorIdRight s X Y) (tensorIdRight s' X Y)
      ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X ⊗ₘ 𝟙 Y))) ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (X ⊗ Y)))) :=
  Transports.of_eq (tensorIdRight_natural θ X Y)

/-- `unitBlockMerge f g` is natural in `f` (`unitBlockMerge_natural_left`). -/
theorem unitBlockMerge_transports_left {f f' : X ⟶ X'} (η : f ⟶ f') (g : Y ⟶ Y') :
    Transports (unitBlockMerge f g) (unitBlockMerge f' g)
      ((𝟙 X ⊗ₘ g) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y'))) ((tensorFun B).map₂ (η ×ₘ 𝟙 g)) :=
  Transports.of_eq (unitBlockMerge_natural_left η g)

/-- `unitBlockMerge f g` is natural in `g` (`unitBlockMerge_natural_right`). -/
theorem unitBlockMerge_transports_right (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g') :
    Transports (unitBlockMerge f g) (unitBlockMerge f g')
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ (f ⊗ₘ 𝟙 Y')) ((tensorFun B).map₂ (𝟙 f ×ₘ θ)) :=
  Transports.of_eq (unitBlockMerge_natural_right f θ)

/-- `blockUnitMerge f g` is natural in `f` (`blockUnitMerge_natural_left`). -/
theorem blockUnitMerge_transports_left {f f' : X ⟶ X'} (η : f ⟶ f') (g : Y ⟶ Y') :
    Transports (blockUnitMerge f g) (blockUnitMerge f' g)
      ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ g)) ((tensorFun B).map₂ (η ×ₘ 𝟙 g)) :=
  Transports.of_eq (blockUnitMerge_natural_left η g)

/-- `blockUnitMerge f g` is natural in `g` (`blockUnitMerge_natural_right`). -/
theorem blockUnitMerge_transports_right (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g') :
    Transports (blockUnitMerge f g) (blockUnitMerge f g')
      ((f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ)) ((tensorFun B).map₂ (𝟙 f ×ₘ θ)) :=
  Transports.of_eq (blockUnitMerge_natural_right f θ)

/-- `blockUnitMerge f g : (f ⊗ U_Y) ⊙ (U_{X'} ⊗ g) ≅ f ⊗ g` is natural in both blocks: it carries
`((η ⊗ U_Y) ▷ (U_{X'} ⊗ g)) ; ((f' ⊗ U_Y) ◁ (U_{X'} ⊗ θ))` to `η ⊗ θ` (the two one-variable statements
composed, `Transports.comp`, and `⊗` functorial on 2-cells). -/
theorem blockUnitMerge_transports {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (η : f ⟶ f') (θ : g ⟶ g') :
    Transports (blockUnitMerge f g) (blockUnitMerge f' g')
      ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ g) ≫ (f' ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ))
      ((tensorFun B).map₂ ((η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g')))) := by
  have h := (blockUnitMerge_transports_left η g).comp (blockUnitMerge_transports_right f' θ)
  have e : (tensorFun B).map₂ (η ×ₘ 𝟙 g) ≫ (tensorFun B).map₂ (𝟙 f' ×ₘ θ) =
      (tensorFun B).map₂ ((η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))) := by
    rw [← (tensorFun B).map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rwa [e] at h

/-- `blockInterchange f g : (U_X ⊗ g) ⊙ (f ⊗ U_{Y'}) ≅ (f ⊗ U_Y) ⊙ (U_{X'} ⊗ g)` is natural in `f`
(`blockInterchange_natural_left`). -/
theorem blockInterchange_transports_left {f f' : X ⟶ X'} (η : f ⟶ f') (g : Y ⟶ Y') :
    Transports (blockInterchange f g) (blockInterchange f' g)
      ((𝟙 X ⊗ₘ g) ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y')))
      ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ g)) :=
  Transports.of_eq (blockInterchange_natural_left η g)

/-- `blockInterchange f g` is natural in `g` (`blockInterchange_natural_right`). -/
theorem blockInterchange_transports_right (f : X ⟶ X') {g g' : Y ⟶ Y'} (θ : g ⟶ g') :
    Transports (blockInterchange f g) (blockInterchange f g')
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ (f ⊗ₘ 𝟙 Y'))
      ((f ⊗ₘ 𝟙 Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 X') ×ₘ θ)) :=
  Transports.of_eq (blockInterchange_natural_right f θ)

end Cells

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B] {X X' Y Y' : B}

/-- The pseudonaturality 2-cell `braidNat f g : (f ⊗ g) ⊙ b_{X',Y'} ≅ b_{X,Y} ⊙ (g ⊗ f)` of the braiding is
natural in `(f, g)`: it carries `(α ⊗ β) ▷ b_{X',Y'}` to `b_{X,Y} ◁ (β ⊗ α)` (`braidNat_natural`,
`lem_braiding_naturality_2cell_natural`). -/
theorem braidNat_transports {f f₁ : X ⟶ X'} {g g₁ : Y ⟶ Y'} (α : f ⟶ f₁) (β : g ⟶ g₁) :
    Transports (braidNat f g) (braidNat f₁ g₁)
      ((tensorFun B).map₂ (α ×ₘ β) ▷ braid X' Y') (braid X Y ◁ (tensorFun B).map₂ (β ×ₘ α)) :=
  braidNat_natural α β

end Cattrace.BraidedMonoidalBicategory
