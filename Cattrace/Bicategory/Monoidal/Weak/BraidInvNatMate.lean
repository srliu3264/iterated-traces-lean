import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.ComponentModification

/-!
# The pseudonaturality of the inverse braiding `b•` is the mate of that of `b` (the syllepsis mate kit, part 3: B4a)

DAG node `lem_braidinvnat_mate`. For a pseudonatural adjoint equivalence `e : F ≌ G` between pseudofunctors `J → C`
(`Cattrace.Pseudofunctor.AdjEquiv`, node `def_pseudonatural_adjoint_equivalence`) and a 1-cell `f : X ⟶ Y` of `J`, the naturality
2-cell of the adjoint inverse, `e.inv.naturality f : G f ⊙ σ•_Y ≅ σ•_X ⊙ F f`, is the vertical mate (`Cattrace.MonoidalBicategory.vmate`,
`Cattrace.Bicategory.VerticalMate`) of the naturality 2-cell of the transformation, `e.hom.naturality f : F f ⊙ σ_Y ≅ σ_X ⊙ G f`, along
the component adjoint equivalences `σ_X ⊣ σ•_X` (counit `ε_X`) and `σ_Y ⊣ σ•_Y` (unit `η_Y`): `AdjEquiv.inv_naturality_eq_vmate`. The
proof is the modification axiom of the unit `η : 1_F ⇛ σ ⊙ σ•` at `f` (`unitApp_isModif`), which says that `F f ◁ η_Y` followed by the
pasting of the two squares is `η_X ▷ F f`, read by the uniqueness of mates (`eq_vmate_of_whiskerLeft`) with the left triangle identity of
`σ_X ⊣ σ•_X`.

For the braiding `b = braidEquiv B` of a braided monoidal bicategory in the fully weak sense (only the adjoint-equivalence data,
`BraidedMonoidalBicategoryStructWeak`): `braidInvNat_eq_vmate`, `(b•)_{(f,g)} = braidInvNat f g : (g ⊗ f) ⊙ b•_{X',Y'} ≅ b•_{X,Y} ⊙ (f ⊗ g)`
is the vertical mate of `b_{(f,g)} = braidNat f g : (f ⊗ g) ⊙ b_{X',Y'} ≅ b_{X,Y} ⊙ (g ⊗ f)` along `b_{X,Y} ⊣ b•_{X,Y}` (counit `ε^b_{X,Y}`)
and `b_{X',Y'} ⊣ b•_{X',Y'}` (unit `η^b_{X',Y'}`) — Stay's "reversing an edge" (`ccb.tex` l. 666-688) applied to both braiding edges of the
square at once. Consumers: `lem_syllepsis_unit_left_weak` region B4a(b) (G1), G3's region C1 (the braiding's pseudonaturality cells at
`υ_I`). The quasistrict `lem_braidnat_mate` (`BraidNatMate.lean`) is a different fact (the naturality of `b` at an inverse 1-CELL).

Mathlib's direction: `StrongTrans.naturality f : F.map f ≫ app Y ≅ app X ≫ G.map f`. Conventions: composition diagrammatic, `α_`, `λ_`, `ρ_`
the structure cells of the bicategory, `◁`, `▷` the whiskerings.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace Pseudofunctor.AdjEquiv

open MonoidalBicategory

variable {J : Type u₁} [Bicategory.{w₁, v₁} J] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G : CategoryTheory.Pseudofunctor J C} (e : Pseudofunctor.AdjEquiv F G)

/-- **The naturality 2-cell of the adjoint inverse is the vertical mate of the transformation's** (node `lem_braidinvnat_mate`, the generic
claim): for `f : X ⟶ Y`, `e.inv.naturality f = (vmate ε_X η_Y (e.hom.naturality f)⁻¹)⁻¹`, the mate taken along `σ_X ⊣ σ•_X` (counit
`e.counitApp X`) and `σ_Y ⊣ σ•_Y` (unit `e.unitApp Y`).

**Proof.** The unit's modification axiom at `f` (`unitApp_isModif`, Mathlib's `Modification.naturality` with `compNat`, `idNat`):
`F f ◁ η_Y ; a°⁻¹ ; (σ_f ▷ σ•_Y) ; a° ; (σ_X ◁ σ•_f) ; a°⁻¹ = r° ; l°⁻¹ ; (η_X ▷ F f)`. Solved for `σ_X ◁ (σ•_f)⁻¹`, this is the hypothesis of
the mate-uniqueness lemma `eq_vmate_of_whiskerLeft` for `m = (σ•_f)⁻¹` against `n = (σ_f)⁻¹`, whose other input is the left triangle
identity of `σ_X ⊣ σ•_X` (`Pseudofunctor.AdjEquiv.app e X`). ∎ -/
theorem inv_naturality_eq_vmate {X Y : J} (f : X ⟶ Y) :
    e.inv.naturality f = (vmate (e.counitApp X) (e.unitApp Y) (e.hom.naturality f).symm).symm := by
  have hT : (e.unitApp X).hom ▷ e.homApp X ⊗≫ e.homApp X ◁ (e.counitApp X).hom =
      (λ_ (e.homApp X)).hom ≫ (ρ_ (e.homApp X)).inv := by
    have h : leftZigzag (e.unitApp X).hom (e.counitApp X).hom = (λ_ (e.homApp X)).hom ≫ (ρ_ (e.homApp X)).inv :=
      (Pseudofunctor.AdjEquiv.app e X).left_triangle_hom
    rw [leftZigzag] at h
    exact h
  -- the unit's modification axiom at `f`, written out
  have hax : F.map f ◁ (e.unitApp Y).hom ≫ (α_ _ _ _).inv ≫ (e.hom.naturality f).hom ▷ e.invApp Y ≫ (α_ _ _ _).hom ≫
      e.homApp X ◁ (e.inv.naturality f).hom ≫ (α_ _ _ _).inv =
      (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv ≫ (e.unitApp X).hom ▷ F.map f := by
    have h := e.unitApp_isModif f
    simp only [IsModif, compNat_hom, idNat_hom, Category.assoc] at h
    exact h
  -- solved for `σ_X ◁ σ•_f`
  have key : e.homApp X ◁ (e.inv.naturality f).hom =
      (α_ _ _ _).inv ≫ (e.hom.naturality f).inv ▷ e.invApp Y ≫ (α_ _ _ _).hom ≫ F.map f ◁ (e.unitApp Y).inv ≫
        (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv ≫ (e.unitApp X).hom ▷ F.map f ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi (F.map f ◁ (e.unitApp Y).hom ≫ (α_ _ _ _).inv ≫ (e.hom.naturality f).hom ▷ e.invApp Y ≫
      (α_ _ _ _).hom), ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [hax]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc,
      Iso.hom_inv_id, Category.comp_id]
  -- the hypothesis of `eq_vmate_of_whiskerLeft`: `σ_X ◁ (σ•_f)⁻¹` opened by the units
  have h : e.homApp X ◁ (e.inv.naturality f).symm.hom =
      (α_ _ _ _).inv ≫ (e.unitApp X).inv ▷ F.map f ≫ (λ_ (F.map f)).hom ≫ (ρ_ (F.map f)).inv ≫
        F.map f ◁ (e.unitApp Y).hom ≫ (α_ _ _ _).inv ≫ (e.hom.naturality f).symm.inv ▷ e.invApp Y ≫ (α_ _ _ _).hom := by
    simp only [Iso.symm_hom, Iso.symm_inv]
    rw [← cancel_epi (e.homApp X ◁ (e.inv.naturality f).hom), whiskerLeft_hom_inv, key]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
      inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  have hm := eq_vmate_of_whiskerLeft (e.counitApp X) (e.unitApp X) hT (e.unitApp Y) (e.hom.naturality f).symm
    (e.inv.naturality f).symm h
  rw [← hm, Iso.symm_symm_eq]

end Pseudofunctor.AdjEquiv

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **`(b•)_{(f,g)}` is the vertical mate of `b_{(f,g)}`** (node `lem_braidinvnat_mate`; SU2's B4a(b), "the weak braidInvNat mate"): for
`f : X ⟶ X'`, `g : Y ⟶ Y'`, the pseudonaturality 2-cell of the adjoint inverse braiding,
`braidInvNat f g : (g ⊗ f) ⊙ b•_{X',Y'} ≅ b•_{X,Y} ⊙ (f ⊗ g)`, is the vertical mate of `braidNat f g : (f ⊗ g) ⊙ b_{X',Y'} ≅ b_{X,Y} ⊙ (g ⊗ f)`
along `b_{X,Y} ⊣ b•_{X,Y}` (counit `ε^b_{X,Y}`) and `b_{X',Y'} ⊣ b•_{X',Y'}` (unit `η^b_{X',Y'}`): the instance of
`AdjEquiv.inv_naturality_eq_vmate` at the braiding `braidEquiv B` and the 1-cell `f ×ₘ g` of `B × B` (every term an abbreviation of the
generic one, `Weak/Braided.lean` l. 63-94). No hexagon and no axiom is used. -/
theorem braidInvNat_eq_vmate {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    braidInvNat f g = (vmate (braidCounit X Y) (braidUnit X' Y') (braidNat f g).symm).symm :=
  (braidEquiv B).inv_naturality_eq_vmate (f ×ₘ g)

end BraidedMonoidalBicategory

end Cattrace
