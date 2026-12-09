import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B5b
import Cattrace.Bicategory.AdjunctionTransport
import Cattrace.Bicategory.AdjunctionTriangle

/-!
# Region B5c: the second syllepsis match — `v ⊗ I` meets `v̄ ⊗ I`, and `UDress` through `v̄`

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-18; `PAPER_W.md` §7.1–7.2). Four bricks of the chase:
* (T-c) `syllepsisMate_inv_whiskerRight_braidInv_comp_unit_inv`: `(v⁻¹ ▷ b^•) ; (η^b)⁻¹ = (b'^• ◁ v̄) ; ε^{b'}` as 2-cells `b^•_{Y,X} ⊙ b^•_{X,Y} ⇒ 𝟙 (X ⊗ Y)`,
  the third mate identity of the pair `(v, v̄)` beside the kit's claims (1) and (2) — from claim (1) and SY's (A) by the interchange law alone (it is NOT
  claim (2) at `(Y, X)`: that would need `v̄_{Y,X} = v_{X,Y}⁻¹`, the symmetry axiom);
* (Tri) `whiskerRightEquiv_braidUnit_braidCounit_left`: the left triangle identity of the whiskered equivalence `b_{X,Y} ⊗ W`;
* (T-c⊗W) `whiskerRightEquivUnit_syllepsisMate_syllepsisMateInv_eq_counit_inv`: (T-c) inverted and carried through `− ⊗ W`:
  `η^{b⊗W} ; ((v⊗W) ▷ (b^•⊗W)) ; ((b'^•⊗W) ◁ (v̄⊗W)) = (ε^{b'⊗W})⁻¹`, the form in which `K`'s `η^{b⊗I}` (Φ2), the sylleptic form's `A₃⁻¹ = v⊗I` and the
  `v̄⊗I` of `UDress` (below) meet in (W);
* `braidUnitUDress_eq_mateInv`: `Φ4 ; Φ5 = ρ_{I,Z}⁻¹ ; ((v̄⊗I) ▷ R_{I⊗Z}) ; R_{b'} ; (R_{Z⊗I} ◁ v̄⁻¹)` (`runitNat_natural₂` at `v̄⁻¹ : b' ⇒ b^•`): the u-side's
  `R_{b^•}` becomes the ζ-side's `R_{b'}`, and the right side's `v̄⁻¹` appears at the end of `Ψ_Z`.
Binder: the sylleptic data (`SyllepticMonoidalBicategoryStructWeak`); no axiom. Conventions as in `SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **The left triangle identity of the whiskered equivalence `b_{X,Y} ⊗ W`**: `(η^{b⊗W} ▷ (b⊗W)) ; a° ; ((b⊗W) ◁ ε^{b⊗W}) = l° ; r°⁻¹`, with
`η^{b⊗W} = whiskerRightEquivUnit η^b W`, `ε^{b⊗W} = whiskerRightEquivCounit ε^b W` (the braiding's analogue of G4's
`whiskerRightEquiv_assocUnit_assocCounit_left`).

**Proof.** `− ⊗ W` is a pseudofunctor, so it carries the adjunction `(b, b^•, η^b, ε^b)` to an adjunction `(b⊗W, b^•⊗W)` whose unit and counit are
`whiskerRightEquivUnit η^b W` and `whiskerRightEquivCounit ε^b W` (`tensorRight_mapAdjunction_unit/counit`); its left triangle identity
(`Bicategory.Adjunction.left_triangle_explicit`) is the claim. ∎ -/
theorem whiskerRightEquiv_braidUnit_braidCounit_left (X Y W : B) :
    (whiskerRightEquivUnit (braidUnit X Y) W).hom ▷ (braid X Y ⊗ₘ 𝟙 W) ≫
        (α_ (braid X Y ⊗ₘ 𝟙 W) (braidInv X Y ⊗ₘ 𝟙 W) (braid X Y ⊗ₘ 𝟙 W)).hom ≫
        (braid X Y ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (braidCounit X Y) W).hom =
      (λ_ (braid X Y ⊗ₘ 𝟙 W)).hom ≫ (ρ_ (braid X Y ⊗ₘ 𝟙 W)).inv := by
  have h := Bicategory.Adjunction.left_triangle_explicit (f := braid X Y ⊗ₘ 𝟙 W) (g := braidInv X Y ⊗ₘ 𝟙 W)
    ((tensorRight W).mapAdjunction (Pseudofunctor.AdjEquiv.app (braidEquiv B) (X, Y)).adj)
  erw [tensorRight_mapAdjunction_unit, tensorRight_mapAdjunction_counit] at h
  have hu : (Pseudofunctor.AdjEquiv.app (braidEquiv B) (X, Y)).adj.unit = (braidUnit X Y).hom := rfl
  have hc : (Pseudofunctor.AdjEquiv.app (braidEquiv B) (X, Y)).adj.counit = (braidCounit X Y).hom := rfl
  rw [hu, hc] at h
  simpa only [whiskerRightEquivUnit, whiskerRightEquivCounit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom] using h

end Braided

section Sylleptic

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **(T-c), the third mate identity of `(v, v̄)`**: `(v⁻¹ ▷ b^•_{X,Y}) ; (η^b_{X,Y})⁻¹ = (b^•_{Y,X} ◁ v̄) ; ε^b_{Y,X}` as 2-cells
`b^•_{Y,X} ⊙ b^•_{X,Y} ⇒ 𝟙 (X ⊗ Y)`, with `v = syllepsisMate X Y : b_{X,Y} ≅ b^•_{Y,X}` and `v̄ = syllepsisMateInv X Y : b^•_{X,Y} ≅ b_{Y,X}`.

**Proof.** By claim (1) (`braid_whiskerLeft_syllepsisMateInv_comp_unit_inv`), `(η^b)⁻¹ = (b ◁ v̄) ; ν`. So the left side is
`(v⁻¹ ▷ b^•) ; (b ◁ v̄) ; ν = (b^•_{Y,X} ◁ v̄) ; (v⁻¹ ▷ b_{Y,X}) ; ν` by the interchange law, and `ν = (v ▷ b_{Y,X}) ; ε^b_{Y,X}` by SY's (A)
(`syllepsisMate_whiskerRight_braid_trans_counit`), so `(v⁻¹ ▷ b_{Y,X}) ; ν = ε^b_{Y,X}`. ∎ -/
theorem syllepsisMate_inv_whiskerRight_braidInv_comp_unit_inv (X Y : B) :
    (syllepsisMate X Y).inv ▷ braidInv X Y ≫ (braidUnit X Y).inv =
      braidInv Y X ◁ (syllepsisMateInv X Y).hom ≫ (braidCounit Y X).hom := by
  have ha : (braidUnit X Y).inv = braid X Y ◁ (syllepsisMateInv X Y).hom ≫ (syllepsis X Y).hom := by
    rw [← braid_whiskerLeft_syllepsisMateInv_comp_unit_inv, whiskerLeft_hom_inv_assoc]
  have hA : (syllepsis X Y).hom = (syllepsisMate X Y).hom ▷ braid Y X ≫ (braidCounit Y X).hom := by
    have h := congrArg Iso.hom (syllepsisMate_whiskerRight_braid_trans_counit X Y)
    simpa only [Iso.trans_hom, whiskerRightIso_hom] using h.symm
  calc (syllepsisMate X Y).inv ▷ braidInv X Y ≫ (braidUnit X Y).inv
      = (syllepsisMate X Y).inv ▷ braidInv X Y ≫ braid X Y ◁ (syllepsisMateInv X Y).hom ≫ (syllepsis X Y).hom := by
        rw [ha]
    _ = braidInv Y X ◁ (syllepsisMateInv X Y).hom ≫ (syllepsisMate X Y).inv ▷ braid Y X ≫ (syllepsis X Y).hom := by
        rw [← Category.assoc, ← whisker_exchange, Category.assoc]
    _ = braidInv Y X ◁ (syllepsisMateInv X Y).hom ≫ (braidCounit Y X).hom := by
        rw [hA, inv_hom_whiskerRight_assoc]

/-- **(T-c) inverted and carried through `− ⊗ W`**: `η^{b⊗W} ; ((v⊗W) ▷ (b^•⊗W)) ; ((b'^•⊗W) ◁ (v̄⊗W)) = (ε^{b'⊗W})⁻¹` as 2-cells
`𝟙 ((X ⊗ Y) ⊗ W) ⇒ (b^•_{Y,X} ⊗ W) ⊙ (b_{Y,X} ⊗ W)`, with `η^{b⊗W} = whiskerRightEquivUnit η^b_{X,Y} W`, `ε^{b'⊗W} = whiskerRightEquivCounit ε^b_{Y,X} W`,
`v⊗W = tensorRightHom₁₁ v W`, `v̄⊗W = tensorRightHom₁₁ v̄ W`.

**Proof.** (T-c) inverted reads `η^b ; (v ▷ b^•) ; (b'^• ◁ v̄) = (ε^{b'})⁻¹`. Apply `(tensorRight W).map₂` (`− ⊗ W` on 2-cells, i.e. `tensorRightHom₁₁ − W`):
`map₂_comp` splits the composite, `Pseudofunctor.map₂_whisker_right` and `map₂_whisker_left` carry the whiskerings through the tensorator
`tensorRightComp` (`tensorRight_mapComp_eq`), and `whiskerRightEquivUnit_hom_eq` together with the definition of `whiskerRightEquivCounit` identify
`map₂ η^b`, `map₂ (ε^{b'})⁻¹` with `η^{b⊗W}`, `(ε^{b'⊗W})⁻¹` up to the unit constraint `mapId` and the tensorators, which cancel. ∎ -/
theorem whiskerRightEquivUnit_syllepsisMate_syllepsisMateInv_eq_counit_inv (X Y W : B) :
    (whiskerRightEquivUnit (braidUnit X Y) W).hom ≫
        tensorRightHom₁₁ (syllepsisMate X Y).hom W ▷ (braidInv X Y ⊗ₘ 𝟙 W) ≫
        (braidInv Y X ⊗ₘ 𝟙 W) ◁ tensorRightHom₁₁ (syllepsisMateInv X Y).hom W =
      (whiskerRightEquivCounit (braidCounit Y X) W).inv := by
  have hT := syllepsisMate_inv_whiskerRight_braidInv_comp_unit_inv X Y
  -- (T-c) solved for `b'^• ◁ v̄`, then inverted: `η ; (v ▷ b^•) ; (b'^• ◁ v̄) = ε⁻¹`
  have hC : braidInv Y X ◁ (syllepsisMateInv X Y).hom =
      ((syllepsisMate X Y).inv ▷ braidInv X Y ≫ (braidUnit X Y).inv) ≫ (braidCounit Y X).inv := by
    rw [Iso.eq_comp_inv]; exact hT.symm
  have hT' : (braidUnit X Y).hom ≫ (syllepsisMate X Y).hom ▷ braidInv X Y ≫ braidInv Y X ◁ (syllepsisMateInv X Y).hom =
      (braidCounit Y X).inv := by
    rw [hC]; simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  -- carried through `− ⊗ W`
  have hm := congrArg (fun θ => (tensorRight W).map₂ θ) hT'
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left, Category.assoc,
    Iso.inv_hom_id_assoc] at hm
  have hR : (whiskerRightEquivCounit (braidCounit Y X) W).inv =
      ((tensorRight W).mapId (X ⊗ Y)).inv ≫ (tensorRight W).map₂ (braidCounit Y X).inv ≫
        ((tensorRight W).mapComp (braidInv Y X) (braid Y X)).hom := by
    rw [tensorRight_mapId, tensorRight_mapComp_eq]
    simp only [whiskerRightEquivCounit, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Iso.symm_hom,
      Category.assoc]
    rfl
  rw [whiskerRightEquivUnit_hom_eq]
  -- read the whiskered 2-cells as `(tensorRight W).map₂`, `(tensorRight W).map` (the same terms), so that the composites associate
  show (((tensorRight W).mapId (X ⊗ Y)).inv ≫ (tensorRight W).map₂ (braidUnit X Y).hom ≫
        ((tensorRight W).mapComp (braid X Y) (braidInv X Y)).hom) ≫
      (tensorRight W).map₂ (syllepsisMate X Y).hom ▷ (tensorRight W).map (braidInv X Y) ≫
      (tensorRight W).map (braidInv Y X) ◁ (tensorRight W).map₂ (syllepsisMateInv X Y).hom =
    (whiskerRightEquivCounit (braidCounit Y X) W).inv
  rw [hR, ← hm]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **`UDress` through `v̄`**: `Φ4 ; Φ5 = (Q ◁ ((b^•⊗I) ◁ ρ_{I,Z}⁻¹)) ; (Q ◁ ((v̄⊗I) ▷ R_{I⊗Z})) ; (Q ◁ R_{b'}) ; (Q ◁ (R_{Z⊗I} ◁ v̄⁻¹))`, `Q = hexSSrc I I Z`:
the naturality of `R` in 2-cells (`runitNat_natural₂`) at `v̄⁻¹ : b_{Z,I} ⇒ b^•_{I,Z}` turns `R_{b^•}` into `R_{b'}` with `v̄ ⊗ I` before and `v̄⁻¹` after. -/
theorem braidUnitUDress_eq_mateInv (Z : B) :
    (braidUnitUDress Z).hom =
      𝟙 _ ⊗≫ hexSSrc (unitObj B) (unitObj B) Z ◁
          ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ◁ (rightTwoUnitor (unitObj B) Z).inv) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁
          ((tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ runit (unitObj B ⊗ Z)) ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runitNat (braid Z (unitObj B))).hom ⊗≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ (runit (Z ⊗ unitObj B) ◁ (syllepsisMateInv (unitObj B) Z).inv) ⊗≫ 𝟙 _ := by
  have h' : (runitNat (braidInv (unitObj B) Z)).hom =
      (tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B)).hom ▷ runit (unitObj B ⊗ Z) ≫
        (runitNat (braid Z (unitObj B))).hom ≫ runit (Z ⊗ unitObj B) ◁ (syllepsisMateInv (unitObj B) Z).inv := by
    rw [← runitNat_natural₂ (syllepsisMateInv (unitObj B) Z).inv]
    exact (hom_inv_whiskerRight_assoc (tensorRightIso₁₁ (syllepsisMateInv (unitObj B) Z) (unitObj B))
      (runit (unitObj B ⊗ Z)) _).symm
  simp only [braidUnitUDress, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.refl_hom,
    Category.assoc, h']
  bicategory

end Sylleptic

end BraidedMonoidalBicategory
end Cattrace
