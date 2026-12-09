import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCross
import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# Passenger squares for a passenger that starts INSIDE the word (abstract, any bicategory)

Four theorems over an ARBITRARY bicategory, proved, no `sorry` (proved by SHEAF G4 hand PK, 2026-12-02). Companion of
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore` and `….PassCross`, for a passenger of an INNER sink: the sink sits in
the middle of the word, the box that the passenger joins is on its left.

* `routeWhisker_cell`: a square of two routes with two cells, whiskered by a rest on the right.
* `passTail_absorb`: a cell `k_M : b_M ⊙ ℓ ≅ ℓ₀ ⊙ b'_M` that moves the box one letter to the RIGHT, towards the passenger: the letter `ℓ`
  leaves the route. Hypothesis `hcomp`: the composition lemma of the cell (the shape of the landed `k2Gen_comp_hom`, `k3Gen_comp_hom`).
* `passTail_mergeRoute`: a cell that merges the box letter with a letter of the route.
* `passCube_split`: the pasted cell of three letters `f`, `y_z`, `x` under a transformation `b` (the braid pass) when the passenger sits
  in the MIDDLE letter `y_z ≅ w ⊙ y`: from the split of the cell at `y_z` (`hS`) and the cube of the letter `f` (`hE`).

**Source.** No document states it; it is the agents' bookkeeping (the passenger calculus of G4's direct route for the weak big
square). No monoidal structure enters the statements.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Passenger

open Cattrace Cattrace.MonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- A square of two routes `χ_p`, `χ_q` with two cells `κ`, `κ_z`, whiskered by a rest `r` on the right. -/
theorem routeWhisker_cell {V W Y : C} {p q pz qz : V ⟶ W} {s : V ⟶ V} (χp : pz ≅ s ≫ p) (χq : qz ≅ s ≫ q)
    (κ : p ⟶ q) (κz : pz ⟶ qz) (hN : χp.hom ≫ s ◁ κ = κz ≫ χq.hom) (r : W ⟶ Y) :
    (whiskerRightIso χp r ≪≫ α_ s p r).hom ≫ s ◁ (κ ▷ r) = κz ▷ r ≫ (whiskerRightIso χq r ≪≫ α_ s q r).hom := by
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  calc _ = (χp.hom ≫ s ◁ κ) ▷ r ≫ (α_ s q r).hom := by
        bicategory
    _ = _ := by
        rw [hN]
        bicategory

/-- **The passenger square of a cell that moves the box one letter to the right, towards the passenger.** -/
theorem passTail_absorb {U U' V V' Y : C} (bM : U ⟶ V) (ℓ : V ⟶ V') (ℓ₀ : U ⟶ U') (bM' : U' ⟶ V')
    {bz : V ⟶ V} {bz' : V' ⟶ V'} {bMz : U ⟶ V} {bMz' : U' ⟶ V'} {r rz : V' ⟶ Y}
    (kM : bM ≫ ℓ ≅ ℓ₀ ≫ bM') (kz : bz ≫ ℓ ≅ ℓ ≫ bz') (kMz : bMz ≫ ℓ ≅ ℓ₀ ≫ bMz')
    (μ : bM ≫ bz ≅ bMz) (μ' : bM' ≫ bz' ≅ bMz') (χ : rz ≅ bz' ≫ r)
    (hcomp : kMz.hom = μ.inv ▷ ℓ ≫ (α_ bM bz ℓ).hom ≫ bM ◁ kz.hom ≫ (α_ bM ℓ bz').inv ≫ kM.hom ▷ bz' ≫
      (α_ ℓ₀ bM' bz').hom ≫ ℓ₀ ◁ μ'.hom) :
    (passTail bM μ (passCross ℓ kz.symm χ)).hom ⊗≫ kMz.hom ▷ r ⊗≫ 𝟙 (ℓ₀ ≫ (bMz' ≫ r)) =
      𝟙 (bM ≫ (ℓ ≫ rz)) ⊗≫ kM.hom ▷ rz ⊗≫ ℓ₀ ◁ (passTail bM' μ' χ).hom := by
  have h' : bM ◁ kz.inv ≫ (α_ bM bz ℓ).inv ≫ μ.hom ▷ ℓ ≫ kMz.hom =
      (α_ bM ℓ bz').inv ≫ kM.hom ▷ bz' ≫ (α_ ℓ₀ bM' bz').hom ≫ ℓ₀ ◁ μ'.hom := by
    rw [hcomp]
    simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  simp only [passTail, passCross, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ bM ◁ (ℓ ◁ χ.hom) ⊗≫
          (bM ◁ kz.inv ≫ (α_ bM bz ℓ).inv ≫ μ.hom ▷ ℓ ≫ kMz.hom) ▷ r ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((bM ≫ ℓ) ◁ χ.hom ≫ kM.hom ▷ (bz' ≫ r)) ⊗≫ ℓ₀ ◁ (μ'.hom ▷ r) ⊗≫ 𝟙 _ := by
        rw [h']
        bicategory
    _ = 𝟙 _ ⊗≫ (kM.hom ▷ rz ≫ (ℓ₀ ≫ bM') ◁ χ.hom) ⊗≫ ℓ₀ ◁ (μ'.hom ▷ r) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **The passenger square of a cell that merges the box letter with a letter of the route** (the letter `n` right after the box, which
the passenger crosses by `xn`): hypothesis `hU`, the cell at the box with its passenger against the cell at the box and the two merges. -/
theorem passTail_mergeRoute {U V W Y : C} (bM : U ⟶ V) (n : V ⟶ W) {bz : V ⟶ V} {bz' : W ⟶ W} {bMz : U ⟶ V} {c cz : U ⟶ W}
    {r rz : W ⟶ Y} (k : bM ≫ n ≅ c) (kz : bMz ≫ n ≅ cz) (xn : n ≫ bz' ≅ bz ≫ n) (μ : bM ≫ bz ≅ bMz) (μc : c ≫ bz' ≅ cz)
    (χ : rz ≅ bz' ≫ r)
    (hU : bM ◁ xn.hom ≫ (α_ bM bz n).inv ≫ μ.hom ▷ n ≫ kz.hom = (α_ bM n bz').inv ≫ k.hom ▷ bz' ≫ μc.hom) :
    (passTail bM μ (passCross n xn χ)).hom ⊗≫ kz.hom ▷ r = 𝟙 (bM ≫ (n ≫ rz)) ⊗≫ k.hom ▷ rz ⊗≫ (passTail c μc χ).hom := by
  simp only [passTail, passCross, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ bM ◁ (n ◁ χ.hom) ⊗≫ (bM ◁ xn.hom ≫ (α_ bM bz n).inv ≫ μ.hom ▷ n ≫ kz.hom) ▷ r ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((bM ≫ n) ◁ χ.hom ≫ k.hom ▷ (bz' ≫ r)) ⊗≫ μc.hom ▷ r ⊗≫ 𝟙 _ := by
        rw [hU]
        bicategory
    _ = 𝟙 _ ⊗≫ (k.hom ▷ rz ≫ c ◁ χ.hom) ⊗≫ μc.hom ▷ r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **The pasted cell of three letters with the passenger in the middle letter.** -/
theorem passCube_split {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : C} {f : X₀ ⟶ X₁} {yz y : X₁ ⟶ X₂} {w : X₁ ⟶ X₁} {x : X₂ ⟶ X₃}
    {g : Y₀ ⟶ Y₁} {yz' y' : Y₁ ⟶ Y₂} {w' : Y₁ ⟶ Y₁} {x' : Y₂ ⟶ Y₃}
    {b₀ : X₀ ⟶ Y₀} {b₁ : X₁ ⟶ Y₁} {b₂ : X₂ ⟶ Y₂} {b₃ : X₃ ⟶ Y₃} {v : X₀ ⟶ X₀} {v' : Y₀ ⟶ Y₀}
    (βf : f ≫ b₁ ≅ b₀ ≫ g) (βyz : yz ≫ b₂ ≅ b₁ ≫ yz') (βw : w ≫ b₁ ≅ b₁ ≫ w') (βy : y ≫ b₂ ≅ b₁ ≫ y')
    (βx : x ≫ b₃ ≅ b₂ ≫ x') (βv : v ≫ b₀ ≅ b₀ ≫ v') (s : yz ≅ w ≫ y) (s' : yz' ≅ w' ≫ y')
    (k : f ≫ w ≅ v ≫ f) (c : g ≫ w' ≅ v' ≫ g)
    (hS : βyz.hom ≫ b₁ ◁ s'.hom = s.hom ▷ b₂ ≫ (squarePaste βw βy).hom)
    (hE : k.hom ▷ b₁ ≫ (squarePaste βv βf).hom = (squarePaste βf βw).hom ≫ b₀ ◁ c.hom) :
    𝟙 ((f ≫ (yz ≫ x)) ≫ b₃) ⊗≫ ((f ◁ (s.hom ▷ x)) ▷ b₃) ⊗≫ ((k.hom ▷ (y ≫ x)) ▷ b₃) ⊗≫
        v ◁ (squarePaste βf (squarePaste βy βx)).hom ⊗≫ βv.hom ▷ (g ≫ (y' ≫ x')) ⊗≫
        𝟙 (b₀ ≫ (v' ≫ (g ≫ (y' ≫ x')))) =
      𝟙 ((f ≫ (yz ≫ x)) ≫ b₃) ⊗≫ (squarePaste βf (squarePaste βyz βx)).hom ⊗≫ b₀ ◁ (g ◁ (s'.hom ▷ x')) ⊗≫
        b₀ ◁ (c.hom ▷ (y' ≫ x')) ⊗≫ 𝟙 (b₀ ≫ (v' ≫ (g ≫ (y' ≫ x')))) := by
  have hS' := hS
  have hE' := hE
  rw [squarePaste_hom] at hS'
  rw [squarePaste_hom, squarePaste_hom] at hE'
  simp only [Category.assoc] at hE'
  simp only [squarePaste_hom]
  calc _ = 𝟙 _ ⊗≫ ((f ◁ (s.hom ▷ x)) ▷ b₃) ⊗≫ (k.hom ▷ (y ≫ (x ≫ b₃)) ≫ (v ≫ f) ◁ (y ◁ βx.hom)) ⊗≫
          v ◁ (f ◁ (βy.hom ▷ x')) ⊗≫ v ◁ (βf.hom ▷ (y' ≫ x')) ⊗≫ βv.hom ▷ (g ≫ (y' ≫ x')) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((f ◁ s.hom) ▷ (x ≫ b₃) ≫ (f ≫ (w ≫ y)) ◁ βx.hom) ⊗≫ k.hom ▷ (y ≫ (b₂ ≫ x')) ⊗≫
          v ◁ (f ◁ (βy.hom ▷ x')) ⊗≫ v ◁ (βf.hom ▷ (y' ≫ x')) ⊗≫ βv.hom ▷ (g ≫ (y' ≫ x')) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ (f ≫ yz) ◁ βx.hom ⊗≫ ((f ◁ s.hom) ▷ (b₂ ≫ x')) ⊗≫
          ((k.hom ▷ (y ≫ b₂) ≫ (v ≫ f) ◁ βy.hom) ▷ x') ⊗≫ v ◁ (βf.hom ▷ (y' ≫ x')) ⊗≫
          βv.hom ▷ (g ≫ (y' ≫ x')) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ (f ≫ yz) ◁ βx.hom ⊗≫ ((f ◁ s.hom) ▷ (b₂ ≫ x')) ⊗≫ ((f ◁ (w ◁ βy.hom)) ▷ x') ⊗≫
          ((k.hom ▷ b₁ ≫ (α_ v f b₁).hom ≫ v ◁ βf.hom ≫ (α_ v b₀ g).inv ≫ βv.hom ▷ g ≫ (α_ b₀ v' g).hom) ▷
            (y' ≫ x')) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ (f ≫ yz) ◁ βx.hom ⊗≫
          f ◁ ((s.hom ▷ b₂ ≫ (α_ w y b₂).hom ≫ w ◁ βy.hom ≫ (α_ w b₁ y').inv ≫ βw.hom ▷ y' ≫ (α_ b₁ w' y').hom) ▷ x') ⊗≫
          βf.hom ▷ ((w' ≫ y') ≫ x') ⊗≫ b₀ ◁ (c.hom ▷ (y' ≫ x')) ⊗≫ 𝟙 _ := by
        rw [hE']
        bicategory
    _ = 𝟙 _ ⊗≫ (f ≫ yz) ◁ βx.hom ⊗≫ f ◁ (βyz.hom ▷ x') ⊗≫
          ((f ≫ b₁) ◁ (s'.hom ▷ x') ≫ βf.hom ▷ ((w' ≫ y') ≫ x')) ⊗≫ b₀ ◁ (c.hom ▷ (y' ≫ x')) ⊗≫ 𝟙 _ := by
        rw [← hS']
        bicategory
    _ = 𝟙 _ ⊗≫ (f ≫ yz) ◁ βx.hom ⊗≫ f ◁ (βyz.hom ▷ x') ⊗≫
          (βf.hom ▷ (yz' ≫ x') ≫ (b₀ ≫ g) ◁ (s'.hom ▷ x')) ⊗≫ b₀ ◁ (c.hom ▷ (y' ≫ x')) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Cattrace.Passenger
