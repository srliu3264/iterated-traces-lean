import Cattrace.Bicategory.Monoidal.SlotUnitForms

/-!
# Insertions of a 2-cell and of a top source: generic facts for the straightening core

The future library part `Cattrace.Bicategory.Monoidal.SlotUnitForms.Inserts` (G3; the route-independent generic facts
1, 2, 4, 5 of G4's `lem_left_composite_straightening_core/PLAN.md` §3.4, stated from the planner's text).

* `Cattrace.insert_left_eq_insert_right` (any bicategory): for an insertion `φ : 𝟙 a ≅ T` of an endo-1-cell, inserting
  `T` on the left of `T` through `l⁻¹` equals inserting it on the right through `r⁻¹` (the interchange law at `(φ, φ)`,
  the naturality of the unitors, `l_{U} = r_{U}`).
* `Cattrace.BraidedMonoidalBicategory.braid_insert_across`, `braid_insert_across'`: the insertion `φ ⊗ U_K` (resp.
  `U_K ⊗ φ`) followed by the braiding cell `b_{(T,K)}` (resp. `b_{(K,T)}`) is the braiding cell `b_{(U,K)}` (resp.
  `b_{(K,U)}`) followed by the insertion after `b` — `braidNat_natural` at `(φ, 𝟙 K)` resp. `(𝟙 K, φ)`.
* `braidNat_two_events`, `braidNat_two_events'`: the braiding cell at a composite of two events on one strand against
  the unit strand of the other, `b_{(f ⊙ g, U_W)}` resp. `b_{(U_W, f ⊙ g)}`, is the vertical pasting (`squarePaste`) of
  the two cells `b_{(f,U_W)}`, `b_{(g,U_W)}` between the tensorators `tensorRightComp`, `tensorLeftComp` — the
  composition axiom `braidNat_comp_hom'` with the unit `U_W ⊙ U_W ≅ U_W` moved by `braidNat_natural`.
* `top_insert_cross`, `top_insert_cross_slot` (and `_hom`): a source `S : I ⟶ z` inserted at the top of a strand `W`,
  `R•_W ⊙ (U_W ⊗ S)`, is its insertion at the bottom followed by the crossing of the created strand,
  `L•_W ⊙ (S ⊗ U_W) ⊙ b_{z,W}` (the braid-unit law `braidUnitInvU`, B1a, then the braiding cell `b_{(S,U_W)}`, B1b);
  with a slot `Z : W ⟶ W'` beside the insertion, `R•_W ⊙ (Z ⊗ S) ≅ L•_W ⊙ (S ⊗ Z) ⊙ b_{z,W'}`. The same 1-cells as
  `jumpUnderCell` (NecklaceMoves), but built without the syllepsis.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Inserting an endo-1-cell on the left or on the right of itself** (PLAN §3.4 item 1): for `φ : 𝟙 a ≅ T`,
`l_T⁻¹ ; (φ ▷ T) = r_T⁻¹ ; (T ◁ φ) : T ⟶ T ⊙ T`. Proof: the interchange law `(U ◁ φ) ; (φ ▷ T) = (φ ▷ U) ; (T ◁ φ)`
(`whisker_exchange`), with `U ◁ φ = l_U ; φ ; l_T⁻¹` and `φ ▷ U = r_U ; φ ; r_T⁻¹` (the naturality of the unitors) and
`l_U = r_U` (`unitors_equal`); cancel the invertible prefix `r_U ; φ`. -/
theorem insert_left_eq_insert_right {a : C} {T : a ⟶ a} (φ : 𝟙 a ≅ T) :
    (λ_ T).inv ≫ φ.hom ▷ T = (ρ_ T).inv ≫ T ◁ φ.hom := by
  have h₁ : 𝟙 a ◁ φ.hom = (λ_ (𝟙 a)).hom ≫ φ.hom ≫ (λ_ T).inv := by
    rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ : φ.hom ▷ 𝟙 a = (ρ_ (𝟙 a)).hom ≫ φ.hom ≫ (ρ_ T).inv := by
    rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  have h := whisker_exchange φ.hom φ.hom
  rw [h₁, h₂, unitors_equal] at h
  simp only [Category.assoc] at h
  exact (cancel_epi φ.hom).mp ((cancel_epi (ρ_ (𝟙 a)).hom).mp h)

end Generic

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **An insertion carried across the braiding, `T` on the first strand** (PLAN §3.4 item 2): the insertion
`φ ⊗ U_K : U_A ⊗ K ⇒ T ⊗ K` followed by the braiding cell `b_{(T,K)}` is the braiding cell `b_{(U_A,K)}` followed by
the insertion `U_K ⊗ φ` after `b_{A,Y}`: `braidNat_natural` at `(φ, 𝟙 K)`. -/
theorem braid_insert_across {A Y Y' : B} {T : A ⟶ A} (φ : 𝟙 A ≅ T) (K : Y ⟶ Y') :
    (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 K) ▷ braid A Y' ≫ (braidNat T K).hom =
      (braidNat (𝟙 A) K).hom ≫ braid A Y ◁ (tensorFun B).map₂ (𝟙 K ×ₘ φ.hom) :=
  braidNat_natural φ.hom (𝟙 K)

/-- **An insertion carried across the braiding, `T` on the second strand**: the insertion `U_K ⊗ φ` followed by
`b_{(K,T)}` is `b_{(K,U_A)}` followed by the insertion `φ ⊗ U_K` after `b_{Y,A}`: `braidNat_natural` at `(𝟙 K, φ)`. -/
theorem braid_insert_across' {A Y Y' : B} {T : A ⟶ A} (φ : 𝟙 A ≅ T) (K : Y ⟶ Y') :
    (tensorFun B).map₂ (𝟙 K ×ₘ φ.hom) ▷ braid Y' A ≫ (braidNat K T).hom =
      (braidNat K (𝟙 A)).hom ≫ braid Y A ◁ (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 K) :=
  braidNat_natural (𝟙 K) φ.hom

/-- **The braiding cell at two events on the first strand** (PLAN §3.4 item 4): `b_{(f ⊙ g, U_W)}` is the vertical
pasting of `b_{(f,U_W)}` and `b_{(g,U_W)}` (`squarePaste`), the composite event split by the tensorators
`tensorRightComp f g W` before and `tensorLeftComp W f g` after `b`. From the composition axiom `braidNat_comp_hom'`
at `(f, g)`, `(U_W, U_W)` and the naturality `braidNat_natural` at `(𝟙, l_{U_W})` moving `U_W ⊙ U_W` to `U_W`. -/
theorem braidNat_two_events {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (W : B) :
    braidNat (f ≫ g) (𝟙 W) =
      whiskerRightIso (tensorRightComp f g W).symm (braid X'' W) ≪≫
        squarePaste (braidNat f (𝟙 W)) (braidNat g (𝟙 W)) ≪≫
        whiskerLeftIso (braid X W) (tensorLeftComp W f g) := by
  ext
  have h : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ≫ g)) (λ_ (𝟙 W)))).hom ▷ braid X'' W ≫
        (braidNat (f ≫ g) (𝟙 W)).hom =
      (braidNat (f ≫ g) (𝟙 W ≫ 𝟙 W)).hom ≫
        braid X W ◁ ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 W)) (Iso.refl (f ≫ g)))).hom :=
    braidNat_natural (𝟙 (f ≫ g)) (λ_ (𝟙 W)).hom
  rw [braidNat_comp_hom'] at h
  rw [← cancel_epi (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ≫ g)) (λ_ (𝟙 W)))).hom ▷ braid X'' W), h]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    tensorRightComp, tensorLeftComp, squarePaste, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- **The braiding cell at two events on the second strand**: `b_{(U_W, f ⊙ g)}` is the vertical pasting of
`b_{(U_W,f)}` and `b_{(U_W,g)}`, split by `tensorLeftComp W f g` before and `tensorRightComp f g W` after `b`. -/
theorem braidNat_two_events' {X X' X'' : B} (W : B) (f : X ⟶ X') (g : X' ⟶ X'') :
    braidNat (𝟙 W) (f ≫ g) =
      whiskerRightIso (tensorLeftComp W f g).symm (braid W X'') ≪≫
        squarePaste (braidNat (𝟙 W) f) (braidNat (𝟙 W) g) ≪≫
        whiskerLeftIso (braid W X) (tensorRightComp f g W) := by
  ext
  have h : ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 W)) (Iso.refl (f ≫ g)))).hom ▷ braid W X'' ≫
        (braidNat (𝟙 W) (f ≫ g)).hom =
      (braidNat (𝟙 W ≫ 𝟙 W) (f ≫ g)).hom ≫
        braid W X ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ≫ g)) (λ_ (𝟙 W)))).hom :=
    braidNat_natural (λ_ (𝟙 W)).hom (𝟙 (f ≫ g))
  rw [braidNat_comp_hom'] at h
  rw [← cancel_epi (((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 W)) (Iso.refl (f ≫ g)))).hom ▷ braid W X''), h]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    tensorRightComp, tensorLeftComp, squarePaste, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- **A top insertion is a bottom insertion followed by the crossing** (PLAN §3.4 item 5, the B1 reading): for
`S : I ⟶ z`, `R•_W ⊙ (U_W ⊗ S) ≅ L•_W ⊙ (S ⊗ U_W) ⊙ b_{z,W}`, by the braid-unit law `R•_W ≅ L•_W ⊙ b_{I,W}`
(`braidUnitInvU`, B1a) and the braiding cell `b_{(S,U_W)}` (`braidNat S (𝟙 W)`, B1b: the insertion carried before the
crossing). The same 1-cells as `jumpUnderCell W S`, without the syllepsis. -/
def top_insert_cross {z : B} (S : unitObj B ⟶ z) (W : B) :
    runitInv W ≫ (𝟙 W ⊗ₘ S) ≅ lunitInv W ≫ (S ⊗ₘ 𝟙 W) ≫ braid z W :=
  whiskerRightIso (braidUnitInvU W).symm (𝟙 W ⊗ₘ S) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (lunitInv W) (braidNat S (𝟙 W)).symm

/-- `top_insert_cross` with its `hom` written out: `(braidUnitInvU W)⁻¹ ▷ (U_W ⊗ S) ; a° ; L•_W ◁ b_{(S,U_W)}⁻¹`. -/
theorem top_insert_cross_hom {z : B} (S : unitObj B ⟶ z) (W : B) :
    (top_insert_cross S W).hom =
      (braidUnitInvU W).inv ▷ (𝟙 W ⊗ₘ S) ≫ (α_ _ _ _).hom ≫ lunitInv W ◁ (braidNat S (𝟙 W)).inv := by
  simp [top_insert_cross]

/-- **A top insertion beside a slot is a bottom insertion followed by the crossing**: for `S : I ⟶ z` and a slot
`Z : W ⟶ W'` on the strand, `R•_W ⊙ (Z ⊗ S) ≅ L•_W ⊙ (S ⊗ Z) ⊙ b_{z,W'}` (`braidUnitInvU`, then the braiding cell
`b_{(S,Z)}`); `top_insert_cross` is the case `Z = U_W`. -/
def top_insert_cross_slot {z W W' : B} (S : unitObj B ⟶ z) (Z : W ⟶ W') :
    runitInv W ≫ (Z ⊗ₘ S) ≅ lunitInv W ≫ (S ⊗ₘ Z) ≫ braid z W' :=
  whiskerRightIso (braidUnitInvU W).symm (Z ⊗ₘ S) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (lunitInv W) (braidNat S Z).symm

/-- `top_insert_cross_slot` with its `hom` written out. -/
theorem top_insert_cross_slot_hom {z W W' : B} (S : unitObj B ⟶ z) (Z : W ⟶ W') :
    (top_insert_cross_slot S Z).hom =
      (braidUnitInvU W).inv ▷ (Z ⊗ₘ S) ≫ (α_ _ _ _).hom ≫ lunitInv W ◁ (braidNat S Z).inv := by
  simp [top_insert_cross_slot]

end BraidedMonoidalBicategory

end Cattrace

#print axioms Cattrace.insert_left_eq_insert_right
#print axioms Cattrace.BraidedMonoidalBicategory.braid_insert_across
#print axioms Cattrace.BraidedMonoidalBicategory.braidNat_two_events
#print axioms Cattrace.BraidedMonoidalBicategory.braidNat_two_events'
#print axioms Cattrace.BraidedMonoidalBicategory.top_insert_cross
#print axioms Cattrace.BraidedMonoidalBicategory.top_insert_cross_slot
