import Cattrace.Bicategory.VerticalMate

/-!
# An equation in `a•` form from its de-mated form (generic; part of `Weak/ThreeBlockCells/PentRevUnitMates`)

G3 hand PX, 2026-12-02; for the two pentagonator unit mates `unit_XIZW_assocInv_form`, `unit_XYIW_assocInv_form` (Stay's U2, U3 in `a•`
form; nodes `lem_unit_axiom_xizw_assoc_inv_form_weak`, `lem_unit_axiom_xyiw_assoc_inv_form_weak`). Plain bicategory, no monoidal structure.

`demate_master`: let `F, G : A ⟶ A'` be equivalences with inverses `F', G'`, `π : F ≅ G` and `πr : F' ≅ G'` its reversal, de-mated as
`η_F ; (π ▷ F') ; (G ◁ πr) = η_G` (what `pentRev_demate` says of the pentagonator). An equation `(πr ▷ r) ; L = R` of 2-cells
`F' ≫ r ⟶ T` holds as soon as its two sides agree after whiskering by `G`, resp. `F`, behind the units: `η_G ▷ r ; G ◁ L = η_F ▷ r ; F ◁ R ; π ▷ T`.
Proof: whiskering by the equivalence `F` is injective (`whiskerLeft_injective_of_counit`); two interchanges carry `π` to the front.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The master step**: an equation with the reversal `πr` on its left end follows from its de-mated form. -/
theorem demate_master {A A' P : C} {F G : A ⟶ A'} {F' G' : A' ⟶ A} (εF : F' ≫ F ≅ 𝟙 A') (ηF : 𝟙 A ≅ F ≫ F') (ηG : 𝟙 A ≅ G ≫ G')
    (π : F ≅ G) (πr : F' ≅ G') {r : A ⟶ P} {T : A' ⟶ P} (L : G' ≫ r ⟶ T) (R : F' ≫ r ⟶ T)
    (hD : ηF.hom ≫ π.hom ▷ F' ≫ G ◁ πr.hom = ηG.hom)
    (hLR : ηG.hom ▷ r ≫ (α_ G G' r).hom ≫ G ◁ L = ηF.hom ▷ r ≫ (α_ F F' r).hom ≫ F ◁ R ≫ π.hom ▷ T) :
    πr.hom ▷ r ≫ L = R := by
  apply whiskerLeft_injective_of_counit εF
  have key : ηF.hom ▷ r ≫ (α_ F F' r).hom ≫ F ◁ (πr.hom ▷ r ≫ L) ≫ π.hom ▷ T =
      ηF.hom ▷ r ≫ (α_ F F' r).hom ≫ F ◁ R ≫ π.hom ▷ T := by
    rw [← hLR, ← hD, Bicategory.whiskerLeft_comp, Category.assoc, whisker_exchange,
      ← Category.assoc (F ◁ πr.hom ▷ r), whisker_exchange]
    bicategory
  have h1 := (cancel_epi (ηF.hom ▷ r)).mp key
  have h2 := (cancel_epi (α_ F F' r).hom).mp h1
  exact (cancel_mono (π.hom ▷ T)).mp h2

end Cattrace.MonoidalBicategory
