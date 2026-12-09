import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningHeart
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence

/-!
# `lem_left_opening_three_strand`

The three-strand block: `connHead` against the tail of `lowerTriangleOpen` with `X_M` carried through; proved. Its cells are in `OpeningHeart`; the pentagon form `pentVar₂Mirror_hom` of
`Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence` identifies `connPent` with `a•_{A,A*,R} ◁ pentVar₂Mirror` followed by the
counit of `a` at `(A, A*, R)` (`connPent_hom`), `middleTwoUnitorMirror⁻¹` is the cell `c5` of `connHead` on the nose
(`middleTwoUnitorMirror_inv_eq`), and the rest is the left triangle identity of the adjoint equivalence `a` at `(A, A*, R)` with
three interchanges of the `M`-cells past the cells of the block. One of the three pieces of the heart `openingPref_eq` of
`lem_left_composite_opening_bridge` (`OpeningBridge`), which is proved from the three.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M : A ⟶ A)

/-! ### The two pentagon forms and the two middle 2-unitor forms -/

/-- `connPent` is `a•_{A,A*,R} ◁ pentVar₂Mirror` followed by the counit of `a` at `(A, A*, R)`: both are the pentagonator in
`a•`-form (`pentVar₂Mirror_hom`), `connPent` with one more pair `a• ⊙ a` removed. -/
theorem connPent_hom :
    (connPent d).hom =
      𝟙 (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual)) ⊗≫
        assocInv A d.dual (A ⊗ d.dual) ◁ (pentVar₂Mirror A d.dual A d.dual).hom ⊗≫
        (assocCounit A d.dual (A ⊗ d.dual)).hom ▷
          ((𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual) ⊗≫
        𝟙 ((𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual) := by
  rw [pentVar₂Mirror_hom]
  simp only [connPent, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp]
  bicategory

/-- `middleTwoUnitorMirror⁻¹` is the cell `c5` of `connHead`: `μ` under `a•_{A,I,A*}`, the counit of `a` at `(A, I, A*)`, `l°`. -/
theorem middleTwoUnitorMirror_inv_eq :
    (middleTwoUnitorMirror A d.dual).inv =
      assocInv A (unitObj B) d.dual ◁ (middleTwoUnitor A d.dual).hom ≫ (α_ _ _ _).inv ≫
        (assocCounit A (unitObj B) d.dual).hom ▷ (𝟙 A ⊗ₘ lunit d.dual) ≫ (λ_ _).hom := rfl

/-! ### Local names -/

/-- The end of the three-strand block: `((U_A ⊗ E_6) ⊗ U) ⊙ (R_A ⊗ U)`. -/
abbrev rest2 : (A ⊗ (d.dual ⊗ A)) ⊗ d.dual ⟶ A ⊗ d.dual := ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual)

/-- The word after `a_{A,A*,R}` once `pentVar₂Mirror` has acted: `(U_A ⊗ a•) ⊙ a•_{A,A*⊗A,A*} ⊙ rest2`. -/
abbrev yW : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ d.dual :=
  (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual ≫ rest2 d

/-- The cell `c5` of `connHead`. -/
abbrev c5cell : assocInv A (unitObj B) d.dual ≫ (runit A ⊗ₘ 𝟙 d.dual) ⟶ 𝟙 A ⊗ₘ lunit d.dual :=
  assocInv A (unitObj B) d.dual ◁ (middleTwoUnitor A d.dual).hom ≫ (α_ _ _ _).inv ≫
    (assocCounit A (unitObj B) d.dual).hom ▷ (𝟙 A ⊗ₘ lunit d.dual) ≫ (λ_ _).hom

/-- The cells after the pentagon on both sides: `c4`, `c5`, the merge `tensorLeftComp₃`: `yW ⟶ tailU`. -/
abbrev restOpen : yW d ⟶ 𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) :=
  𝟙 (yW d) ⊗≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ◁ ((assocInvNat (𝟙 A) d.ev (𝟙 d.dual)).inv ▷ (runit A ⊗ₘ 𝟙 d.dual)) ⊗≫
    (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ◁ ((𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ◁ c5cell d) ⊗≫
    (tensorLeftComp₃ A (assocInv d.dual A d.dual) (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual)).hom

/-- The `M`-cells of `connHead`'s `c2`: `U_R ⊗ X_M ⟶ a ⊙ (U ⊗ (U ⊗ X_M)) ⊙ a•`. -/
abbrev mIns : 𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual) ⟶
    assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual) :=
  (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ≫ (ρ_ _).inv ≫ ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (assocUnit A d.dual (A ⊗ d.dual)).hom ≫
    (α_ _ _ _).inv ≫ (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ assocInv A d.dual (A ⊗ d.dual) ≫
    (α_ _ _ _).hom

/-- `X_M` past `a_{A,A*,R}`: `(U_R ⊗ X_M) ⊙ a ⟶ a ⊙ (U ⊗ (U ⊗ X_M))`. -/
abbrev mTail : (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual (A ⊗ d.dual) ⟶
    assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) :=
  (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual) ≫
    (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom

/-- (heart, piece D) **`lem_left_opening_three_strand`**: `connHead` is the tail of `lowerTriangleOpen` with `X_M`
carried through: `M` out of the block by the naturality of `a•` at `(U_R, M, U)`, `ltoTail`, and `M` back in past `a_{A,A*,R}`
(`tensorIdLeft`, the naturality of `a`). `connPent` and `pentVar₂Mirror` are two `a•`-forms of the pentagonator (the triangle
identities of the adjoint equivalence `a`), `middleTwoUnitorMirror` is `μ` mirrored, and the unit `a ⊙ a•` inserted by `c2` cancels
against the counit in `connPent`. -/
theorem connHead_eq : connHead d M =
    Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).symm (blk d) ≪⊗≫
    whiskerLeftIso (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) (ltoTail d) ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).symm (assoc A d.dual (A ⊗ d.dual)) ≪≫
        assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual))
      (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≪⊗≫
    Iso.refl _ := by
  ext
  have tri : (assocUnit A d.dual (A ⊗ d.dual)).hom ▷ assoc A d.dual (A ⊗ d.dual) ≫
      (α_ (assoc A d.dual (A ⊗ d.dual)) (assocInv A d.dual (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual))).hom ≫
        assoc A d.dual (A ⊗ d.dual) ◁ (assocCounit A d.dual (A ⊗ d.dual)).hom =
      (λ_ (assoc A d.dual (A ⊗ d.dual))).hom ≫ (ρ_ (assoc A d.dual (A ⊗ d.dual))).inv :=
    ((assocEquiv B).app (A, d.dual, A ⊗ d.dual)).adj.left_triangle_explicit
  simp only [connHead, ltoTail, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
    comp_whiskerRight]
  rw [connPent_hom, middleTwoUnitorMirror_inv_eq]
  simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
  -- T1: the `M`-cells of `c2` as one cell, `pentVar₂Mirror` next to them
  calc _ = 𝟙 (w0pref d M) ⊗≫
        (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).inv ▷ blk d ⊗≫
        (mIns d M ▷ ((assocInv (A ⊗ d.dual) A d.dual ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual)) ≫ rest2 d) ≫
          (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁
            ((pentVar₂Mirror A d.dual A d.dual).hom ▷ rest2 d)) ⊗≫
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ ((assocCounit A d.dual (A ⊗ d.dual)).hom ▷ yW d) ⊗≫
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ restOpen d ⊗≫
        𝟙 (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 (w0pref d M) ⊗≫
        (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).inv ▷ blk d ⊗≫
        ((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((pentVar₂Mirror A d.dual A d.dual).hom ▷ rest2 d) ≫
          mIns d M ▷ ((assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫
            assocInv A (d.dual ⊗ A) d.dual) ≫ rest2 d)) ⊗≫
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ ((assocCounit A d.dual (A ⊗ d.dual)).hom ▷ yW d) ⊗≫
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ restOpen d ⊗≫
        𝟙 (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
        rw [← whisker_exchange]
    -- T3: the naturality of `a` at `(U, U, X_M)` next to the counit
    _ = 𝟙 (w0pref d M) ⊗≫
        (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).inv ▷ blk d ⊗≫
        (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((pentVar₂Mirror A d.dual A d.dual).hom ▷ rest2 d) ⊗≫
        (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (assoc A d.dual (A ⊗ d.dual) ≫ yW d) ⊗≫
        ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ assoc A d.dual (A ⊗ d.dual)) ▷ yW d) ⊗≫
        ((assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷
            ((assocInv A d.dual (A ⊗ d.dual) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ yW d) ≫
          (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ ((assocCounit A d.dual (A ⊗ d.dual)).hom ▷ yW d)) ⊗≫
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ restOpen d ⊗≫
        𝟙 (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 (w0pref d M) ⊗≫
        (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).inv ▷ blk d ⊗≫
        (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((pentVar₂Mirror A d.dual A d.dual).hom ▷ rest2 d) ⊗≫
        (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (assoc A d.dual (A ⊗ d.dual) ≫ yW d) ⊗≫
        ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ assoc A d.dual (A ⊗ d.dual)) ▷ yW d) ⊗≫
        ((((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((assocCounit A d.dual (A ⊗ d.dual)).hom ▷ yW d) ≫
          (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ yW d)) ⊗≫
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ restOpen d ⊗≫
        𝟙 (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
        rw [← whisker_exchange]
    -- T5: the triangle identity exposed
    _ = 𝟙 (w0pref d M) ⊗≫
        (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).inv ▷ blk d ⊗≫
        (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((pentVar₂Mirror A d.dual A d.dual).hom ▷ rest2 d) ⊗≫
        (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (assoc A d.dual (A ⊗ d.dual) ≫ yW d) ⊗≫
        ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (((assocUnit A d.dual (A ⊗ d.dual)).hom ▷ assoc A d.dual (A ⊗ d.dual) ≫
          (α_ (assoc A d.dual (A ⊗ d.dual)) (assocInv A d.dual (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual))).hom ≫
          assoc A d.dual (A ⊗ d.dual) ◁ (assocCounit A d.dual (A ⊗ d.dual)).hom) ▷ yW d) ⊗≫
        (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ yW d ⊗≫
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ restOpen d ⊗≫
        𝟙 (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 (w0pref d M) ⊗≫
        (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).inv ▷ blk d ⊗≫
        (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((pentVar₂Mirror A d.dual A d.dual).hom ▷ rest2 d) ⊗≫
        (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ (assoc A d.dual (A ⊗ d.dual) ≫ yW d) ⊗≫
        ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (((λ_ (assoc A d.dual (A ⊗ d.dual))).hom ≫ (ρ_ (assoc A d.dual (A ⊗ d.dual))).inv) ▷ yW d) ⊗≫
        (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom ▷ yW d ⊗≫
        (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ restOpen d ⊗≫
        𝟙 (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
        rw [tri]
    -- T7: the `M`-tail as one cell, next to the cells after the pentagon
    _ = 𝟙 (w0pref d M) ⊗≫
        (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).inv ▷ blk d ⊗≫
        (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((pentVar₂Mirror A d.dual A d.dual).hom ▷ rest2 d) ⊗≫
        (mTail d M ▷ yW d ≫ (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ◁ restOpen d) ⊗≫
        𝟙 (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 (w0pref d M) ⊗≫
        (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).inv ▷ blk d ⊗≫
        (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ ((pentVar₂Mirror A d.dual A d.dual).hom ▷ rest2 d) ⊗≫
        (((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ restOpen d ≫
          mTail d M ▷ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ⊗≫
        𝟙 (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
        rw [← whisker_exchange]
    _ = _ := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory

end TwoDualizableData

end Cattrace
