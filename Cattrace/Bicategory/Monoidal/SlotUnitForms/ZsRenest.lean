import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen

/-! # The re-nesting of the Z-bundle bricks

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the part `ZsOpen`). The side-B bricks of the
enclosed slide (G4's step 28) carry the opened letters `E*_8`, `C*_7` across the crossing `⟦(A (A* (A A*))) ▷ A*⟧` with the
strands of the bundle nested by the words `E_r`, `E'_r` (a450e's `srcAcrossZNest`, `sinkAcrossZ` at a two-letter nesting).
This part writes them as the bricks of the pair `(A, A* ⊗ (A ⊗ A*))` (`srcAcrossZF`, `sinkAcrossZF` at the nesting
`a•`, `a`) conjugated by the carries of the letters past the extra nesting letters:

* `srcAcrossZNest1F`, `srcAcrossZNest7F`, `srcAcrossZNestF`: a450e's nested source brick with the source as a parameter
  (`g1eBSrcZAcross2 d M N P = srcAcrossZNestF d.evDual A (A* ⊗ (A ⊗ A*)) A* (A* ⊗ A) E_r E'_r` by `rfl`);
* `sinkAcrossZF_eq_core`: the sink brick is `srcAcrossCore` of its two end cells;
* `conjFront`, `conjBack`: an end cell conjugated by the carry of its letter past an extra nesting letter and the
  splitting of the nesting words; `srcAcrossCore_conj`: `srcAcrossCore` of conjugated end cells is the brick conjugated;
* the end cells of the nested bricks are conjugates of those of the plain bricks: `srcAcrossZNest1F_eq`,
  `srcAcrossZNest7F_eq`, `sinkAcrossZ1F_comp`, `sinkAcrossZ7F_comp`; hence `srcAcrossZNestF_eq`, `sinkAcrossZF_comp`. -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

noncomputable section

section GenericConj

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- An end cell `h₁ : ev₀ ⊙ F ≅ E ⊙ evT` (the letter before a nesting word) conjugated for nested words: the lower nesting
`FN ≅ a ⊙ F` and the upper nesting `EN ≅ b ⊙ E` have an extra letter in front, and the letter on the nested object is
carried past it, `κ : ev₀N ⊙ a ≅ b ⊙ ev₀`. -/
def conjFront {P Q R S : C} {ev₀ : P ⟶ Q} {F : Q ⟶ R} {E : P ⟶ S} {evT : S ⟶ R} (h₁ : ev₀ ≫ F ≅ E ≫ evT) {PN QN : C}
    {EN : PN ⟶ S} {FN : QN ⟶ R} {ev₀N : PN ⟶ QN} {b : PN ⟶ P} {a : QN ⟶ Q} (M : EN ≅ b ≫ E) (N : FN ≅ a ≫ F)
    (κ : ev₀N ≫ a ≅ b ≫ ev₀) :
    ev₀N ≫ FN ≅ EN ≫ evT :=
  whiskerLeftIso ev₀N N ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso κ F ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso b h₁ ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso M.symm _

/-- An end cell `h₇ : x ⊙ F' ≅ E' ⊙ ev₁` (the letter after a nesting word) conjugated for nested words: the nestings
`F'N ≅ F' ⊙ a'`, `E'N ≅ E' ⊙ b'` have an extra letter after, and the letter is carried past it, `κ' : ev₁ ⊙ a' ≅ b' ⊙ ev₁N`. -/
def conjBack {P Q R S : C} {x : P ⟶ Q} {F' : Q ⟶ R} {E' : P ⟶ S} {ev₁ : S ⟶ R} (h₇ : x ≫ F' ≅ E' ≫ ev₁) {R' S' : C}
    {F'N : Q ⟶ R'} {E'N : P ⟶ S'} {ev₁N : S' ⟶ R'} {b' : S ⟶ S'} {a' : R ⟶ R'} (M' : E'N ≅ E' ≫ b') (N' : F'N ≅ F' ≫ a')
    (κ' : ev₁ ≫ a' ≅ b' ≫ ev₁N) :
    x ≫ F'N ≅ E'N ≫ ev₁N :=
  whiskerLeftIso _ N' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso h₇ a' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso E' κ' ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso M'.symm ev₁N

/-- The back shape with a one-letter middle: the nesting split `ψ : F'N ≅ F' ⊙ a`, a regrouping `g : x ⊙ F' ≅ y` into one
letter, and the carry `k : y ⊙ a ≅ E ⊙ ev` of that letter past `a`. -/
def conjBack1 {P Q R R' S : C} {x : P ⟶ Q} {F' : Q ⟶ R} {a : R ⟶ R'} {F'N : Q ⟶ R'} {y : P ⟶ R} {E : P ⟶ S}
    {ev : S ⟶ R'} (g : x ≫ F' ≅ y) (ψ : F'N ≅ F' ≫ a) (k : y ≫ a ≅ E ≫ ev) :
    x ≫ F'N ≅ E ≫ ev :=
  whiskerLeftIso x ψ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso g a ≪≫ k

/-- The front shape with a one-letter end: the nesting split `ψ : FN ≅ a ⊙ c`, the carry `κ : ev ⊙ a ≅ e ⊙ ev'` of the
letter past `a`, and a regrouping `g : ev' ⊙ c ≅ y` into one letter. -/
def conjFront1 {P Q Q' R S : C} {ev : P ⟶ Q} {FN : Q ⟶ R} {a : Q ⟶ Q'} {c : Q' ⟶ R} {e : P ⟶ S} {ev' : S ⟶ Q'}
    {y : S ⟶ R} (ψ : FN ≅ a ≫ c) (κ : ev ≫ a ≅ e ≫ ev') (g : ev' ≫ c ≅ y) :
    ev ≫ FN ≅ e ≫ y :=
  whiskerLeftIso ev ψ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso κ c ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso e g

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- A pseudofunctor on `conjBack`: the lift with the composition constraints is the pasting of the lifts of its pieces. -/
theorem Pseudofunctor.map₂_conjBack {P Q R S : C} {x : P ⟶ Q} {F' : Q ⟶ R} {E' : P ⟶ S} {ev₁ : S ⟶ R}
    (h₇ : x ≫ F' ≅ E' ≫ ev₁) {R' S' : C} {F'N : Q ⟶ R'} {E'N : P ⟶ S'} {ev₁N : S' ⟶ R'} {b' : S ⟶ S'} {a' : R ⟶ R'}
    (M' : E'N ≅ E' ≫ b') (N' : F'N ≅ F' ≫ a') (κ' : ev₁ ≫ a' ≅ b' ≫ ev₁N) :
    (F.mapComp x F'N).inv ≫ F.map₂ (conjBack h₇ M' N' κ').hom ≫ (F.mapComp E'N ev₁N).hom =
      F.map x ◁ (F.map₂ N'.hom ≫ (F.mapComp F' a').hom) ≫ (α_ _ _ _).inv ≫
        ((F.mapComp x F').inv ≫ F.map₂ h₇.hom ≫ (F.mapComp E' ev₁).hom) ▷ F.map a' ≫ (α_ _ _ _).hom ≫
        F.map E' ◁ ((F.mapComp ev₁ a').inv ≫ F.map₂ κ'.hom ≫ (F.mapComp b' ev₁N).hom) ≫ (α_ _ _ _).inv ≫
        ((F.mapComp E' b').inv ≫ F.map₂ M'.inv) ▷ F.map ev₁N := by
  simp only [conjBack, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.inv_hom_id, Category.comp_id]

/-- A pseudofunctor on `conjBack1`. -/
theorem Pseudofunctor.map₂_conjBack1 {P Q R R' S : C} {x : P ⟶ Q} {F' : Q ⟶ R} {a : R ⟶ R'} {F'N : Q ⟶ R'} {y : P ⟶ R}
    {E : P ⟶ S} {ev : S ⟶ R'} (g : x ≫ F' ≅ y) (ψ : F'N ≅ F' ≫ a) (k : y ≫ a ≅ E ≫ ev) :
    (F.mapComp x F'N).inv ≫ F.map₂ (conjBack1 g ψ k).hom ≫ (F.mapComp E ev).hom =
      F.map x ◁ (F.map₂ ψ.hom ≫ (F.mapComp F' a).hom) ≫ (α_ _ _ _).inv ≫
        ((F.mapComp x F').inv ≫ F.map₂ g.hom) ▷ F.map a ≫
        ((F.mapComp y a).inv ≫ F.map₂ k.hom ≫ (F.mapComp E ev).hom) := by
  simp only [conjBack1, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator_inv,
    Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight]

/-- A pseudofunctor on `conjFront1`. -/
theorem Pseudofunctor.map₂_conjFront1 {P Q Q' R S : C} {ev : P ⟶ Q} {FN : Q ⟶ R} {a : Q ⟶ Q'} {c : Q' ⟶ R} {e : P ⟶ S}
    {ev' : S ⟶ Q'} {y : S ⟶ R} (ψ : FN ≅ a ≫ c) (κ : ev ≫ a ≅ e ≫ ev') (g : ev' ≫ c ≅ y) :
    (F.mapComp ev FN).inv ≫ F.map₂ (conjFront1 ψ κ g).hom ≫ (F.mapComp e y).hom =
      F.map ev ◁ (F.map₂ ψ.hom ≫ (F.mapComp a c).hom) ≫ (α_ _ _ _).inv ≫
        ((F.mapComp ev a).inv ≫ F.map₂ κ.hom ≫ (F.mapComp e ev').hom) ▷ F.map c ≫ (α_ _ _ _).hom ≫
        F.map e ◁ ((F.mapComp ev' c).inv ≫ F.map₂ g.hom) := by
  simp only [conjFront1, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight,
    Iso.inv_hom_id, Category.comp_id]

end GenericConj

section TensorLeftLifts

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `U_X ⊗ −` on `conjBack`: the conjugated end cell lifts to the end cell lifted, conjugated by the lifted carry and the
lifted splittings (with the tensorators). -/
theorem tlComp₂₂_conjBack (X : B) {P Q R S : B} {x : P ⟶ Q} {F' : Q ⟶ R} {E' : P ⟶ S} {ev₁ : S ⟶ R}
    (h₇ : x ≫ F' ≅ E' ≫ ev₁) {R' S' : B} {F'N : Q ⟶ R'} {E'N : P ⟶ S'} {ev₁N : S' ⟶ R'} {b' : S ⟶ S'} {a' : R ⟶ R'}
    (M' : E'N ≅ E' ≫ b') (N' : F'N ≅ F' ≫ a') (κ' : ev₁ ≫ a' ≅ b' ≫ ev₁N) :
    tlComp₂₂ X (conjBack h₇ M' N' κ') =
      conjBack (tlComp₂₂ X h₇) (tlWhisk X M' ≪≫ (tensorLeftComp X E' b').symm)
        (tlWhisk X N' ≪≫ (tensorLeftComp X F' a').symm) (tlComp₂₂ X κ') := by
  have h := Pseudofunctor.map₂_conjBack (tensorLeft X) h₇ M' N' κ'
  simp only [tensorLeft_map, tensorLeft_map₂, tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  ext
  simp only [tlComp₂₂, tlWhisk, conjBack, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv]
  exact h

/-- `U_X ⊗ −` on `conjBack1` (at the hom level). -/
theorem tlComp₂₂_conjBack1 (X : B) {P Q R R' S : B} {x : P ⟶ Q} {F' : Q ⟶ R} {a : R ⟶ R'} {F'N : Q ⟶ R'} {y : P ⟶ R}
    {E : P ⟶ S} {ev : S ⟶ R'} (g : x ≫ F' ≅ y) (ψ : F'N ≅ F' ≫ a) (k : y ≫ a ≅ E ≫ ev) :
    (tlComp₂₂ X (conjBack1 g ψ k)).hom =
      (𝟙 X ⊗ₘ x) ◁ ((tlWhisk X ψ).hom ≫ (tensorLeftComp X F' a).inv) ≫ (α_ _ _ _).inv ≫
        (tlComp₂₁ X g).hom ▷ (𝟙 X ⊗ₘ a) ≫ (tlComp₂₂ X k).hom := by
  have h := Pseudofunctor.map₂_conjBack1 (tensorLeft X) g ψ k
  simp only [tensorLeft_map, tensorLeft_map₂, tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  simp only [tlComp₂₂, tlComp₂₁, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact h

/-- `U_X ⊗ −` on `conjFront1` (at the hom level). -/
theorem tlComp₂₂_conjFront1 (X : B) {P Q Q' R S : B} {ev : P ⟶ Q} {FN : Q ⟶ R} {a : Q ⟶ Q'} {c : Q' ⟶ R} {e : P ⟶ S}
    {ev' : S ⟶ Q'} {y : S ⟶ R} (ψ : FN ≅ a ≫ c) (κ : ev ≫ a ≅ e ≫ ev') (g : ev' ≫ c ≅ y) :
    (tlComp₂₂ X (conjFront1 ψ κ g)).hom =
      (𝟙 X ⊗ₘ ev) ◁ ((tlWhisk X ψ).hom ≫ (tensorLeftComp X a c).inv) ≫ (α_ _ _ _).inv ≫
        (tlComp₂₂ X κ).hom ▷ (𝟙 X ⊗ₘ c) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ e) ◁ (tlComp₂₁ X g).hom := by
  have h := Pseudofunctor.map₂_conjFront1 (tensorLeft X) ψ κ g
  simp only [tensorLeft_map, tensorLeft_map₂, tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  simp only [tlComp₂₂, tlComp₂₁, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact h

end TensorLeftLifts

section NestF

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- Letter 1 of the nested Z-bundle source brick (a450e's `srcAcrossZNest1` with the source `S` as a parameter): the
source after `Z₁` on the nested rest `Zrn` across the nesting letters, with the carry past `E_r` (`srcBottomPast`) and
`srcRegroupInv` under `U_{Z₁} ⊗ −`. -/
def srcAcrossZNest1F {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) {Zrn : B} (E_r : Zrn ⟶ Zr ⊗ (W ⊗ T)) :
    (𝟙 Z₁ ⊗ₘ srcAt S Zrn) ≫
        ((𝟙 Z₁ ⊗ₘ ((𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ E_r) ≫ assocInv z₂ Zr (W ⊗ T))) ≫ assocInv z₁ (z₂ ⊗ Zr) (W ⊗ T))) ≫
          assocInv Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) (W ⊗ T)) ≅
      ((𝟙 Z₁ ⊗ₘ E_r) ≫ assocInv Z₁ Zr (W ⊗ T)) ≫ ((𝟙 Z₁ ⊗ₘ srcAt S Zr) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T)) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso
      (tlComp₂₂ Z₁
        (whiskerLeftIso (srcAt S Zrn)
            (whiskerRightIso (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ E_r) (assocInv z₂ Zr (W ⊗ T))).symm
                (assocInv z₁ (z₂ ⊗ Zr) (W ⊗ T)) ≪≫
              α_ _ _ _) ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso (srcBottomPast S E_r).symm (srcNestInv z₁ z₂ Zr (W ⊗ T)) ≪≫
          α_ _ _ _ ≪≫
          whiskerLeftIso E_r (srcRegroupInv S Zr (W ⊗ T)).symm))
      (assocInv Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) (W ⊗ T)) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 Z₁ ⊗ₘ E_r) (assocInvNat (𝟙 Z₁) (srcAt S Zr) (𝟙 (W ⊗ T))) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerLeftIso ((𝟙 Z₁ ⊗ₘ E_r) ≫ assocInv Z₁ Zr (W ⊗ T))
      (tensorIdRight (𝟙 Z₁ ⊗ₘ srcAt S Zr) W T).symm

/-- The last letter of the nested Z-bundle source brick (a450e's `srcAcrossZNest7`): `srcAcrossZ7F`'s regrouping, then
the carry of the source past `E'_r` (`srcBottomPast`), under `U_W ⊗ −`. -/
def srcAcrossZNest7F {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) {Zrn' : B} (E'_r : Zr ⊗ T ⟶ Zrn') :
    (𝟙 W ⊗ₘ ((𝟙 Z₁ ⊗ₘ srcAt S Zr) ⊗ₘ 𝟙 T)) ≫
        (𝟙 W ⊗ₘ (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫
          (𝟙 Z₁ ⊗ₘ (assoc z₁ (z₂ ⊗ Zr) T ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ Zr T ≫ (𝟙 z₂ ⊗ₘ E'_r))))))) ≅
      (𝟙 W ⊗ₘ (assoc Z₁ Zr T ≫ (𝟙 Z₁ ⊗ₘ E'_r))) ≫ (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ srcAt S Zrn')) :=
  tlComp₂₂ W
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (assocNat (𝟙 Z₁) (srcAt S Zr) (𝟙 T)) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso (assoc Z₁ Zr T)
        (tlComp₂₂ Z₁
          (whiskerLeftIso (srcAt S Zr ⊗ₘ 𝟙 T)
              (whiskerLeftIso (assoc z₁ (z₂ ⊗ Zr) T)
                  (tensorLeftComp z₁ (assoc z₂ Zr T) (𝟙 z₂ ⊗ₘ E'_r)).symm ≪≫
                (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm ≪≫
            whiskerRightIso (srcRegroup S Zr T).symm (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r)) ≪≫
            (srcBottomPast S E'_r).symm)) ≪≫
      (α_ _ _ _).symm)

/-- **The nested Z-bundle source brick** (a450e's `srcAcrossZNest` with the source as a parameter; `g1eBSrcZAcross2 d M N P
= srcAcrossZNestF d.evDual A (A* ⊗ (A ⊗ A*)) A* (A* ⊗ A) E_r E'_r` by `rfl`). -/
def srcAcrossZNestF {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) {Zrn Zrn' : B} (E_r : Zrn ⟶ Zr ⊗ (W ⊗ T))
    (E'_r : Zr ⊗ T ⟶ Zrn') :
    (((((𝟙 Z₁ ⊗ₘ E_r) ≫ assocInv Z₁ Zr (W ⊗ T)) ≫ assocInv (Z₁ ⊗ Zr) W T) ≫ (braid (Z₁ ⊗ Zr) W ⊗ₘ 𝟙 T)) ≫
        (assoc W (Z₁ ⊗ Zr) T ≫ (𝟙 W ⊗ₘ (assoc Z₁ Zr T ≫ (𝟙 Z₁ ⊗ₘ E'_r))))) ≫
      (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ srcAt S Zrn')) ≅
    (𝟙 Z₁ ⊗ₘ srcAt S Zrn) ≫
      (((((𝟙 Z₁ ⊗ₘ ((𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ E_r) ≫ assocInv z₂ Zr (W ⊗ T))) ≫
              assocInv z₁ (z₂ ⊗ Zr) (W ⊗ T))) ≫ assocInv Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) (W ⊗ T)) ≫
            assocInv (Z₁ ⊗ (z₁ ⊗ (z₂ ⊗ Zr))) W T) ≫
          (braid (Z₁ ⊗ (z₁ ⊗ (z₂ ⊗ Zr))) W ⊗ₘ 𝟙 T)) ≫
        (assoc W (Z₁ ⊗ (z₁ ⊗ (z₂ ⊗ Zr))) T ≫
          (𝟙 W ⊗ₘ (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫
            (𝟙 Z₁ ⊗ₘ (assoc z₁ (z₂ ⊗ Zr) T ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ Zr T ≫ (𝟙 z₂ ⊗ₘ E'_r))))))))) :=
  srcAcrossCore (srcAcrossZNest1F S Z₁ Zr W T E_r) (srcAcrossZNest7F S Z₁ Zr W T E'_r)

/-- The sink brick is `srcAcrossCore` of its two end cells. -/
theorem sinkAcrossZF_eq_core {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W T : B) {Zn Zn' : B} (E : Zn ⟶ Z ⊗ (W ⊗ T))
    (E' : Z ⊗ T ⟶ Zn') :
    sinkAcrossZF F Z W T E E' = srcAcrossCore (sinkAcrossZ1F F Z W T E) (sinkAcrossZ7F F Z W T E') := rfl

end NestF

section Conj

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
variable {Z Z' W W' T Zn Zn' Zm Zm' : B} {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E' : W ⊗ (Z ⊗ T) ⟶ Zn'}
  {F : Zm ⟶ Z' ⊗ (W' ⊗ T)} {F' : W' ⊗ (Z' ⊗ T) ⟶ Zm'} {ev₀ : Zn ⟶ Zm} {evZ : Z ⟶ Z'} {evW : W ⟶ W'} {ev₁ : Zn' ⟶ Zm'}

/-- **`srcAcrossCore` of conjugated end cells is the brick conjugated**: the nested brick is the splitting of its nesting
words, the carry of the letter after the crossing back past the extra letter, the plain brick, the carry of the letter
before the crossing past the extra letter, and the nesting words merged again (two interchanges). -/
theorem srcAcrossCore_conj {ZnN ZmN Zn'N Zm'N : B} {EN : ZnN ⟶ Z ⊗ (W ⊗ T)} {FN : ZmN ⟶ Z' ⊗ (W' ⊗ T)}
    {ev₀N : ZnN ⟶ ZmN} {b : ZnN ⟶ Zn} {a : ZmN ⟶ Zm} {E'N : W ⊗ (Z ⊗ T) ⟶ Zn'N} {F'N : W' ⊗ (Z' ⊗ T) ⟶ Zm'N}
    {ev₁N : Zn'N ⟶ Zm'N} {b' : Zn' ⟶ Zn'N} {a' : Zm' ⟶ Zm'N}
    (h₁ : ev₀ ≫ F ≅ E ≫ (evZ ⊗ₘ (evW ⊗ₘ 𝟙 T))) (M : EN ≅ b ≫ E) (N : FN ≅ a ≫ F) (κ : ev₀N ≫ a ≅ b ≫ ev₀)
    (h₇ : (evW ⊗ₘ (evZ ⊗ₘ 𝟙 T)) ≫ F' ≅ E' ≫ ev₁) (M' : E'N ≅ E' ≫ b') (N' : F'N ≅ F' ≫ a')
    (κ' : ev₁ ≫ a' ≅ b' ≫ ev₁N) :
    (srcAcrossCore (conjFront h₁ M N κ) (conjBack h₇ M' N' κ')).hom =
      (((M.hom ▷ assocInv Z W T) ▷ (braid Z W ⊗ₘ 𝟙 T)) ▷ (assoc W Z T ≫ E'N)) ▷ ev₁N ⊗≫
      (b ≫ ((E ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ◁ (M'.hom ▷ ev₁N) ⊗≫
      (b ≫ (((E ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ (assoc W Z T ≫ E'))) ◁ κ'.inv ⊗≫
      b ◁ ((srcAcrossCore h₁ h₇).hom ▷ a') ⊗≫
      κ.inv ▷ ((((F ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ (assoc W' Z' T ≫ F')) ≫ a') ⊗≫
      ev₀N ◁ ((((N.inv ▷ assocInv Z' W' T) ▷ (braid Z' W' ⊗ₘ 𝟙 T)) ▷ (assoc W' Z' T ≫ F')) ▷ a') ⊗≫
      ev₀N ◁ ((((FN ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ◁ N'.inv) ⊗≫
      𝟙 _ := by
  simp only [srcAcrossCore, conjFront, conjBack, compNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]
  calc _ =       𝟙 ((((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ (assoc W Z T ≫ E'N)) ≫ ev₁N) ⊗≫
      (((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ◁ (M'.hom ▷ ev₁N) ⊗≫ ((((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ E') ◁ κ'.inv ⊗≫ (((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ◁ (h₇.inv ▷ a') ⊗≫
      (((((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ (evW ⊗ₘ (evZ ⊗ₘ 𝟙 T))) ◁ N'.inv ≫ (𝟙 ((((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ (evW ⊗ₘ (evZ ⊗ₘ 𝟙 T))) ⊗≫ ((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ◁ (assocNat evW evZ (𝟙 T)).inv ⊗≫ (EN ≫ assocInv Z W T) ◁ ((whiskerNatRight (braidNat evZ evW) (𝟙 T)).inv ▷ assoc W' Z' T) ⊗≫
          EN ◁ ((assocInvNat evZ evW (𝟙 T)).inv ▷ ((braid Z' W' ⊗ₘ 𝟙 T) ≫ assoc W' Z' T)) ⊗≫ M.hom ▷ ((((evZ ⊗ₘ (evW ⊗ₘ 𝟙 T)) ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ⊗≫
          b ◁ (h₁.inv ▷ ((assocInv Z' W' T ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T)) ⊗≫ κ.inv ▷ (((F ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ⊗≫
          ev₀N ◁ (N.inv ▷ ((assocInv Z' W' T ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T)) ⊗≫ 𝟙 ((((ev₀N ≫ FN) ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T)) ▷ F'N) ⊗≫
      𝟙 (ev₀N ≫ (((FN ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ (assoc W' Z' T ≫ F'N))) := by
          bicategory
    _ =       𝟙 ((((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ (assoc W Z T ≫ E'N)) ≫ ev₁N) ⊗≫
      (((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ◁ (M'.hom ▷ ev₁N) ⊗≫ ((((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ E') ◁ κ'.inv ⊗≫ (((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ◁ (h₇.inv ▷ a') ⊗≫
      ((𝟙 ((((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ (evW ⊗ₘ (evZ ⊗ₘ 𝟙 T))) ⊗≫ ((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ◁ (assocNat evW evZ (𝟙 T)).inv ⊗≫ (EN ≫ assocInv Z W T) ◁ ((whiskerNatRight (braidNat evZ evW) (𝟙 T)).inv ▷ assoc W' Z' T) ⊗≫
          EN ◁ ((assocInvNat evZ evW (𝟙 T)).inv ▷ ((braid Z' W' ⊗ₘ 𝟙 T) ≫ assoc W' Z' T)) ⊗≫ M.hom ▷ ((((evZ ⊗ₘ (evW ⊗ₘ 𝟙 T)) ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ⊗≫
          b ◁ (h₁.inv ▷ ((assocInv Z' W' T ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T)) ⊗≫ κ.inv ▷ (((F ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ⊗≫
          ev₀N ◁ (N.inv ▷ ((assocInv Z' W' T ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T)) ⊗≫ 𝟙 ((((ev₀N ≫ FN) ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T)) ▷ (F' ≫ a') ≫ ((((ev₀N ≫ FN) ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ◁ N'.inv) ⊗≫
      𝟙 (ev₀N ≫ (((FN ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ (assoc W' Z' T ≫ F'N))) := by
          rw [whisker_exchange]
    _ =       𝟙 ((((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ (assoc W Z T ≫ E'N)) ≫ ev₁N) ⊗≫
      (EN ◁ (𝟙 ((((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ E'N) ≫ ev₁N) ⊗≫ ((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ◁ (M'.hom ▷ ev₁N) ⊗≫ (((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ E') ◁ κ'.inv ⊗≫
          ((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ◁ (h₇.inv ▷ a') ⊗≫ (assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ◁ ((assocNat evW evZ (𝟙 T)).inv ▷ (F' ≫ a')) ⊗≫
          assocInv Z W T ◁ ((whiskerNatRight (braidNat evZ evW) (𝟙 T)).inv ▷ ((assoc W' Z' T ≫ F') ≫ a')) ⊗≫ (assocInvNat evZ evW (𝟙 T)).inv ▷ ((((braid Z' W' ⊗ₘ 𝟙 T) ≫ assoc W' Z' T) ≫ F') ≫ a') ⊗≫ 𝟙 ((((((evZ ⊗ₘ (evW ⊗ₘ 𝟙 T)) ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ≫ F') ≫ a')) ≫ M.hom ▷ ((((((evZ ⊗ₘ (evW ⊗ₘ 𝟙 T)) ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ≫ F') ≫ a')) ⊗≫
      b ◁ (h₁.inv ▷ ((((assocInv Z' W' T ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ≫ F') ≫ a')) ⊗≫ κ.inv ▷ (((((F ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ≫ F') ≫ a') ⊗≫
      ev₀N ◁ (N.inv ▷ ((((assocInv Z' W' T ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ≫ F') ≫ a')) ⊗≫ ((((ev₀N ≫ FN) ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ◁ N'.inv ⊗≫
      𝟙 (ev₀N ≫ (((FN ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ (assoc W' Z' T ≫ F'N))) := by
          bicategory
    _ =       𝟙 ((((EN ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ (assoc W Z T ≫ E'N)) ≫ ev₁N) ⊗≫
      (M.hom ▷ ((((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ E'N) ≫ ev₁N) ≫ (b ≫ E) ◁ (𝟙 ((((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ E'N) ≫ ev₁N) ⊗≫ ((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ◁ (M'.hom ▷ ev₁N) ⊗≫ (((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ E') ◁ κ'.inv ⊗≫
          ((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ◁ (h₇.inv ▷ a') ⊗≫ (assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ◁ ((assocNat evW evZ (𝟙 T)).inv ▷ (F' ≫ a')) ⊗≫
          assocInv Z W T ◁ ((whiskerNatRight (braidNat evZ evW) (𝟙 T)).inv ▷ ((assoc W' Z' T ≫ F') ≫ a')) ⊗≫ (assocInvNat evZ evW (𝟙 T)).inv ▷ ((((braid Z' W' ⊗ₘ 𝟙 T) ≫ assoc W' Z' T) ≫ F') ≫ a') ⊗≫ 𝟙 ((((((evZ ⊗ₘ (evW ⊗ₘ 𝟙 T)) ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ≫ F') ≫ a'))) ⊗≫
      b ◁ (h₁.inv ▷ ((((assocInv Z' W' T ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ≫ F') ≫ a')) ⊗≫ κ.inv ▷ (((((F ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ≫ F') ≫ a') ⊗≫
      ev₀N ◁ (N.inv ▷ ((((assocInv Z' W' T ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ≫ F') ≫ a')) ⊗≫ ((((ev₀N ≫ FN) ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ assoc W' Z' T) ◁ N'.inv ⊗≫
      𝟙 (ev₀N ≫ (((FN ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ (assoc W' Z' T ≫ F'N))) := by
          rw [whisker_exchange]
    _ = _ := by
          bicategory

end Conj

section SinkEnds

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The nesting word of letter 1 of the sink brick at a composite `E₀ ≫ E₁` splits off `U_{y₁} ⊗ (U_{y₂} ⊗ E₀)` in
front (two tensorators). -/
def sinkNest1Split (y₁ y₂ Z W T : B) {Zn₀ Zn : B} (E₀ : Zn₀ ⟶ Zn) (E₁ : Zn ⟶ Z ⊗ (W ⊗ T)) :
    (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (E₀ ≫ E₁)) ≫ assocInv y₂ Z (W ⊗ T))) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T) ≅
      (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫
        ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E₁) ≫ assocInv y₂ Z (W ⊗ T))) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) :=
  whiskerRightIso
      (tlWhisk y₁ (whiskerRightIso (tensorLeftComp y₂ E₀ E₁).symm (assocInv y₂ Z (W ⊗ T)) ≪≫ α_ _ _ _) ≪≫
        (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E₀) ((𝟙 y₂ ⊗ₘ E₁) ≫ assocInv y₂ Z (W ⊗ T))).symm)
      (assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ≪≫ α_ _ _ _

/-- **Letter 1 of the sink brick at a composite nesting** is the letter at `E₁` conjugated by the carry of the sink past
`E₀` (`sinkBottomPast_comp`, `tensorLeftComp_regroup`, one interchange). -/
theorem sinkAcrossZ1F_comp {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W T : B) {Zn₀ Zn : B} (E₀ : Zn₀ ⟶ Zn)
    (E₁ : Zn ⟶ Z ⊗ (W ⊗ T)) :
    sinkAcrossZ1F F Z W T (E₀ ≫ E₁) =
      conjFront (sinkAcrossZ1F F Z W T E₁) (sinkNest1Split y₁ y₂ Z W T E₀ E₁) (Iso.refl (E₀ ≫ E₁))
        (sinkBottomPast F E₀).symm := by
  ext
  simp only [sinkAcrossZ1F, conjFront, sinkNest1Split, sinkBottomPast_comp, tlComp₂₁, tlWhisk, squarePaste,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id,
    Category.id_comp]
  iterate 4 congr 1
  calc _ = 𝟙 ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ≫ (assocInv y₁ y₂ (Z ⊗ (W ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ (W ⊗ T))) ≫ lunit (Z ⊗ (W ⊗ T))))) ⊗≫ (((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E₀) (𝟙 y₂ ⊗ₘ E₁)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ E₀ E₁).hom)) ▷ (assocInv y₁ y₂ (Z ⊗ (W ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ (W ⊗ T))) ≫ lunit (Z ⊗ (W ⊗ T))) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (E₀ ≫ E₁))) ◁ (sinkRegroup F Z (W ⊗ T)).hom) ⊗≫
        ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ (E₀ ≫ E₁)) (assocInv y₂ Z (W ⊗ T))).hom ▷ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ▷ (sinkAtF F Z ⊗ₘ 𝟙 (W ⊗ T)) ⊗≫ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (E₀ ≫ E₁)) ≫ assocInv y₂ Z (W ⊗ T))) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ◁ (tensorIdRight (sinkAtF F Z) W T).inv := by
          bicategory
    _ = 𝟙 ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ≫ (assocInv y₁ y₂ (Z ⊗ (W ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ (W ⊗ T))) ≫ lunit (Z ⊗ (W ⊗ T))))) ⊗≫ (((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁))) ◁ (sinkRegroup F Z (W ⊗ T)).hom ≫ ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E₀) (𝟙 y₂ ⊗ₘ E₁)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ E₀ E₁).hom)) ▷ (((𝟙 y₁ ⊗ₘ assocInv y₂ Z (W ⊗ T)) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ≫ (sinkAtF F Z ⊗ₘ 𝟙 (W ⊗ T)))) ⊗≫
        ((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ (E₀ ≫ E₁)) (assocInv y₂ Z (W ⊗ T))).hom ▷ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ▷ (sinkAtF F Z ⊗ₘ 𝟙 (W ⊗ T)) ⊗≫ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (E₀ ≫ E₁)) ≫ assocInv y₂ Z (W ⊗ T))) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ◁ (tensorIdRight (sinkAtF F Z) W T).inv := by
          rw [← whisker_exchange]
    _ = 𝟙 ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ≫ (assocInv y₁ y₂ (Z ⊗ (W ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ (W ⊗ T))) ≫ lunit (Z ⊗ (W ⊗ T))))) ⊗≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁))) ◁ (sinkRegroup F Z (W ⊗ T)).hom ⊗≫
        (((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E₀) (𝟙 y₂ ⊗ₘ E₁)).hom ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ Z (W ⊗ T)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ E₀ E₁).hom) ▷ (𝟙 y₁ ⊗ₘ assocInv y₂ Z (W ⊗ T)) ≫ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ (E₀ ≫ E₁)) (assocInv y₂ Z (W ⊗ T))).hom) ▷ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ▷ (sinkAtF F Z ⊗ₘ 𝟙 (W ⊗ T)) ⊗≫ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (E₀ ≫ E₁)) ≫ assocInv y₂ Z (W ⊗ T))) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ◁ (tensorIdRight (sinkAtF F Z) W T).inv := by
          bicategory
    _ = 𝟙 ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ≫ (assocInv y₁ y₂ (Z ⊗ (W ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ (W ⊗ T))) ≫ lunit (Z ⊗ (W ⊗ T))))) ⊗≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁))) ◁ (sinkRegroup F Z (W ⊗ T)).hom ⊗≫
        (((α_ _ _ _).hom ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ◁ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E₁) (assocInv y₂ Z (W ⊗ T))).hom ≫ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E₀) ((𝟙 y₂ ⊗ₘ E₁) ≫ assocInv y₂ Z (W ⊗ T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((α_ (𝟙 y₂ ⊗ₘ E₀) (𝟙 y₂ ⊗ₘ E₁) (assocInv y₂ Z (W ⊗ T))).inv ≫ (tensorLeftComp y₂ E₀ E₁).hom ▷ assocInv y₂ Z (W ⊗ T)))) ▷ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ▷ (sinkAtF F Z ⊗ₘ 𝟙 (W ⊗ T)) ⊗≫ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (E₀ ≫ E₁)) ≫ assocInv y₂ Z (W ⊗ T))) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ◁ (tensorIdRight (sinkAtF F Z) W T).inv := by
          rw [tensorLeftComp_regroup]
    _ = 𝟙 ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ≫ (assocInv y₁ y₂ (Z ⊗ (W ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ (W ⊗ T))) ≫ lunit (Z ⊗ (W ⊗ T))))) ⊗≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ◁ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ (sinkRegroup F Z (W ⊗ T)).hom) ⊗≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ◁ (((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E₁) (assocInv y₂ Z (W ⊗ T))).hom ▷ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ▷ (sinkAtF F Z ⊗ₘ 𝟙 (W ⊗ T))) ⊗≫
        ((((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E₀) ((𝟙 y₂ ⊗ₘ E₁) ≫ assocInv y₂ Z (W ⊗ T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((α_ (𝟙 y₂ ⊗ₘ E₀) (𝟙 y₂ ⊗ₘ E₁) (assocInv y₂ Z (W ⊗ T))).inv ≫ (tensorLeftComp y₂ E₀ E₁).hom ▷ assocInv y₂ Z (W ⊗ T)))) ▷ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ▷ (sinkAtF F Z ⊗ₘ 𝟙 (W ⊗ T)) ≫ ((𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ (E₀ ≫ E₁)) ≫ assocInv y₂ Z (W ⊗ T))) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ◁ (tensorIdRight (sinkAtF F Z) W T).inv) := by
          bicategory
    _ = 𝟙 ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ≫ (assocInv y₁ y₂ (Z ⊗ (W ⊗ T)) ≫ (F ⊗ₘ 𝟙 (Z ⊗ (W ⊗ T))) ≫ lunit (Z ⊗ (W ⊗ T))))) ⊗≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ◁ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₁)) ◁ (sinkRegroup F Z (W ⊗ T)).hom) ⊗≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ◁ (((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E₁) (assocInv y₂ Z (W ⊗ T))).hom ▷ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ▷ (sinkAtF F Z ⊗ₘ 𝟙 (W ⊗ T))) ⊗≫
        ((((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E₀)) ≫ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E₁) ≫ assocInv y₂ Z (W ⊗ T)))) ≫ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ◁ (tensorIdRight (sinkAtF F Z) W T).inv ≫ (((tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E₀) ((𝟙 y₂ ⊗ₘ E₁) ≫ assocInv y₂ Z (W ⊗ T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((α_ (𝟙 y₂ ⊗ₘ E₀) (𝟙 y₂ ⊗ₘ E₁) (assocInv y₂ Z (W ⊗ T))).inv ≫ (tensorLeftComp y₂ E₀ E₁).hom ▷ assocInv y₂ Z (W ⊗ T)))) ▷ assocInv y₁ (y₂ ⊗ Z) (W ⊗ T)) ▷ (sinkAtF F Z ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T))) := by
          rw [← whisker_exchange]
    _ = _ := by
          bicategory

/-- The re-nesting word of the last letter of the sink brick at a composite `E'₁ ≫ E'₂` splits off
`U_{y₁} ⊗ (U_{y₂} ⊗ E'₂)` at the end (two tensorators). -/
def sinkNest7Split (y₁ y₂ Z T : B) {Zn'₁ Zn'₂ : B} (E'₁ : Z ⊗ T ⟶ Zn'₁) (E'₂ : Zn'₁ ⟶ Zn'₂) :
    assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ (E'₁ ≫ E'₂)))) ≅
      (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'₁)))) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₂)) :=
  whiskerLeftIso (assoc y₁ (y₂ ⊗ Z) T)
      (tlWhisk y₁ (whiskerLeftIso (assoc y₂ Z T) (tensorLeftComp y₂ E'₁ E'₂).symm ≪≫ (α_ _ _ _).symm) ≪≫
        (tensorLeftComp y₁ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'₁)) (𝟙 y₂ ⊗ₘ E'₂)).symm) ≪≫
    (α_ _ _ _).symm

/-- **The last letter of the sink brick at a composite re-nesting** (its core under `U_W ⊗ −`) is the letter at `E'₁`
conjugated by the carry of the sink past `E'₂`. -/
theorem sinkAcrossZ7Core_comp {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z T : B) {Zn'₁ Zn'₂ : B} (E'₁ : Z ⊗ T ⟶ Zn'₁)
    (E'₂ : Zn'₁ ⟶ Zn'₂) :
    sinkAcrossZ7Core F Z T (E'₁ ≫ E'₂) =
      conjBack (sinkAcrossZ7Core F Z T E'₁) (sinkNest7Split y₁ y₂ Z T E'₁ E'₂) (Iso.refl (E'₁ ≫ E'₂))
        (sinkBottomPast F E'₂).symm := by
  ext
  simp only [sinkAcrossZ7Core, conjBack, sinkNest7Split, sinkBottomPast_comp, tlComp₂₁, tlWhisk, squarePaste,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id,
    Category.id_comp, sinkNestF, sinkNestInvF, sinkAtF]
  have hT : ((α_ (𝟙 y₁ ⊗ₘ assoc y₂ Z T) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₁)) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₂))).hom ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T) ◁ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E'₁) (𝟙 y₂ ⊗ₘ E'₂)).hom ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ E'₁ E'₂).hom) ≫ (tensorLeftComp y₁ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ (E'₁ ≫ E'₂))).hom) = ((tensorLeftComp y₁ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'₁)).hom ▷ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₂)) ≫ (tensorLeftComp y₁ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'₁)) (𝟙 y₂ ⊗ₘ E'₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((α_ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'₁) (𝟙 y₂ ⊗ₘ E'₂)).hom ≫ assoc y₂ Z T ◁ (tensorLeftComp y₂ E'₁ E'₂).hom))) := by
    rw [DualPair.tensorLeftComp_natural_right, reassoc_of% tensorLeftComp_assoc y₁ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'₁) (𝟙 y₂ ⊗ₘ E'₂),
      ← map₂_id_prod_comp]
  calc _ = (λ_ (((assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) ⊗ₘ 𝟙 T) ≫ (E'₁ ≫ E'₂))).inv ⊗≫ (sinkNestCounitF y₁ y₂ Z T).inv ▷ (((assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) ⊗ₘ 𝟙 T) ≫ (E'₁ ≫ E'₂)) ⊗≫ (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T)) ◁ ((sinkRegroup F Z T).inv ▷ (E'₁ ≫ E'₂)) ⊗≫
        (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T)) ◁ ((sinkBottomPast F E'₁).inv ▷ E'₂) ⊗≫ (assoc y₁ (y₂ ⊗ Z) T ≫ ((𝟙 y₁ ⊗ₘ assoc y₂ Z T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₁)))) ◁ (sinkBottomPast F E'₂).inv ⊗≫ (assoc y₁ (y₂ ⊗ Z) T ◁ ((α_ (𝟙 y₁ ⊗ₘ assoc y₂ Z T) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₁)) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₂))).hom ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T) ◁ (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E'₁) (𝟙 y₂ ⊗ₘ E'₂)).hom ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorLeftComp y₂ E'₁ E'₂).hom) ≫ (tensorLeftComp y₁ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ (E'₁ ≫ E'₂))).hom)) ▷ (assocInv y₁ y₂ Zn'₂ ≫ (F ⊗ₘ 𝟙 Zn'₂) ≫ lunit Zn'₂) := by
          bicategory
    _ = (λ_ (((assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) ⊗ₘ 𝟙 T) ≫ (E'₁ ≫ E'₂))).inv ⊗≫ (sinkNestCounitF y₁ y₂ Z T).inv ▷ (((assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) ⊗ₘ 𝟙 T) ≫ (E'₁ ≫ E'₂)) ⊗≫ (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T)) ◁ ((sinkRegroup F Z T).inv ▷ (E'₁ ≫ E'₂)) ⊗≫
        (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T)) ◁ ((sinkBottomPast F E'₁).inv ▷ E'₂) ⊗≫ (assoc y₁ (y₂ ⊗ Z) T ≫ ((𝟙 y₁ ⊗ₘ assoc y₂ Z T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₁)))) ◁ (sinkBottomPast F E'₂).inv ⊗≫ (assoc y₁ (y₂ ⊗ Z) T ◁ ((tensorLeftComp y₁ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'₁)).hom ▷ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₂)) ≫ (tensorLeftComp y₁ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'₁)) (𝟙 y₂ ⊗ₘ E'₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((α_ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'₁) (𝟙 y₂ ⊗ₘ E'₂)).hom ≫ assoc y₂ Z T ◁ (tensorLeftComp y₂ E'₁ E'₂).hom)))) ▷ (assocInv y₁ y₂ Zn'₂ ≫ (F ⊗ₘ 𝟙 Zn'₂) ≫ lunit Zn'₂) := by
          rw [hT]
    _ = (λ_ (((assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) ⊗ₘ 𝟙 T) ≫ (E'₁ ≫ E'₂))).inv ⊗≫ (sinkNestCounitF y₁ y₂ Z T).inv ▷ (((assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) ⊗ₘ 𝟙 T) ≫ (E'₁ ≫ E'₂)) ⊗≫ (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T)) ◁ ((sinkRegroup F Z T).inv ▷ (E'₁ ≫ E'₂)) ⊗≫
        (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T)) ◁ ((sinkBottomPast F E'₁).inv ▷ E'₂) ⊗≫ ((assoc y₁ (y₂ ⊗ Z) T ≫ ((𝟙 y₁ ⊗ₘ assoc y₂ Z T) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₁)))) ◁ (sinkBottomPast F E'₂).inv ≫ (assoc y₁ (y₂ ⊗ Z) T ◁ (tensorLeftComp y₁ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'₁)).hom) ▷ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₂)) ≫ (assocInv y₁ y₂ Zn'₂ ≫ (F ⊗ₘ 𝟙 Zn'₂) ≫ lunit Zn'₂))) ⊗≫ (assoc y₁ (y₂ ⊗ Z) T ◁ ((tensorLeftComp y₁ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'₁)) (𝟙 y₂ ⊗ₘ E'₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((α_ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'₁) (𝟙 y₂ ⊗ₘ E'₂)).hom ≫ assoc y₂ Z T ◁ (tensorLeftComp y₂ E'₁ E'₂).hom)))) ▷ (assocInv y₁ y₂ Zn'₂ ≫ (F ⊗ₘ 𝟙 Zn'₂) ≫ lunit Zn'₂) := by
          bicategory
    _ = (λ_ (((assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) ⊗ₘ 𝟙 T) ≫ (E'₁ ≫ E'₂))).inv ⊗≫ (sinkNestCounitF y₁ y₂ Z T).inv ▷ (((assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z) ⊗ₘ 𝟙 T) ≫ (E'₁ ≫ E'₂)) ⊗≫ (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T)) ◁ ((sinkRegroup F Z T).inv ▷ (E'₁ ≫ E'₂)) ⊗≫
        (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ assoc y₂ Z T)) ◁ ((sinkBottomPast F E'₁).inv ▷ E'₂) ⊗≫ ((assoc y₁ (y₂ ⊗ Z) T ◁ (tensorLeftComp y₁ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'₁)).hom) ▷ ((assocInv y₁ y₂ Zn'₁ ≫ (F ⊗ₘ 𝟙 Zn'₁) ≫ lunit Zn'₁) ≫ E'₂) ≫ (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'₁)))) ◁ (sinkBottomPast F E'₂).inv) ⊗≫
        (assoc y₁ (y₂ ⊗ Z) T ◁ ((tensorLeftComp y₁ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'₁)) (𝟙 y₂ ⊗ₘ E'₂)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((α_ (assoc y₂ Z T) (𝟙 y₂ ⊗ₘ E'₁) (𝟙 y₂ ⊗ₘ E'₂)).hom ≫ assoc y₂ Z T ◁ (tensorLeftComp y₂ E'₁ E'₂).hom)))) ▷ (assocInv y₁ y₂ Zn'₂ ≫ (F ⊗ₘ 𝟙 Zn'₂) ≫ lunit Zn'₂) := by
          rw [whisker_exchange]
    _ = _ := by
          bicategory

/-- **The last letter of the sink brick at a composite re-nesting** is the letter at `E'₁` conjugated by the carry of the
sink past `E'₂`, under `U_W ⊗ −` (`sinkAcrossZ7Core_comp` lifted by `tlComp₂₂_conjBack`). -/
theorem sinkAcrossZ7F_comp {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W T : B) {Zn'₁ Zn'₂ : B} (E'₁ : Z ⊗ T ⟶ Zn'₁)
    (E'₂ : Zn'₁ ⟶ Zn'₂) :
    sinkAcrossZ7F F Z W T (E'₁ ≫ E'₂) =
      conjBack (sinkAcrossZ7F F Z W T E'₁)
        (tlWhisk W (sinkNest7Split y₁ y₂ Z T E'₁ E'₂) ≪≫
          (tensorLeftComp W (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'₁))))
            (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₂))).symm)
        (tlWhisk W (Iso.refl (E'₁ ≫ E'₂)) ≪≫ (tensorLeftComp W E'₁ E'₂).symm)
        (tlComp₂₂ W (sinkBottomPast F E'₂).symm) := by
  rw [sinkAcrossZ7F_eq_tlComp₂₂, sinkAcrossZ7F_eq_tlComp₂₂, sinkAcrossZ7Core_comp, tlComp₂₂_conjBack]

end SinkEnds

section SrcEnds

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The nesting word of letter 1 of the nested source brick splits off `U_{Z₁} ⊗ (U ⊗ (U ⊗ E_r))` in front (the
`z₁`-tensorator and the `Z₁`-tensorator). -/
def srcNest1Split {z₁ z₂ : B} (Z₁ Zr W T : B) {Zrn : B} (E_r : Zrn ⟶ Zr ⊗ (W ⊗ T)) :
    (𝟙 Z₁ ⊗ₘ ((𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ E_r) ≫ assocInv z₂ Zr (W ⊗ T))) ≫ assocInv z₁ (z₂ ⊗ Zr) (W ⊗ T))) ≫
        assocInv Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) (W ⊗ T) ≅
      (𝟙 Z₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E_r))) ≫
        ((𝟙 Z₁ ⊗ₘ srcNestInv z₁ z₂ Zr (W ⊗ T)) ≫ assocInv Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) (W ⊗ T)) :=
  whiskerRightIso
      (tlWhisk Z₁ (whiskerRightIso (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ E_r) (assocInv z₂ Zr (W ⊗ T))).symm
            (assocInv z₁ (z₂ ⊗ Zr) (W ⊗ T)) ≪≫ α_ _ _ _) ≪≫
        (tensorLeftComp Z₁ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E_r)) (srcNestInv z₁ z₂ Zr (W ⊗ T))).symm)
      (assocInv Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) (W ⊗ T)) ≪≫ α_ _ _ _

/-- Letter 1 of the nested source brick is `conjFront1` under `U_{Z₁} ⊗ −` (by definition). -/
theorem srcAcrossZNest1F_eq_conj {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) {Zrn : B}
    (E_r : Zrn ⟶ Zr ⊗ (W ⊗ T)) :
    srcAcrossZNest1F S Z₁ Zr W T E_r =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso
          (tlComp₂₂ Z₁ (conjFront1
            (whiskerRightIso (tensorLeftComp z₁ (𝟙 z₂ ⊗ₘ E_r) (assocInv z₂ Zr (W ⊗ T))).symm
                (assocInv z₁ (z₂ ⊗ Zr) (W ⊗ T)) ≪≫ α_ _ _ _)
            (srcBottomPast S E_r).symm (srcRegroupInv S Zr (W ⊗ T)).symm))
          (assocInv Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) (W ⊗ T)) ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ E_r) (assocInvNat (𝟙 Z₁) (srcAt S Zr) (𝟙 (W ⊗ T))) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerLeftIso ((𝟙 Z₁ ⊗ₘ E_r) ≫ assocInv Z₁ Zr (W ⊗ T))
          (tensorIdRight (𝟙 Z₁ ⊗ₘ srcAt S Zr) W T).symm := rfl

/-- **Letter 1 of the nested source brick** is letter 1 of the plain brick conjugated by the carry of the source past
`E_r` (`tlComp₂₂_conjFront1`). -/
theorem srcAcrossZNest1F_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) {Zrn : B}
    (E_r : Zrn ⟶ Zr ⊗ (W ⊗ T)) :
    srcAcrossZNest1F S Z₁ Zr W T E_r =
      conjFront (srcAcrossZ1F S Z₁ Zr W T) (Iso.refl ((𝟙 Z₁ ⊗ₘ E_r) ≫ assocInv Z₁ Zr (W ⊗ T)))
        (srcNest1Split Z₁ Zr W T E_r) (tlComp₂₂ Z₁ (srcBottomPast S E_r).symm) := by
  rw [srcAcrossZNest1F_eq_conj]
  ext
  simp only [conjFront, srcAcrossZ1F, srcNest1Split, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.comp_id, id_whiskerRight,
    tlComp₂₂_conjFront1]
  bicategory

/-- The content of the last letter of the nested source brick under `U_W ⊗ −`
(`srcAcrossZNest7F S Z₁ Zr W T E'_r = tlComp₂₂ W (srcAcrossZNest7Core S Z₁ Zr T E'_r)`). -/
def srcAcrossZNest7Core {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr T : B) {Zrn' : B} (E'_r : Zr ⊗ T ⟶ Zrn') :
    ((𝟙 Z₁ ⊗ₘ srcAt S Zr) ⊗ₘ 𝟙 T) ≫
        (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫
          (𝟙 Z₁ ⊗ₘ (assoc z₁ (z₂ ⊗ Zr) T ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ Zr T ≫ (𝟙 z₂ ⊗ₘ E'_r)))))) ≅
      (assoc Z₁ Zr T ≫ (𝟙 Z₁ ⊗ₘ E'_r)) ≫ (𝟙 Z₁ ⊗ₘ srcAt S Zrn') :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocNat (𝟙 Z₁) (srcAt S Zr) (𝟙 T)) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc Z₁ Zr T)
      (tlComp₂₂ Z₁
        (whiskerLeftIso (srcAt S Zr ⊗ₘ 𝟙 T)
            (whiskerLeftIso (assoc z₁ (z₂ ⊗ Zr) T)
                (tensorLeftComp z₁ (assoc z₂ Zr T) (𝟙 z₂ ⊗ₘ E'_r)).symm ≪≫
              (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso (srcRegroup S Zr T).symm (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r)) ≪≫
          (srcBottomPast S E'_r).symm)) ≪≫
    (α_ _ _ _).symm

theorem srcAcrossZNest7F_eq_tlComp₂₂ {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) {Zrn' : B}
    (E'_r : Zr ⊗ T ⟶ Zrn') :
    srcAcrossZNest7F S Z₁ Zr W T E'_r = tlComp₂₂ W (srcAcrossZNest7Core S Z₁ Zr T E'_r) := rfl

/-- The re-nesting word of the last letter of the nested source brick splits off `U_{Z₁} ⊗ (U ⊗ (U ⊗ E'_r))` at the
end (the `z₁`-tensorator and the `Z₁`-tensorator). -/
def srcNest7Split (z₁ z₂ Z₁ Zr T : B) {Zrn' : B} (E'_r : Zr ⊗ T ⟶ Zrn') :
    assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫
        (𝟙 Z₁ ⊗ₘ (assoc z₁ (z₂ ⊗ Zr) T ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ Zr T ≫ (𝟙 z₂ ⊗ₘ E'_r))))) ≅
      (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫ (𝟙 Z₁ ⊗ₘ srcNest z₁ z₂ Zr T)) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r))) :=
  whiskerLeftIso (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T)
      (tlWhisk Z₁ (whiskerLeftIso (assoc z₁ (z₂ ⊗ Zr) T) (tensorLeftComp z₁ (assoc z₂ Zr T) (𝟙 z₂ ⊗ₘ E'_r)).symm ≪≫
          (α_ _ _ _).symm) ≪≫
        (tensorLeftComp Z₁ (srcNest z₁ z₂ Zr T) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r))).symm) ≪≫
    (α_ _ _ _).symm

/-- The content of the nested last letter is `conjBack1` under `U_{Z₁} ⊗ −` (by definition). -/
theorem srcAcrossZNest7Core_eq_conj {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr T : B) {Zrn' : B}
    (E'_r : Zr ⊗ T ⟶ Zrn') :
    srcAcrossZNest7Core S Z₁ Zr T E'_r =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocNat (𝟙 Z₁) (srcAt S Zr) (𝟙 T)) _ ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (assoc Z₁ Zr T)
          (tlComp₂₂ Z₁ (conjBack1 (srcRegroup S Zr T).symm
            (whiskerLeftIso (assoc z₁ (z₂ ⊗ Zr) T) (tensorLeftComp z₁ (assoc z₂ Zr T) (𝟙 z₂ ⊗ₘ E'_r)).symm ≪≫
              (α_ _ _ _).symm)
            (srcBottomPast S E'_r).symm)) ≪≫
        (α_ _ _ _).symm := rfl

/-- **The content of the nested last letter** is the plain content conjugated by the carry of the source past `E'_r`
(`tlComp₂₂_conjBack1`, one interchange). -/
theorem srcAcrossZNest7Core_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr T : B) {Zrn' : B}
    (E'_r : Zr ⊗ T ⟶ Zrn') :
    srcAcrossZNest7Core S Z₁ Zr T E'_r =
      conjBack (srcAcrossZ7Core S Z₁ Zr T) (Iso.refl (assoc Z₁ Zr T ≫ (𝟙 Z₁ ⊗ₘ E'_r)))
        (srcNest7Split z₁ z₂ Z₁ Zr T E'_r) (tlComp₂₂ Z₁ (srcBottomPast S E'_r).symm) := by
  rw [srcAcrossZNest7Core_eq_conj]
  ext
  simp only [conjBack, srcAcrossZ7Core, srcNest7Split, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.comp_id, id_whiskerRight,
    tlComp₂₂_conjBack1, srcNest]
  calc _ = 𝟙 (((𝟙 Z₁ ⊗ₘ srcAt S Zr) ⊗ₘ 𝟙 T) ≫ (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫ (𝟙 Z₁ ⊗ₘ (assoc z₁ (z₂ ⊗ Zr) T ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ Zr T ≫ (𝟙 z₂ ⊗ₘ E'_r))))))) ⊗≫ ((assocNat (𝟙 Z₁) (srcAt S Zr) (𝟙 T)).hom ▷ (𝟙 Z₁ ⊗ₘ (assoc z₁ (z₂ ⊗ Zr) T ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ Zr T ≫ (𝟙 z₂ ⊗ₘ E'_r))))) ≫ (assoc Z₁ Zr T ≫ (𝟙 Z₁ ⊗ₘ (srcAt S Zr ⊗ₘ 𝟙 T))) ◁ ((tlWhisk Z₁ (whiskerLeftIso (assoc z₁ (z₂ ⊗ Zr) T) (tensorLeftComp z₁ (assoc z₂ Zr T) (𝟙 z₂ ⊗ₘ E'_r)).symm ≪≫ (α_ _ _ _).symm)).hom ≫ (tensorLeftComp Z₁ (assoc z₁ (z₂ ⊗ Zr) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ Zr T)) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r))).inv)) ⊗≫
        assoc Z₁ Zr T ◁ ((tlComp₂₁ Z₁ (srcRegroup S Zr T).symm).hom ▷ (𝟙 Z₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r)))) ⊗≫ assoc Z₁ Zr T ◁ (tlComp₂₂ Z₁ (srcBottomPast S E'_r).symm).hom ⊗≫ 𝟙 ((assoc Z₁ Zr T ≫ (𝟙 Z₁ ⊗ₘ E'_r)) ≫ (𝟙 Z₁ ⊗ₘ srcAt S Zrn')) := by
          bicategory
    _ = 𝟙 (((𝟙 Z₁ ⊗ₘ srcAt S Zr) ⊗ₘ 𝟙 T) ≫ (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫ (𝟙 Z₁ ⊗ₘ (assoc z₁ (z₂ ⊗ Zr) T ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ Zr T ≫ (𝟙 z₂ ⊗ₘ E'_r))))))) ⊗≫ ((((𝟙 Z₁ ⊗ₘ srcAt S Zr) ⊗ₘ 𝟙 T) ≫ assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T) ◁ ((tlWhisk Z₁ (whiskerLeftIso (assoc z₁ (z₂ ⊗ Zr) T) (tensorLeftComp z₁ (assoc z₂ Zr T) (𝟙 z₂ ⊗ₘ E'_r)).symm ≪≫ (α_ _ _ _).symm)).hom ≫ (tensorLeftComp Z₁ (assoc z₁ (z₂ ⊗ Zr) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ Zr T)) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r))).inv) ≫ (assocNat (𝟙 Z₁) (srcAt S Zr) (𝟙 T)).hom ▷ ((𝟙 Z₁ ⊗ₘ (assoc z₁ (z₂ ⊗ Zr) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ Zr T))) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r))))) ⊗≫
        assoc Z₁ Zr T ◁ ((tlComp₂₁ Z₁ (srcRegroup S Zr T).symm).hom ▷ (𝟙 Z₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r)))) ⊗≫ assoc Z₁ Zr T ◁ (tlComp₂₂ Z₁ (srcBottomPast S E'_r).symm).hom ⊗≫ 𝟙 ((assoc Z₁ Zr T ≫ (𝟙 Z₁ ⊗ₘ E'_r)) ≫ (𝟙 Z₁ ⊗ₘ srcAt S Zrn')) := by
          rw [← whisker_exchange]
    _ = _ := by
          bicategory

/-- **The last letter of the nested source brick** is the last letter of the plain brick conjugated by the carry of the
source past `E'_r`, under `U_W ⊗ −` (`srcAcrossZNest7Core_eq` lifted by `tlComp₂₂_conjBack`). -/
theorem srcAcrossZNest7F_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) {Zrn' : B}
    (E'_r : Zr ⊗ T ⟶ Zrn') :
    srcAcrossZNest7F S Z₁ Zr W T E'_r =
      conjBack (srcAcrossZ7F S Z₁ Zr W T)
        (tlWhisk W (Iso.refl (assoc Z₁ Zr T ≫ (𝟙 Z₁ ⊗ₘ E'_r))) ≪≫
          (tensorLeftComp W (assoc Z₁ Zr T) (𝟙 Z₁ ⊗ₘ E'_r)).symm)
        (tlWhisk W (srcNest7Split z₁ z₂ Z₁ Zr T E'_r) ≪≫
          (tensorLeftComp W (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫ (𝟙 Z₁ ⊗ₘ srcNest z₁ z₂ Zr T))
            (𝟙 Z₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r)))).symm)
        (tlComp₂₂ W (tlComp₂₂ Z₁ (srcBottomPast S E'_r).symm)) := by
  rw [srcAcrossZNest7F_eq_tlComp₂₂, srcAcrossZ7F_eq_tlComp₂₂, srcAcrossZNest7Core_eq, tlComp₂₂_conjBack]

/-- **The nested source brick is the plain brick with conjugated end cells** (`srcAcrossZNest1F_eq`,
`srcAcrossZNest7F_eq`); `srcAcrossCore_conj` then writes it as the plain brick conjugated by the carries. -/
theorem srcAcrossZNestF_eq_conj {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W T : B) {Zrn Zrn' : B}
    (E_r : Zrn ⟶ Zr ⊗ (W ⊗ T)) (E'_r : Zr ⊗ T ⟶ Zrn') :
    srcAcrossZNestF S Z₁ Zr W T E_r E'_r =
      srcAcrossCore
        (conjFront (srcAcrossZ1F S Z₁ Zr W T) (Iso.refl ((𝟙 Z₁ ⊗ₘ E_r) ≫ assocInv Z₁ Zr (W ⊗ T)))
          (srcNest1Split Z₁ Zr W T E_r) (tlComp₂₂ Z₁ (srcBottomPast S E_r).symm))
        (conjBack (srcAcrossZ7F S Z₁ Zr W T)
          (tlWhisk W (Iso.refl (assoc Z₁ Zr T ≫ (𝟙 Z₁ ⊗ₘ E'_r))) ≪≫
            (tensorLeftComp W (assoc Z₁ Zr T) (𝟙 Z₁ ⊗ₘ E'_r)).symm)
          (tlWhisk W (srcNest7Split z₁ z₂ Z₁ Zr T E'_r) ≪≫
            (tensorLeftComp W (assoc Z₁ (z₁ ⊗ (z₂ ⊗ Zr)) T ≫ (𝟙 Z₁ ⊗ₘ srcNest z₁ z₂ Zr T))
              (𝟙 Z₁ ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E'_r)))).symm)
          (tlComp₂₂ W (tlComp₂₂ Z₁ (srcBottomPast S E'_r).symm))) := by
  rw [srcAcrossZNestF, srcAcrossZNest1F_eq, srcAcrossZNest7F_eq]

end SrcEnds

section SinkBrick

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The sink brick at composite nestings is the brick at the inner nestings with conjugated end cells**
(`sinkAcrossZ1F_comp`, `sinkAcrossZ7F_comp`); `srcAcrossCore_conj` then writes it as the inner brick conjugated by the
carries of the sink past `E₀` and `E'₂`. -/
theorem sinkAcrossZF_comp {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z W T : B) {Zn₀ Zn Zn'₁ Zn'₂ : B} (E₀ : Zn₀ ⟶ Zn)
    (E₁ : Zn ⟶ Z ⊗ (W ⊗ T)) (E'₁ : Z ⊗ T ⟶ Zn'₁) (E'₂ : Zn'₁ ⟶ Zn'₂) :
    sinkAcrossZF F Z W T (E₀ ≫ E₁) (E'₁ ≫ E'₂) =
      srcAcrossCore
        (conjFront (sinkAcrossZ1F F Z W T E₁) (sinkNest1Split y₁ y₂ Z W T E₀ E₁) (Iso.refl (E₀ ≫ E₁))
          (sinkBottomPast F E₀).symm)
        (conjBack (sinkAcrossZ7F F Z W T E'₁)
          (tlWhisk W (sinkNest7Split y₁ y₂ Z T E'₁ E'₂) ≪≫
            (tensorLeftComp W (assoc y₁ (y₂ ⊗ Z) T ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ Z T ≫ (𝟙 y₂ ⊗ₘ E'₁))))
              (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E'₂))).symm)
          (tlWhisk W (Iso.refl (E'₁ ≫ E'₂)) ≪≫ (tensorLeftComp W E'₁ E'₂).symm)
          (tlComp₂₂ W (sinkBottomPast F E'₂).symm)) := by
  rw [sinkAcrossZF_eq_core, sinkAcrossZ1F_comp, sinkAcrossZ7F_comp]

end SinkBrick

end

end Cattrace
