import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassMirror
import Cattrace.Bicategory.ComponentModification
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Cattrace.Bicategory.StrongTransWhisker

/-!
# A pseudofunctor carries a LEFT passenger route to the left route of the images (abstract, any pseudofunctor)

Proved, no `sorry`, for an ARBITRARY pseudofunctor `F : C ⥤ᵖ D` of bicategories (proved by SHEAF G4 hand PS3, 2026-12-02). The left
mirror of `Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassFunctor`. A LEFT ROUTE in `C` is an isomorphism `χ : l_z ≅ l ⊙ b_z`
(the word `l_z` gives up the passenger letter `b_z` to the right; `….Passenger.PassMirror`). `F` carries it to `F l_z ≅ F l ⊙ F b_z`;
between given splittings `σ_z : F l_z ≅ l_z'`, `σ : F l ≅ l'` of the images of the two words the carried route is
`splitRouteL F χ σ_z σ`. The lemmas:

* `splitRouteL_passCrossL`, `splitRouteL_passCrossL₀`: one more crossing to the right — `Passenger.passCrossL a' k_z χ` goes to
  `Passenger.passCrossL (F a') (postNat F k_z) …` (the crossing cell carried through `F`: the landed `Cattrace.postNat`);
* `splitRouteL_whiskerLeft`: a route preceded by a letter `m` that it does not touch;
* `splitRouteL_reb`: re-bracketing of the two words (in `C` and, compatibly, of their splittings in `D`);
* `map₂_passHead_split`: the merge with a box letter `b_N` when the merged letter is the composite `b_z ⊙ b_N` itself;
* `splitR₅_reb₄`: the splitting of a right-nested five-letter word and of its left-nested re-bracketing agree (the pseudofunctor's
  associativity coherence, Mathlib's `Pseudofunctor.mapComp_assoc_right_hom` twice and one interchange);
* **`map₂_boxPass_tailRouteL`** (with `tailRouteL`, `splitRouteL_tailRouteL`): the passenger leaves the SECOND letter of a five-letter
  word `x₀ ⊙ c_z ⊙ a ⊙ e ⊙ r`, crosses `a`, `e`, `r` inside a box `M ⊙ (−) ⊙ N`, and joins `N`: `F` on that 2-cell, between the boxes
  split into their seven letters, is `Passenger.passHead` of the route of the images.

**Proof.** The pseudofunctor's compatibility with whiskering and the associator (Mathlib's `map₂_whisker_left`,
`map₂_whisker_right`, `map₂_associator`), cancellation of the composition constraints, and one interchange.

**Source.** No document states it; it is the agents' bookkeeping. **Use.** `F = − ⊗ U_W`
(`Cattrace.MonoidalBicategory.tensorRight W`), in later modules of G4's direct route for the weak big square.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace Cattrace.Passenger

section Words

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The re-bracketing of a five-letter word: right-nested to "first letter, then the left-nested rest". -/
def reb₄ {P Q W₀ W₁ W₂ W₃ : C} (x₀ : P ⟶ Q) (c : Q ⟶ W₀) (a : W₀ ⟶ W₁) (e : W₁ ⟶ W₂) (r : W₂ ⟶ W₃) :
    x₀ ≫ c ≫ a ≫ e ≫ r ≅ x₀ ≫ (((c ≫ a) ≫ e) ≫ r) :=
  whiskerLeftIso x₀ ((α_ c a (e ≫ r)).symm ≪≫ (α_ (c ≫ a) e r).symm)

/-- **The left route of a five-letter word whose second letter holds the passenger**: `x₀ ⊙ c_z ⊙ a ⊙ e ⊙ r ≅ (x₀ ⊙ c ⊙ a ⊙ e ⊙ r) ⊙ z`
— the letter `c_z` gives the passenger letter up (`t`), which crosses `a`, `e`, `r` (`k₁`, `k₂`, `k₃`). -/
def tailRouteL {P Q W₀ W₁ W₂ W₃ : C} (x₀ : P ⟶ Q) {c cz : Q ⟶ W₀} (a : W₀ ⟶ W₁) (e : W₁ ⟶ W₂) (r : W₂ ⟶ W₃)
    {z₃ : W₀ ⟶ W₀} {z₂ : W₁ ⟶ W₁} {z₁ : W₂ ⟶ W₂} {z : W₃ ⟶ W₃}
    (t : cz ≅ c ≫ z₃) (k₁ : z₃ ≫ a ≅ a ≫ z₂) (k₂ : z₂ ≫ e ≅ e ≫ z₁) (k₃ : z₁ ≫ r ≅ r ≫ z) :
    x₀ ≫ cz ≫ a ≫ e ≫ r ≅ (x₀ ≫ c ≫ a ≫ e ≫ r) ≫ z :=
  reb₄ x₀ cz a e r ≪≫ whiskerLeftIso x₀ (passCrossL r k₃ (passCrossL e k₂ (passCrossL a k₁ t))) ≪≫
    (α_ x₀ (((c ≫ a) ≫ e) ≫ r) z).symm ≪≫ whiskerRightIso (reb₄ x₀ c a e r).symm z

end Words

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- The image of a left route `χ : l_z ≅ l ⊙ b_z` under `F`, between given splittings `σ_z`, `σ` of the images of the two words. -/
def splitRouteL {Y W : C} {bz : W ⟶ W} {l lz : Y ⟶ W} (χ : lz ≅ l ≫ bz) {lz' l' : F.obj Y ⟶ F.obj W}
    (σz : F.map lz ≅ lz') (σ : F.map l ≅ l') : lz' ≅ l' ≫ F.map bz :=
  σz.symm ≪≫ F.map₂Iso χ ≪≫ F.mapComp l bz ≪≫ whiskerRightIso σ (F.map bz)

/-- `F` on a crossing to the right, unsplit: cancellation of the composition constraints. -/
theorem map₂_passCrossL {Y W V' : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (a' : W ⟶ V') {bz' : V' ⟶ V'}
    (kz : bz ≫ a' ≅ a' ≫ bz') (χ : lz ≅ l ≫ bz) :
    F.map₂ (passCrossL a' kz χ).hom ≫ (F.mapComp (l ≫ a') bz').hom ≫ (F.mapComp l a').hom ▷ F.map bz' =
      (F.mapComp lz a').hom ≫ (F.map₂ χ.hom ≫ (F.mapComp l bz).hom) ▷ F.map a' ≫ (α_ _ _ _).hom ≫
        F.map l ◁ (postNat F kz).hom ≫ (α_ _ _ _).inv := by
  simp only [passCrossL, postNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, comp_whiskerRight, inv_hom_whiskerRight, Category.comp_id]

/-- **A pseudofunctor carries a crossing to the right to the crossing of the images**, between the split words. -/
theorem splitRouteL_passCrossL {Y W V' : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (a' : W ⟶ V') {bz' : V' ⟶ V'}
    (kz : bz ≫ a' ≅ a' ≫ bz') (χ : lz ≅ l ≫ bz) {lz' l' : F.obj Y ⟶ F.obj W} (σz : F.map lz ≅ lz') (σ : F.map l ≅ l') :
    splitRouteL F (passCrossL a' kz χ) (F.mapComp lz a' ≪≫ whiskerRightIso σz (F.map a'))
        (F.mapComp l a' ≪≫ whiskerRightIso σ (F.map a')) =
      passCrossL (F.map a') (postNat F kz) (splitRouteL F χ σz σ) := by
  have h := map₂_passCrossL F a' kz χ
  ext
  simp only [splitRouteL, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_hom]
  calc _ = 𝟙 _ ⊗≫ σz.inv ▷ F.map a' ⊗≫ ((F.mapComp lz a').inv ≫ (F.map₂ (passCrossL a' kz χ).hom ≫
            (F.mapComp (l ≫ a') bz').hom ≫ (F.mapComp l a').hom ▷ F.map bz')) ⊗≫ (σ.hom ▷ F.map a') ▷ F.map bz' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ σz.inv ▷ F.map a' ⊗≫ (F.map₂ χ.hom ≫ (F.mapComp l bz).hom) ▷ F.map a' ⊗≫
          (F.map l ◁ (postNat F kz).hom ≫ σ.hom ▷ (F.map a' ≫ F.map bz')) ⊗≫ 𝟙 _ := by
        rw [h, Iso.inv_hom_id_assoc]
        bicategory
    _ = 𝟙 _ ⊗≫ σz.inv ▷ F.map a' ⊗≫ (F.map₂ χ.hom ≫ (F.mapComp l bz).hom) ▷ F.map a' ⊗≫
          (σ.hom ▷ (F.map bz ≫ F.map a') ≫ l' ◁ (postNat F kz).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [passCrossL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          PrelaxFunctor.map₂Iso_hom]
        bicategory

/-- `splitRouteL_passCrossL` when the two words are single letters (no splitting below). -/
theorem splitRouteL_passCrossL₀ {Y W V' : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (a' : W ⟶ V') {bz' : V' ⟶ V'}
    (kz : bz ≫ a' ≅ a' ≫ bz') (χ : lz ≅ l ≫ bz) :
    splitRouteL F (passCrossL a' kz χ) (F.mapComp lz a') (F.mapComp l a') =
      passCrossL (F.map a') (postNat F kz) (F.map₂Iso χ ≪≫ F.mapComp l bz) := by
  have h := map₂_passCrossL F a' kz χ
  ext
  simp only [splitRouteL, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  rw [h, Iso.inv_hom_id_assoc]
  simp only [passCrossL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]

/-- `F` on a route preceded by an untouched letter, unsplit. -/
theorem map₂_route_whiskerLeft {X Y W : C} (m : X ⟶ Y) {l lz : Y ⟶ W} {bz : W ⟶ W} (χ : lz ≅ l ≫ bz) :
    F.map₂ (m ◁ χ.hom ≫ (α_ m l bz).inv) ≫ (F.mapComp (m ≫ l) bz).hom ≫ (F.mapComp m l).hom ▷ F.map bz =
      (F.mapComp m lz).hom ≫ F.map m ◁ (F.map₂ χ.hom ≫ (F.mapComp l bz).hom) ≫ (α_ _ _ _).inv := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator_inv, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_comp, inv_hom_whiskerRight, Category.comp_id]

/-- **A route preceded by a letter `m` it does not touch**, between the split words. -/
theorem splitRouteL_whiskerLeft {X Y W : C} (m : X ⟶ Y) {l lz : Y ⟶ W} {bz : W ⟶ W} (χ : lz ≅ l ≫ bz)
    {lz' l' : F.obj Y ⟶ F.obj W} (σz : F.map lz ≅ lz') (σ : F.map l ≅ l') :
    splitRouteL F (whiskerLeftIso m χ ≪≫ (α_ m l bz).symm) (F.mapComp m lz ≪≫ whiskerLeftIso (F.map m) σz)
        (F.mapComp m l ≪≫ whiskerLeftIso (F.map m) σ) =
      whiskerLeftIso (F.map m) (splitRouteL F χ σz σ) ≪≫ (α_ (F.map m) l' (F.map bz)).symm := by
  have h := map₂_route_whiskerLeft F m χ
  ext
  simp only [splitRouteL, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  calc _ = 𝟙 _ ⊗≫ F.map m ◁ σz.inv ⊗≫ ((F.mapComp m lz).inv ≫ (F.map₂ (m ◁ χ.hom ≫ (α_ m l bz).inv) ≫
            (F.mapComp (m ≫ l) bz).hom ≫ (F.mapComp m l).hom ▷ F.map bz)) ⊗≫ (F.map m ◁ σ.hom) ▷ F.map bz ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [h, Iso.inv_hom_id_assoc]
        bicategory

/-- **Re-bracketing the two words of a route**: if the splittings of the re-bracketed words are the re-bracketed splittings
(`hz`, `h`), the carried route is re-bracketed in the same way. -/
theorem splitRouteL_reb {Y W : C} {bz : W ⟶ W} {l₁ l₂ lz₁ lz₂ : Y ⟶ W} (ρz : lz₁ ≅ lz₂) (ρ : l₁ ≅ l₂) (χ : lz₂ ≅ l₂ ≫ bz)
    {lz₁' l₁' lz₂' l₂' : F.obj Y ⟶ F.obj W} (σz₁ : F.map lz₁ ≅ lz₁') (σ₁ : F.map l₁ ≅ l₁') (σz₂ : F.map lz₂ ≅ lz₂')
    (σ₂ : F.map l₂ ≅ l₂') (ρz' : lz₁' ≅ lz₂') (ρ' : l₁' ≅ l₂')
    (hz : F.map₂ ρz.hom ≫ σz₂.hom = σz₁.hom ≫ ρz'.hom) (h : F.map₂ ρ.hom ≫ σ₂.hom = σ₁.hom ≫ ρ'.hom) :
    splitRouteL F (ρz ≪≫ χ ≪≫ whiskerRightIso ρ.symm bz) σz₁ σ₁ =
      ρz' ≪≫ splitRouteL F χ σz₂ σ₂ ≪≫ whiskerRightIso ρ'.symm (F.map bz) := by
  have hz' : σz₁.inv ≫ F.map₂ ρz.hom = ρz'.hom ≫ σz₂.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hz]
  have h' : (F.map₂Iso ρ).inv ≫ σ₁.hom = σ₂.hom ≫ ρ'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h.symm
  have hw : F.map₂ (ρ.inv ▷ bz) ≫ (F.mapComp l₁ bz).hom = (F.mapComp l₂ bz).hom ≫ (F.map₂Iso ρ).inv ▷ F.map bz := by
    simp only [Pseudofunctor.map₂_whisker_right, PrelaxFunctor.map₂Iso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  ext
  simp only [splitRouteL, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Category.assoc]
  calc _ = (σz₁.inv ≫ F.map₂ ρz.hom) ≫ F.map₂ χ.hom ≫ (F.map₂ (ρ.inv ▷ bz) ≫ (F.mapComp l₁ bz).hom) ≫ σ₁.hom ▷ F.map bz := by
        simp only [Category.assoc]
    _ = ρz'.hom ≫ σz₂.inv ≫ F.map₂ χ.hom ≫ (F.mapComp l₂ bz).hom ≫ ((F.map₂Iso ρ).inv ≫ σ₁.hom) ▷ F.map bz := by
        rw [hz', hw]
        simp only [Category.assoc, comp_whiskerRight]
    _ = _ := by
        rw [h']
        simp only [comp_whiskerRight]

/-- `F` on the merge with the box letter behind the word, unsplit. -/
theorem map₂_passHead_refl {Y W V : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (bN : W ⟶ V) (χ : lz ≅ l ≫ bz) :
    F.map₂ (χ.hom ▷ bN ≫ (α_ l bz bN).hom) ≫ (F.mapComp l (bz ≫ bN)).hom =
      (F.mapComp lz bN).hom ≫ (F.map₂ χ.hom ≫ (F.mapComp l bz).hom) ▷ F.map bN ≫ (α_ _ _ _).hom ≫
        F.map l ◁ (F.mapComp bz bN).inv := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_whiskerRight, Category.comp_id]

/-- **`F` on the merge of the passenger with the box letter `b_N`** (the merged letter being `b_z ⊙ b_N`), between the split words:
the 2-cell `χ ▷ b_N ; a : l_z ⊙ b_N ≅ l ⊙ (b_z ⊙ b_N)` goes to `Passenger.passHead (F b_N) (F_{b_z,b_N})⁻¹` of the split route. -/
theorem map₂_passHead_split {Y W V : C} {l lz : Y ⟶ W} {bz : W ⟶ W} (bN : W ⟶ V) (χ : lz ≅ l ≫ bz)
    {lz' l' : F.obj Y ⟶ F.obj W} (σz : F.map lz ≅ lz') (σ : F.map l ≅ l') :
    F.map₂ (whiskerRightIso χ bN ≪≫ α_ l bz bN).hom ≫
        (F.mapComp l (bz ≫ bN) ≪≫ whiskerRightIso σ (F.map (bz ≫ bN))).hom =
      (F.mapComp lz bN ≪≫ whiskerRightIso σz (F.map bN)).hom ≫
        (passHead (F.map bN) (F.mapComp bz bN).symm (splitRouteL F χ σz σ)).hom := by
  have h := map₂_passHead_refl F bN χ
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  calc _ = (F.map₂ (χ.hom ▷ bN ≫ (α_ l bz bN).hom) ≫ (F.mapComp l (bz ≫ bN)).hom) ≫ σ.hom ▷ F.map (bz ≫ bN) := by
        rw [Category.assoc]
    _ = 𝟙 _ ⊗≫ (F.mapComp lz bN).hom ⊗≫ (F.map₂ χ.hom ≫ (F.mapComp l bz).hom) ▷ F.map bN ⊗≫
          (F.map l ◁ (F.mapComp bz bN).inv ≫ σ.hom ▷ F.map (bz ≫ bN)) ⊗≫ 𝟙 _ := by
        rw [h]
        bicategory
    _ = 𝟙 _ ⊗≫ (F.mapComp lz bN).hom ⊗≫ (F.map₂ χ.hom ≫ (F.mapComp l bz).hom) ▷ F.map bN ⊗≫
          (σ.hom ▷ (F.map bz ≫ F.map bN) ≫ l' ◁ (F.mapComp bz bN).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (F.mapComp lz bN).hom ⊗≫ (σz.hom ≫ σz.inv) ▷ F.map bN ⊗≫
          (F.map₂ χ.hom ≫ (F.mapComp l bz).hom) ▷ F.map bN ⊗≫
          (σ.hom ▷ (F.map bz ≫ F.map bN) ≫ l' ◁ (F.mapComp bz bN).inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = _ := by
        simp only [passHead, splitRouteL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          PrelaxFunctor.map₂Iso_hom]
        bicategory

/-! ### The five-letter word -/

section Five

variable {P Q W₀ W₁ W₂ W₃ : C} (x₀ : P ⟶ Q) (c : Q ⟶ W₀) (a : W₀ ⟶ W₁) (e : W₁ ⟶ W₂) (r : W₂ ⟶ W₃)

/-- The image of the right-nested five-letter word, split into its letters by the composition constraints. -/
def splitR₅ : F.map (x₀ ≫ c ≫ a ≫ e ≫ r) ≅ F.map x₀ ≫ F.map c ≫ F.map a ≫ F.map e ≫ F.map r :=
  F.mapComp x₀ (c ≫ a ≫ e ≫ r) ≪≫
    whiskerLeftIso (F.map x₀)
      (F.mapComp c (a ≫ e ≫ r) ≪≫
        whiskerLeftIso (F.map c) (F.mapComp a (e ≫ r) ≪≫ whiskerLeftIso (F.map a) (F.mapComp e r)))

/-- The image of the word "first letter, then the left-nested rest", split into its letters. -/
def splitL₅ : F.map (x₀ ≫ (((c ≫ a) ≫ e) ≫ r)) ≅ F.map x₀ ≫ (((F.map c ≫ F.map a) ≫ F.map e) ≫ F.map r) :=
  F.mapComp x₀ (((c ≫ a) ≫ e) ≫ r) ≪≫
    whiskerLeftIso (F.map x₀)
      (F.mapComp ((c ≫ a) ≫ e) r ≪≫
        whiskerRightIso (F.mapComp (c ≫ a) e ≪≫ whiskerRightIso (F.mapComp c a) (F.map e)) (F.map r))

/-- The two splittings of four letters agree up to the re-bracketing (the associativity coherence of `F`). -/
theorem split₄_reb :
    F.map₂ ((α_ c a (e ≫ r)).inv ≫ (α_ (c ≫ a) e r).inv) ≫ (F.mapComp ((c ≫ a) ≫ e) r).hom ≫
        ((F.mapComp (c ≫ a) e).hom ≫ (F.mapComp c a).hom ▷ F.map e) ▷ F.map r =
      ((F.mapComp c (a ≫ e ≫ r)).hom ≫ F.map c ◁ ((F.mapComp a (e ≫ r)).hom ≫ F.map a ◁ (F.mapComp e r).hom)) ≫
        (α_ (F.map c) (F.map a) (F.map e ≫ F.map r)).inv ≫ (α_ (F.map c ≫ F.map a) (F.map e) (F.map r)).inv := by
  have h₁ := F.mapComp_assoc_right_hom c a (e ≫ r)
  have h₂ := F.mapComp_assoc_right_hom (c ≫ a) e r
  symm
  calc _ = 𝟙 _ ⊗≫ ((F.mapComp c (a ≫ e ≫ r)).hom ≫ F.map c ◁ (F.mapComp a (e ≫ r)).hom) ⊗≫
          (F.map c ≫ F.map a) ◁ (F.mapComp e r).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ c a (e ≫ r)).inv ⊗≫ (F.mapComp (c ≫ a) (e ≫ r)).hom ⊗≫
          ((F.mapComp c a).hom ▷ F.map (e ≫ r) ≫ (F.map c ≫ F.map a) ◁ (F.mapComp e r).hom) ⊗≫ 𝟙 _ := by
        rw [h₁]
        bicategory
    _ = 𝟙 _ ⊗≫ F.map₂ (α_ c a (e ≫ r)).inv ⊗≫
          ((F.mapComp (c ≫ a) (e ≫ r)).hom ≫ F.map (c ≫ a) ◁ (F.mapComp e r).hom) ⊗≫
          (F.mapComp c a).hom ▷ (F.map e ≫ F.map r) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [h₂]
        simp only [PrelaxFunctor.map₂_comp]
        bicategory

/-- **The splitting of the right-nested five-letter word and of its re-bracketing agree.** -/
theorem splitR₅_reb₄ :
    F.map₂ (reb₄ x₀ c a e r).hom ≫ (splitL₅ F x₀ c a e r).hom =
      (splitR₅ F x₀ c a e r).hom ≫ (reb₄ (F.map x₀) (F.map c) (F.map a) (F.map e) (F.map r)).hom := by
  have h := split₄_reb F c a e r
  simp only [reb₄, splitL₅, splitR₅, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, h]

variable {cz : Q ⟶ W₀} {z₃ : W₀ ⟶ W₀} {z₂ : W₁ ⟶ W₁} {z₁ : W₂ ⟶ W₂} {z : W₃ ⟶ W₃}
  (t : cz ≅ c ≫ z₃) (k₁ : z₃ ≫ a ≅ a ≫ z₂) (k₂ : z₂ ≫ e ≅ e ≫ z₁) (k₃ : z₁ ≫ r ≅ r ≫ z)

/-- **The route of the five-letter word, carried through `F` between the split words**: the route of the images. -/
theorem splitRouteL_tailRouteL :
    splitRouteL F (tailRouteL x₀ a e r t k₁ k₂ k₃) (splitR₅ F x₀ cz a e r) (splitR₅ F x₀ c a e r) =
      tailRouteL (F.map x₀) (F.map a) (F.map e) (F.map r) (F.map₂Iso t ≪≫ F.mapComp c z₃) (postNat F k₁) (postNat F k₂)
        (postNat F k₃) := by
  have hr := splitRouteL_reb F (reb₄ x₀ cz a e r) (reb₄ x₀ c a e r)
    (whiskerLeftIso x₀ (passCrossL r k₃ (passCrossL e k₂ (passCrossL a k₁ t))) ≪≫ (α_ x₀ (((c ≫ a) ≫ e) ≫ r) z).symm)
    (splitR₅ F x₀ cz a e r) (splitR₅ F x₀ c a e r) (splitL₅ F x₀ cz a e r) (splitL₅ F x₀ c a e r)
    (reb₄ (F.map x₀) (F.map cz) (F.map a) (F.map e) (F.map r)) (reb₄ (F.map x₀) (F.map c) (F.map a) (F.map e) (F.map r))
    (splitR₅_reb₄ F x₀ cz a e r) (splitR₅_reb₄ F x₀ c a e r)
  have hs : splitRouteL F
        (whiskerLeftIso x₀ (passCrossL r k₃ (passCrossL e k₂ (passCrossL a k₁ t))) ≪≫ (α_ x₀ (((c ≫ a) ≫ e) ≫ r) z).symm)
        (splitL₅ F x₀ cz a e r) (splitL₅ F x₀ c a e r) =
      whiskerLeftIso (F.map x₀)
          (passCrossL (F.map r) (postNat F k₃)
            (passCrossL (F.map e) (postNat F k₂) (passCrossL (F.map a) (postNat F k₁) (F.map₂Iso t ≪≫ F.mapComp c z₃)))) ≪≫
        (α_ (F.map x₀) (((F.map c ≫ F.map a) ≫ F.map e) ≫ F.map r) (F.map z)).symm := by
    unfold splitL₅
    rw [splitRouteL_whiskerLeft, splitRouteL_passCrossL, splitRouteL_passCrossL, splitRouteL_passCrossL₀]
  rw [hs] at hr
  unfold tailRouteL
  simpa only [Iso.trans_assoc] using hr

/-- The image of the box `M ⊙ (x₀ ⊙ c ⊙ a ⊙ e ⊙ r) ⊙ N`, split into its seven letters. -/
def boxSplit₅ {X Y : C} (M : X ⟶ P) (N : W₃ ⟶ Y) :
    F.map (M ≫ ((x₀ ≫ c ≫ a ≫ e ≫ r) ≫ N)) ≅
      F.map M ≫ ((F.map x₀ ≫ F.map c ≫ F.map a ≫ F.map e ≫ F.map r) ≫ F.map N) :=
  F.mapComp M ((x₀ ≫ c ≫ a ≫ e ≫ r) ≫ N) ≪≫
    whiskerLeftIso (F.map M) (F.mapComp (x₀ ≫ c ≫ a ≫ e ≫ r) N ≪≫ whiskerRightIso (splitR₅ F x₀ c a e r) (F.map N))

/-- **A pseudofunctor on the box 2-cell `M ◁ (route ▷ N ; a)`, between the split boxes**: the passenger leaves the second letter of
the five-letter word, crosses its last three letters and joins the letter of `N`. -/
theorem map₂_boxPass_tailRouteL {X Y : C} (M : X ⟶ P) (N : W₃ ⟶ Y) :
    F.map₂ (whiskerLeftIso M (whiskerRightIso (tailRouteL x₀ a e r t k₁ k₂ k₃) N ≪≫ α_ (x₀ ≫ c ≫ a ≫ e ≫ r) z N)).hom ≫
        (boxSplit₅ F x₀ c a e r M (z ≫ N)).hom =
      (boxSplit₅ F x₀ cz a e r M N).hom ≫
        F.map M ◁ (passHead (F.map N) (F.mapComp z N).symm
          (tailRouteL (F.map x₀) (F.map a) (F.map e) (F.map r) (F.map₂Iso t ≪≫ F.mapComp c z₃) (postNat F k₁) (postNat F k₂)
            (postNat F k₃))).hom := by
  have h := map₂_passHead_split F N (tailRouteL x₀ a e r t k₁ k₂ k₃) (splitR₅ F x₀ cz a e r) (splitR₅ F x₀ c a e r)
  rw [splitRouteL_tailRouteL] at h
  simp only [boxSplit₅, Iso.trans_hom, whiskerLeftIso_hom, Pseudofunctor.map₂_whisker_left, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  simp only [Iso.trans_hom, Category.assoc] at h ⊢
  rw [h]

end Five

end Cattrace.Passenger
