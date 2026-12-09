import Cattrace.Bicategory.Monoidal.NecklaceWord
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# The Σ-commutation library, part 5: `Σ` at a cast

The lemmas that let the erasure of casts leave a pure Σ-word: two interchangers whose events are heterogeneously equal
(`HEq`, the events spelled on equal but different objects or strand lists) are heterogeneously equal; a cast between two
spellings of an event passes the interchanger (`eqToHom_comp`/`comp_eqToHom` forms, for either block); a cast whiskered
under a strand is a cast (`tlWhisk`, `tlComp₂₂` at `eqToIso`). Every proof is `subst`; no quasistrict field is used.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Mono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **`Σ` at heterogeneously equal events**: when the objects of the two events agree and the events are `HEq`, the two
interchangers are `HEq` (the transport of `blockInterchange` along equalities of objects). -/
theorem blockInterchange_congr_heq {X X₀ X' X₀' Y Y₀ Y' Y₀' : B} (hX : X = X₀) (hX' : X' = X₀') (hY : Y = Y₀)
    (hY' : Y' = Y₀') {f : X ⟶ X'} {f₀ : X₀ ⟶ X₀'} {g : Y ⟶ Y'} {g₀ : Y₀ ⟶ Y₀'} (hf : HEq f f₀) (hg : HEq g g₀) :
    HEq (blockInterchange f g) (blockInterchange f₀ g₀) := by
  subst hX hX' hY hY'
  cases hf
  cases hg
  rfl

/-- **A cast on the box passes `Σ`**: for `p : f = f'`, the cast between the two spellings of the source word followed by
`Σ_{f',g}` is `Σ_{f,g}` followed by the cast between the spellings of the target word. -/
theorem blockInterchange_eqToHom_left {X X' Y Y' : B} {f f' : X ⟶ X'} (p : f = f') (g : Y ⟶ Y') :
    eqToHom (congrArg (fun k => (𝟙 X ⊗ₘ g) ≫ (k ⊗ₘ 𝟙 Y')) p) ≫ (blockInterchange f' g).hom =
      (blockInterchange f g).hom ≫ eqToHom (congrArg (fun k => (k ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)) p) := by
  subst p
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **A cast on the event passes `Σ`**: for `q : g = g'`, as `blockInterchange_eqToHom_left` for the second block. -/
theorem blockInterchange_eqToHom_right {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (q : g = g') :
    eqToHom (congrArg (fun k => (𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) q) ≫ (blockInterchange f g').hom =
      (blockInterchange f g).hom ≫ eqToHom (congrArg (fun k => (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) q) := by
  subst q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The inverse of `Σ` passes a cast on the box (`blockInterchange_eqToHom_left` read backwards). -/
theorem blockInterchange_inv_eqToHom_left {X X' Y Y' : B} {f f' : X ⟶ X'} (p : f = f') (g : Y ⟶ Y') :
    eqToHom (congrArg (fun k => (k ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)) p) ≫ (blockInterchange f' g).inv =
      (blockInterchange f g).inv ≫ eqToHom (congrArg (fun k => (𝟙 X ⊗ₘ g) ≫ (k ⊗ₘ 𝟙 Y')) p) := by
  subst p
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The inverse of `Σ` passes a cast on the event. -/
theorem blockInterchange_inv_eqToHom_right {X X' Y Y' : B} (f : X ⟶ X') {g g' : Y ⟶ Y'} (q : g = g') :
    eqToHom (congrArg (fun k => (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) q) ≫ (blockInterchange f g').inv =
      (blockInterchange f g).inv ≫ eqToHom (congrArg (fun k => (𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) q) := by
  subst q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **A cast under a strand is a cast**: `U_x ⊗ −` of the cast along `h : a = a'` is the cast along `U_x ⊗ h`
(`tensor_map₂_id_eqToHom` in the engine's spelling `tlWhisk`). -/
theorem tlWhisk_eqToIso_hom (x : B) {Y Z : B} {a a' : Y ⟶ Z} (h : a = a') :
    (tlWhisk x (eqToIso h)).hom = eqToHom (congrArg (fun k => 𝟙 x ⊗ₘ k) h) := by
  subst h
  simp only [eqToIso_refl, tlWhisk_refl, Iso.refl_hom, eqToHom_refl]

/-- **A cast between two-event words under a strand**: `tlComp₂₂ x` of the cast along `h : a ≫ b = a' ≫ b'` is the cast
along `U_x ⊗ h` conjugated by the tensorators (the only non-cast factors; they are casts under R0). -/
theorem tlComp₂₂_eqToIso_hom (x : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (h : a ≫ b = a' ≫ b') :
    (tlComp₂₂ x (eqToIso h)).hom =
      (tensorLeftComp x a b).hom ≫ eqToHom (congrArg (fun k => 𝟙 x ⊗ₘ k) h) ≫ (tensorLeftComp x a' b').inv := by
  simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom, tlWhisk_eqToIso_hom]

end Mono

section Nest

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **`Σ` at a cast of the strand list**: the interchangers of a box with an event nested under two equal strand lists are
heterogeneously equal (`blockInterchange_cast_depth` of SIGMA_LIB.md §5). -/
theorem blockInterchange_nestHom_congr_heq {X X' : B} (f : X ⟶ X') {pre pre' : List B} (h : pre = pre') {Y Y' : B}
    (c : Y ⟶ Y') : HEq (blockInterchange f (nestHom pre c)) (blockInterchange f (nestHom pre' c)) := by
  subst h
  rfl

/-- The nested event itself: equal strand lists give heterogeneously equal `nestHom`s. -/
theorem nestHom_congr_heq {pre pre' : List B} (h : pre = pre') {Y Y' : B} (c : Y ⟶ Y') :
    HEq (nestHom pre c) (nestHom pre' c) := by
  subst h
  rfl

end Nest

end Cattrace.MonoidalBicategory
