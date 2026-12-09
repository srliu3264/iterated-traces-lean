import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.KitWindows
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase

/-!
# The core-instance encoding kit, layer W (module 4e): the nest as one term, and the strand below the pair (W4e)

The cores lift a brick under the strands below both letters by nested `tlComp₂₂` layers; `wrapIso obj Wl Σ` is that chain as one term
(the OUTER layer is the first, lowest, strand of `Wl`) and `wrapIso_blockInterchange_heq` moves the whole nest into the brick's first
argument: `wrapIso Wl (Σ_{f,k}) ≍ Σ_{wrapHom Wl f, k}` ((D-ii) layer by layer). A strand directly below the lower letter then passes it by
braid naturality (`blockInterchange_strandBelow_heq`: `Σ_{𝟙 Z ⊗ f, k}` is `Σ_{f ⊗ 𝟙 Z, k}` between the braids `braid Z X`, `braid X' Z`
whiskered by the rest) and joins the gap by (D-iii) (`blockInterchange_tensorHom_id_id_tensorHom_heq`: `Σ_{f ⊗ 𝟙 Z, k} ≍ Σ_{f, 𝟙 Z ⊗ k}`).
Iterating from the lowest strand, the wrappers `Wl` end up in the gap in reverse order — the window's rest is `Wl.reverse ++ G ++ ρ₀`.
Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The nest as one term -/

/-- The strands `Wl` (bottom-first) below an object. -/
def wrapObj (obj : Strand m → B) : List (Strand m) → B → B
  | [], Y => Y
  | w :: Wl, Y => obj w ⊗ wrapObj obj Wl Y

/-- A 1-cell under the strands `Wl`: `𝟙 (obj w₁) ⊗ₘ (𝟙 (obj w₂) ⊗ₘ (… ⊗ₘ f))`. -/
def wrapHom (obj : Strand m → B) : (Wl : List (Strand m)) → ∀ {Y Z : B}, (Y ⟶ Z) → (wrapObj obj Wl Y ⟶ wrapObj obj Wl Z)
  | [], _, _, f => f
  | w :: Wl, _, _, f => 𝟙 (obj w) ⊗ₘ wrapHom obj Wl f

/-- The landed nest: `tlComp₂₂ (obj w₁) (tlComp₂₂ (obj w₂) (… Σ))`, the outer layer the lowest strand. -/
def wrapIso (obj : Strand m → B) : (Wl : List (Strand m)) → ∀ {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W},
    (a ≫ b ≅ a' ≫ b') → (wrapHom obj Wl a ≫ wrapHom obj Wl b ≅ wrapHom obj Wl a' ≫ wrapHom obj Wl b')
  | [], _, _, _, _, _, _, _, _, h => h
  | w :: Wl, _, _, _, _, _, _, _, _, h => tlComp₂₂ (obj w) (wrapIso obj Wl h)

theorem wrapObj_tensor (obj : Strand m → B) : ∀ (Wl : List (Strand m)) (X Y : B), wrapObj obj Wl (X ⊗ Y) = wrapObj obj Wl X ⊗ Y
  | [], _, _ => rfl
  | w :: Wl, X, Y => by rw [wrapObj, wrapObj, wrapObj_tensor obj Wl X Y, tensorObj_assoc]

/-- `wrapHom Wl (𝟙 X ⊗ₘ k)` is `𝟙 (wrapObj Wl X) ⊗ₘ k` (the nested identities fused, R1). -/
theorem wrapHom_id_tensor_heq (obj : Strand m → B) : ∀ (Wl : List (Strand m)) (X : B) {Y Y' : B} (k : Y ⟶ Y'),
    HEq (wrapHom obj Wl (𝟙 X ⊗ₘ k)) (𝟙 (wrapObj obj Wl X) ⊗ₘ k)
  | [], _, _, _, _ => HEq.rfl
  | w :: Wl, X, _, _, k => by
    show HEq (𝟙 (obj w) ⊗ₘ wrapHom obj Wl (𝟙 X ⊗ₘ k)) (𝟙 (obj w ⊗ wrapObj obj Wl X) ⊗ₘ k)
    exact (heq_id_tensorHom_congr (obj w) (wrapObj_tensor obj Wl X _) (wrapObj_tensor obj Wl X _)
      (wrapHom_id_tensor_heq obj Wl X k)).trans (heq_of_eq_conj_hom _ _ (id_id_tensorHom_eq (obj w) (wrapObj obj Wl X) k))

/-- `wrapHom Wl (f ⊗ₘ 𝟙 Y)` is `wrapHom Wl f ⊗ₘ 𝟙 Y`. -/
theorem wrapHom_tensor_id_heq (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {X X' : B} (f : X ⟶ X') (Y : B),
    HEq (wrapHom obj Wl (f ⊗ₘ 𝟙 Y)) (wrapHom obj Wl f ⊗ₘ 𝟙 Y)
  | [], _, _, _, _ => HEq.rfl
  | w :: Wl, _, _, f, Y => by
    show HEq (𝟙 (obj w) ⊗ₘ wrapHom obj Wl (f ⊗ₘ 𝟙 Y)) ((𝟙 (obj w) ⊗ₘ wrapHom obj Wl f) ⊗ₘ 𝟙 Y)
    exact (heq_id_tensorHom_congr (obj w) (wrapObj_tensor obj Wl _ Y) (wrapObj_tensor obj Wl _ Y)
      (wrapHom_tensor_id_heq obj Wl f Y)).trans (heq_of_eq_conj_hom _ _ (id_tensorHom_id_assoc (obj w) (wrapHom obj Wl f) Y))

/-- `HEq` congruence of `tlComp₂₂` in its iso argument, across equal boundaries. -/
theorem tlComp₂₂_heq_congr (x : B) {Y Z Z' W Y₀ Z₀ Z₀' W₀ : B} (hY : Y = Y₀) (hZ : Z = Z₀) (hZ' : Z' = Z₀') (hW : W = W₀)
    {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} {a₀ : Y₀ ⟶ Z₀} {b₀ : Z₀ ⟶ W₀} {a₀' : Y₀ ⟶ Z₀'} {b₀' : Z₀' ⟶ W₀}
    (ha : HEq a a₀) (hb : HEq b b₀) (ha' : HEq a' a₀') (hb' : HEq b' b₀') {σ : a ≫ b ≅ a' ≫ b'} {e : a₀ ≫ b₀ ≅ a₀' ≫ b₀'}
    (h : HEq σ.hom e.hom) : HEq (tlComp₂₂ x σ).hom (tlComp₂₂ x e).hom := by
  subst hY hZ hZ' hW
  cases eq_of_heq ha; cases eq_of_heq hb; cases eq_of_heq ha'; cases eq_of_heq hb'
  cases Iso.ext (eq_of_heq h); rfl

/-- The two-sided object-cast strip in the other association, `(eqToHom ◁ θ) ▷ eqToHom` (the shape of the (D) rows). -/
theorem heq_eqToHom_whisker_cells' {X Y Z W : B} (h₁ : X = Y) (h₂ : Z = W) {u v : Y ⟶ Z} (θ : u ⟶ v) :
    HEq ((eqToHom h₁ ◁ θ) ▷ eqToHom h₂) θ :=
  (heq_whisker_assoc_cells _ θ _).trans (heq_eqToHom_whisker_cells h₁ h₂ θ)

/-- One layer under `HEq` ((D-ii), `tlComp₂₂_blockInterchange_castConj` with the object casts stripped). -/
theorem tlComp₂₂_blockInterchange_heq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq (tlComp₂₂ Z (blockInterchange f k)).hom (blockInterchange (𝟙 Z ⊗ₘ f) k).hom :=
  (heq_eqToHom_whisker_cells' _ _ _).symm.trans (heq_of_castConj (tlComp₂₂_blockInterchange_castConj Z f k))

/-- **The nest moves into the first argument**: `wrapIso Wl (Σ_{f,k}) ≍ Σ_{wrapHom Wl f, k}`. -/
theorem wrapIso_blockInterchange_heq (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y'),
    HEq (wrapIso obj Wl (blockInterchange f k)).hom (blockInterchange (wrapHom obj Wl f) k).hom
  | [], _, _, _, _, _, _ => HEq.rfl
  | w :: Wl, X, X', Y, Y', f, k => by
    show HEq (tlComp₂₂ (obj w) (wrapIso obj Wl (blockInterchange f k))).hom (blockInterchange (𝟙 (obj w) ⊗ₘ wrapHom obj Wl f) k).hom
    exact (tlComp₂₂_heq_congr (obj w) (wrapObj_tensor obj Wl X Y) (wrapObj_tensor obj Wl X Y') (wrapObj_tensor obj Wl X' Y)
      (wrapObj_tensor obj Wl X' Y') (wrapHom_id_tensor_heq obj Wl X k) (wrapHom_tensor_id_heq obj Wl f Y')
      (wrapHom_tensor_id_heq obj Wl f Y) (wrapHom_id_tensor_heq obj Wl X' k) (wrapIso_blockInterchange_heq obj Wl f k)).trans
      (tlComp₂₂_blockInterchange_heq (obj w) (wrapHom obj Wl f) k)

/-! ### The strand below the pair passes the lower letter and joins the gap -/

/-- A strand below a 1-cell passes it by braid naturality (`braid_natural_id_fst`, the symmetric `braid_braid_eq_id`). -/
theorem id_tensorHom_eq_braid_conj (Z : B) {X X' : B} (f : X ⟶ X') :
    𝟙 Z ⊗ₘ f = braid Z X ≫ (f ⊗ₘ 𝟙 Z) ≫ braid X' Z := by
  rw [← Bicategory.Strict.comp_id (𝟙 Z ⊗ₘ f), ← SyllepticMonoidalBicategoryStruct.braid_braid_eq_id Z X', ← Bicategory.Strict.assoc,
    braid_natural_id_fst, Bicategory.Strict.assoc]

/-- `Σ_{𝟙 Z ⊗ f, k}` is `Σ_{f ⊗ 𝟙 Z, k}` between the braids whiskered by the rest (QS.3 for the braids, `isCast_blockInterchange_braid_fst`). -/
theorem blockInterchange_castConj_strandBelow (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    CastConj ((braid Z X ⊗ₘ 𝟙 Y) ◁ ((blockInterchange (f ⊗ₘ 𝟙 Z) k).hom ▷ (braid X' Z ⊗ₘ 𝟙 Y')))
      (blockInterchange (𝟙 Z ⊗ₘ f) k).hom :=
  ((blockInterchange_castConj_of_eq_fst (id_tensorHom_eq_braid_conj Z f) k).trans
    (blockInterchange_castConj_comp_fst_right (braid Z X) ((f ⊗ₘ 𝟙 Z) ≫ braid X' Z) k (isCast_blockInterchange_braid_fst k))).trans
    ((blockInterchange_castConj_comp_fst_left (f ⊗ₘ 𝟙 Z) (braid X' Z) k (isCast_blockInterchange_braid_fst k)).whiskerLeft _)

theorem blockInterchange_strandBelow_heq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq (blockInterchange (𝟙 Z ⊗ₘ f) k).hom
      ((braid Z X ⊗ₘ 𝟙 Y) ◁ ((blockInterchange (f ⊗ₘ 𝟙 Z) k).hom ▷ (braid X' Z ⊗ₘ 𝟙 Y'))) :=
  heq_of_castConj (blockInterchange_castConj_strandBelow Z f k)

/-- (D-iii) under `HEq`: the strand between the two letters moves to the upper one. -/
theorem blockInterchange_tensorHom_id_id_tensorHom_heq {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    HEq (blockInterchange (f ⊗ₘ 𝟙 Z) k).hom (blockInterchange f (𝟙 Z ⊗ₘ k)).hom :=
  (heq_eqToHom_whisker_cells' _ _ _).symm.trans (heq_of_castConj (blockInterchange_castConj_tensorHom_id_id_tensorHom f Z k))

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
