import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.Unbundle
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.KindsBoxTopSrc

/-!
# The core-instance encoding kit, layer W (module 4z): the pieces of an unbundled brick whose first cell is a letter's idiom (W4z)

After row (ii) (`Unbundle`) the pieces `Σ_{fᵢ, k}` of a fused block have as FIRST cell the block's letters' idiom 1-cells, not the events'
bare cells: a source above the strand `a` (`runitInv (obj a) ≫ (𝟙 (obj a) ⊗ₘ S)`), a sink above it (`(𝟙 (obj a) ⊗ₘ F) ≫ runit (obj a)`),
a source or a sink below it (`lunitInv (obj a) ≫ (S ⊗ₘ 𝟙 (obj a))`, `(F ⊗ₘ 𝟙 (obj a)) ≫ lunit (obj a)`), a box with a strand above it
(`c ⊗ₘ 𝟙 Z`), a letter under a strand (`𝟙 (obj a) ⊗ₘ f`). The rows here rewrite the nested brick `wrapIso Wl (Σ_{idiom, k})` into the
engine's form: the strand below the event joins the nest (`Wl ++ [a]`), the strand above it joins the gap (`𝟙 (obj a) ⊗ₘ k`), the
unitors are stripped. Then `blockInterchange_hom_heq`/`_inv_heq` (or the per-kind lemma) applies with the bare event cell as first cell.

Also here: `braidNat_hom_cell`/`_inv_cell` (`braidNat f g` is `braid X Y ◁ Σ_{g,f}` under `HEqCell`, by the library's
`braidNat_hom_eq_blockInterchange`), for the cores' `ShadowDatum.s2`/`s4` steps, and `IsCast.frame` (the frame of a cast brick is a cast,
for the braid pieces of a block against the route's `Route.cast`). Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The nested brick is a congruence in its two cells -/

/-- `wrapIso Wl (Σ_{u,k})` under `HEq` of the two cells (homs). -/
theorem wrapIso_blockInterchange_congr_cell (obj : Strand m → B) (Wl : List (Strand m)) {X X₀ X' X₀' Y Y₀ Y' Y₀' : B}
    (hX : X = X₀) (hX' : X' = X₀') (hY : Y = Y₀) (hY' : Y' = Y₀') {u : X ⟶ X'} {u₀ : X₀ ⟶ X₀'} {k : Y ⟶ Y'} {k₀ : Y₀ ⟶ Y₀'}
    (hu : HEq u u₀) (hk : HEq k k₀) :
    HEqCell (wrapIso obj Wl (blockInterchange u k)).hom (wrapIso obj Wl (blockInterchange u₀ k₀)).hom :=
  wrapIso_cell_congr obj Wl (blockInterchange_hom_cell_congr hX hX' hY hY' hu hk)

/-- The same for the inverses. -/
theorem wrapIso_blockInterchange_congr_cell_inv (obj : Strand m → B) (Wl : List (Strand m)) {X X₀ X' X₀' Y Y₀ Y' Y₀' : B}
    (hX : X = X₀) (hX' : X' = X₀') (hY : Y = Y₀) (hY' : Y' = Y₀') {u : X ⟶ X'} {u₀ : X₀ ⟶ X₀'} {k : Y ⟶ Y'} {k₀ : Y₀ ⟶ Y₀'}
    (hu : HEq u u₀) (hk : HEq k k₀) :
    HEqCell (wrapIso obj Wl (blockInterchange u k)).inv (wrapIso obj Wl (blockInterchange u₀ k₀)).inv :=
  wrapIso_cell_congr_inv obj Wl (blockInterchange_inv_cell_congr hX hX' hY hY' hu hk)

/-! ### A strand above the first cell joins the gap (D-iii under the nest) -/

/-- `wrapIso Wl (Σ_{f ⊗ 𝟙 Z, k}) ≍ wrapIso Wl (Σ_{f, 𝟙 Z ⊗ k})` (homs). -/
theorem wrapIso_gapFirst_cell (obj : Strand m → B) (Wl : List (Strand m)) {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    HEqCell (wrapIso obj Wl (blockInterchange (f ⊗ₘ 𝟙 Z) k)).hom (wrapIso obj Wl (blockInterchange f (𝟙 Z ⊗ₘ k))).hom :=
  wrapIso_cell_congr obj Wl (blockInterchange_tensorHom_id_id_tensorHom_cell f Z k)

/-- The same for the inverses. -/
theorem wrapIso_gapFirst_cell_inv (obj : Strand m → B) (Wl : List (Strand m)) {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    HEqCell (wrapIso obj Wl (blockInterchange (f ⊗ₘ 𝟙 Z) k)).inv (wrapIso obj Wl (blockInterchange f (𝟙 Z ⊗ₘ k))).inv :=
  wrapIso_cell_congr_inv obj Wl (blockInterchange_tensorHom_id_id_tensorHom_cell_inv f Z k)

/-! ### A strand below the first cell joins the nest -/

/-- The nest `Wl ++ [a]` is the nest `Wl` of the layer `tlComp₂₂ (obj a)` (homs; the boundaries differ by `wrapHom`'s recursion). -/
theorem wrapIso_append_single_cell (obj : Strand m → B) : ∀ (Wl : List (Strand m)) (a : Strand m) {Y Z Z' W : B} {a₁ : Y ⟶ Z} {b₁ : Z ⟶ W}
    {a₁' : Y ⟶ Z'} {b₁' : Z' ⟶ W} (σ : a₁ ≫ b₁ ≅ a₁' ≫ b₁'),
    HEqCell (wrapIso obj (Wl ++ [a]) σ).hom (wrapIso obj Wl (tlComp₂₂ (obj a) σ)).hom
  | [], _, _, _, _, _, _, _, _, _, _ => HEqCell.refl _
  | w :: Wl, a, _, _, _, _, _, _, _, _, σ => wrapIso_cell_congr obj [w] (wrapIso_append_single_cell obj Wl a σ)

/-- `wrapIso Wl (Σ_{𝟙 (obj a) ⊗ f, k}) ≍ wrapIso (Wl ++ [a]) (Σ_{f,k})` (homs). -/
theorem wrapIso_strandBelow_cell (obj : Strand m → B) (Wl : List (Strand m)) (a : Strand m) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEqCell (wrapIso obj Wl (blockInterchange (𝟙 (obj a) ⊗ₘ f) k)).hom (wrapIso obj (Wl ++ [a]) (blockInterchange f k)).hom :=
  (wrapIso_cell_congr obj Wl (tlComp₂₂_blockInterchange_cell (obj a) f k).symm).trans
    (wrapIso_append_single_cell obj Wl a (blockInterchange f k)).symm

/-- The same for the inverses. -/
theorem wrapIso_strandBelow_cell_inv (obj : Strand m → B) (Wl : List (Strand m)) (a : Strand m) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEqCell (wrapIso obj Wl (blockInterchange (𝟙 (obj a) ⊗ₘ f) k)).inv (wrapIso obj (Wl ++ [a]) (blockInterchange f k)).inv :=
  (wrapIso_cell_congr_inv obj Wl (tlComp₂₂_blockInterchange_cell_inv (obj a) f k).symm).trans
    (HEqCell.iso_inv (σ := wrapIso obj (Wl ++ [a]) (blockInterchange f k)) (τ := wrapIso obj Wl (tlComp₂₂ (obj a) (blockInterchange f k)))
      (wrapIso_append_single_cell obj Wl a (blockInterchange f k))).symm

/-! ### The four unitor idioms as first cell -/

/-- A SOURCE above the strand `a` as first cell: `Σ_{runitInv ≫ (𝟙 ⊗ S), k}` under `Wl` is `Σ_{S,k}` under `Wl ++ [a]` (homs). -/
theorem wrapIso_topSrcFirst_cell (obj : Strand m → B) (Wl : List (Strand m)) (a : Strand m) {Y Y' Y'' : B} (S : unitObj B ⟶ Y) (k : Y' ⟶ Y'') :
    HEqCell (wrapIso obj Wl (blockInterchange (runitInv (obj a) ≫ (𝟙 (obj a) ⊗ₘ S)) k)).hom
      (wrapIso obj (Wl ++ [a]) (blockInterchange S k)).hom :=
  (wrapIso_blockInterchange_congr_cell obj Wl (tensorObj_unit _).symm rfl rfl rfl (heq_cast_comp_1cell (runitInv_eqToHom _) _) HEq.rfl).trans
    (wrapIso_strandBelow_cell obj Wl a S k)

theorem wrapIso_topSrcFirst_cell_inv (obj : Strand m → B) (Wl : List (Strand m)) (a : Strand m) {Y Y' Y'' : B} (S : unitObj B ⟶ Y)
    (k : Y' ⟶ Y'') :
    HEqCell (wrapIso obj Wl (blockInterchange (runitInv (obj a) ≫ (𝟙 (obj a) ⊗ₘ S)) k)).inv
      (wrapIso obj (Wl ++ [a]) (blockInterchange S k)).inv :=
  (wrapIso_blockInterchange_congr_cell_inv obj Wl (tensorObj_unit _).symm rfl rfl rfl (heq_cast_comp_1cell (runitInv_eqToHom _) _) HEq.rfl).trans
    (wrapIso_strandBelow_cell_inv obj Wl a S k)

/-- A SINK above the strand `a` as first cell: `Σ_{(𝟙 ⊗ F) ≫ runit, k}` under `Wl` is `Σ_{F,k}` under `Wl ++ [a]` (homs). -/
theorem wrapIso_topSinkFirst_cell (obj : Strand m → B) (Wl : List (Strand m)) (a : Strand m) {Y Y' Y'' : B} (F : Y ⟶ unitObj B) (k : Y' ⟶ Y'') :
    HEqCell (wrapIso obj Wl (blockInterchange ((𝟙 (obj a) ⊗ₘ F) ≫ runit (obj a)) k)).hom
      (wrapIso obj (Wl ++ [a]) (blockInterchange F k)).hom :=
  (wrapIso_blockInterchange_congr_cell obj Wl rfl (tensorObj_unit _).symm rfl rfl (heq_comp_cast_1cell (runit_eqToHom _) _) HEq.rfl).trans
    (wrapIso_strandBelow_cell obj Wl a F k)

theorem wrapIso_topSinkFirst_cell_inv (obj : Strand m → B) (Wl : List (Strand m)) (a : Strand m) {Y Y' Y'' : B} (F : Y ⟶ unitObj B)
    (k : Y' ⟶ Y'') :
    HEqCell (wrapIso obj Wl (blockInterchange ((𝟙 (obj a) ⊗ₘ F) ≫ runit (obj a)) k)).inv
      (wrapIso obj (Wl ++ [a]) (blockInterchange F k)).inv :=
  (wrapIso_blockInterchange_congr_cell_inv obj Wl rfl (tensorObj_unit _).symm rfl rfl (heq_comp_cast_1cell (runit_eqToHom _) _) HEq.rfl).trans
    (wrapIso_strandBelow_cell_inv obj Wl a F k)

/-- A SINK below the strand `a` as first cell: `Σ_{(F ⊗ 𝟙) ≫ lunit, k}` is `Σ_{F, 𝟙 (obj a) ⊗ k}` — the strand joins the gap (homs). -/
theorem wrapIso_bottomSinkFirst_cell (obj : Strand m → B) (Wl : List (Strand m)) (a : Strand m) {Y Y' Y'' : B} (F : Y ⟶ unitObj B)
    (k : Y' ⟶ Y'') :
    HEqCell (wrapIso obj Wl (blockInterchange ((F ⊗ₘ 𝟙 (obj a)) ≫ lunit (obj a)) k)).hom
      (wrapIso obj Wl (blockInterchange F (𝟙 (obj a) ⊗ₘ k))).hom :=
  (wrapIso_blockInterchange_congr_cell obj Wl rfl (unit_tensorObj _).symm rfl rfl (heq_comp_cast_1cell (lunit_eqToHom _) _) HEq.rfl).trans
    (wrapIso_gapFirst_cell obj Wl F (obj a) k)

theorem wrapIso_bottomSinkFirst_cell_inv (obj : Strand m → B) (Wl : List (Strand m)) (a : Strand m) {Y Y' Y'' : B} (F : Y ⟶ unitObj B)
    (k : Y' ⟶ Y'') :
    HEqCell (wrapIso obj Wl (blockInterchange ((F ⊗ₘ 𝟙 (obj a)) ≫ lunit (obj a)) k)).inv
      (wrapIso obj Wl (blockInterchange F (𝟙 (obj a) ⊗ₘ k))).inv :=
  (wrapIso_blockInterchange_congr_cell_inv obj Wl rfl (unit_tensorObj _).symm rfl rfl (heq_comp_cast_1cell (lunit_eqToHom _) _) HEq.rfl).trans
    (wrapIso_gapFirst_cell_inv obj Wl F (obj a) k)

/-- A SOURCE below the strand `a` as first cell: `Σ_{lunitInv ≫ (S ⊗ 𝟙), k}` is `Σ_{S, 𝟙 (obj a) ⊗ k}` (homs). -/
theorem wrapIso_bottomSrcFirst_cell (obj : Strand m → B) (Wl : List (Strand m)) (a : Strand m) {Y Y' Y'' : B} (S : unitObj B ⟶ Y)
    (k : Y' ⟶ Y'') :
    HEqCell (wrapIso obj Wl (blockInterchange (lunitInv (obj a) ≫ (S ⊗ₘ 𝟙 (obj a))) k)).hom
      (wrapIso obj Wl (blockInterchange S (𝟙 (obj a) ⊗ₘ k))).hom :=
  (wrapIso_blockInterchange_congr_cell obj Wl (unit_tensorObj _).symm rfl rfl rfl (heq_cast_comp_1cell (lunitInv_eqToHom _) _) HEq.rfl).trans
    (wrapIso_gapFirst_cell obj Wl S (obj a) k)

theorem wrapIso_bottomSrcFirst_cell_inv (obj : Strand m → B) (Wl : List (Strand m)) (a : Strand m) {Y Y' Y'' : B} (S : unitObj B ⟶ Y)
    (k : Y' ⟶ Y'') :
    HEqCell (wrapIso obj Wl (blockInterchange (lunitInv (obj a) ≫ (S ⊗ₘ 𝟙 (obj a))) k)).inv
      (wrapIso obj Wl (blockInterchange S (𝟙 (obj a) ⊗ₘ k))).inv :=
  (wrapIso_blockInterchange_congr_cell_inv obj Wl (unit_tensorObj _).symm rfl rfl rfl (heq_cast_comp_1cell (lunitInv_eqToHom _) _) HEq.rfl).trans
    (wrapIso_gapFirst_cell_inv obj Wl S (obj a) k)

/-! ### `braidNat` and the cast pieces -/

/-- `(braidNat f g).hom` is `braid X Y ◁ (Σ_{g,f}).hom` under `HEqCell` (the two casts of `braidNat_hom_eq_blockInterchange` stripped). -/
theorem braidNat_hom_cell {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    HEqCell (braidNat f g).hom (braid X Y ◁ (blockInterchange g f).hom) :=
  (HEqCell.of_eq (braidNat_hom_eq_blockInterchange f g)).trans (HEqCell.strip_conj _ _ _)

/-- `(braidNat f g).inv` is `braid X Y ◁ (Σ_{g,f}).inv`. -/
theorem braidNat_inv_cell {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    HEqCell (braidNat f g).inv (braid X Y ◁ (blockInterchange g f).inv) :=
  HEqCell.iso_inv (σ := braidNat f g) (τ := whiskerLeftIso (braid X Y) (blockInterchange g f)) (braidNat_hom_cell f g)

/-- The frame of a cast brick is a cast. -/
theorem IsCast.frame {T A Y Y' A' V : B} (P : T ⟶ A) {a : A ⟶ Y} {b : Y ⟶ A'} {a' : A ⟶ Y'} {b' : Y' ⟶ A'} {θ : a ≫ b ⟶ a' ≫ b'}
    (hθ : IsCast θ) (Q : A' ⟶ V) : IsCast (P ◁ ((α_ a b Q).inv ≫ (θ ▷ Q) ≫ (α_ a' b' Q).hom)) :=
  IsCast.whiskerLeft P ((IsCastIso.associator _ _ _).inv.comp ((IsCast.whiskerRight hθ Q).comp (IsCastIso.associator _ _ _)))

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
