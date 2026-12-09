import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.HEqCell

/-!
# The core-instance encoding kit, layer W (module 4i): the nest dissolved into the gap (W4i)

Iterating `blockInterchange_strandBelow_gap_cell` from the LOWEST strand of the nest `Wl` (the outer `tlComp₂₂` layer), every wrapper strand
climbs past the lower letter's block and joins the gap above it; the strands arrive in reverse order (`wrapObjR`, `wrapHomR`) and the braids
compose into one 1-cell on each side (`gapBraidIn`, `gapBraidOut`): `wrapIso Wl (Σ_{f,k}) ≍ gapBraidIn ◁ (Σ_{f, wrapHomR Wl k} ▷ gapBraidOut)`,
with the boundaries, for the homs and for the inverses. Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The whiskers of one step collapse into the braid 1-cells -/

/-- `(f ◁ θ) ▷ h ≍ f ◁ (θ ▷ h)`, with boundaries. -/
theorem HEqCell.whisker_assoc {X Y Z W : B} (f : X ⟶ Y) {u v : Y ⟶ Z} (θ : u ⟶ v) (h : Z ⟶ W) :
    HEqCell ((f ◁ θ) ▷ h) (f ◁ (θ ▷ h)) :=
  ⟨rfl, rfl, heq_of_eq (Bicategory.Strict.assoc _ _ _), heq_of_eq (Bicategory.Strict.assoc _ _ _), heq_whisker_assoc_cells f θ h⟩

/-- `(f ≫ g) ◁ θ ≍ f ◁ (g ◁ θ)`, with boundaries. -/
theorem HEqCell.comp_whiskerLeft {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z) {u v : Z ⟶ W} (θ : u ⟶ v) :
    HEqCell ((f ≫ g) ◁ θ) (f ◁ (g ◁ θ)) :=
  ⟨rfl, rfl, heq_of_eq (Bicategory.Strict.assoc _ _ _), heq_of_eq (Bicategory.Strict.assoc _ _ _), heq_comp_whiskerLeft_cells f g θ⟩

/-- `θ ▷ (g ≫ h) ≍ (θ ▷ g) ▷ h`, with boundaries. -/
theorem HEqCell.whiskerRight_comp {X Y Z W : B} {u v : X ⟶ Y} (θ : u ⟶ v) (g : Y ⟶ Z) (h : Z ⟶ W) :
    HEqCell (θ ▷ (g ≫ h)) ((θ ▷ g) ▷ h) :=
  ⟨rfl, rfl, heq_of_eq (Bicategory.Strict.assoc _ _ _).symm, heq_of_eq (Bicategory.Strict.assoc _ _ _).symm,
    heq_whiskerRight_comp_cells θ g h⟩

/-- Nested whiskers of one dissolution step as one left and one right whisker. -/
theorem HEqCell.collapse {A₀ A₁ A₂ A₃ B₃ B₂ B₁ B₀ : B} (a : A₀ ⟶ A₁) (c : A₁ ⟶ A₂) (Gi : A₂ ⟶ A₃) {u v : A₃ ⟶ B₃} (θ : u ⟶ v)
    (Go : B₃ ⟶ B₂) (c' : B₂ ⟶ B₁) (b : B₁ ⟶ B₀) :
    HEqCell (a ◁ ((c ◁ ((Gi ◁ (θ ▷ Go)) ▷ c')) ▷ b)) ((a ≫ (c ≫ Gi)) ◁ (θ ▷ (Go ≫ (c' ≫ b)))) := by
  have h₁ : HEqCell ((Gi ◁ (θ ▷ Go)) ▷ c') (Gi ◁ (θ ▷ (Go ≫ c'))) :=
    (HEqCell.whisker_assoc Gi (θ ▷ Go) c').trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight_comp θ Go c').symm)
  have h₂ : HEqCell (c ◁ ((Gi ◁ (θ ▷ Go)) ▷ c')) ((c ≫ Gi) ◁ (θ ▷ (Go ≫ c'))) :=
    (HEqCell.whiskerLeft rfl HEq.rfl h₁).trans (HEqCell.comp_whiskerLeft c Gi _).symm
  have h₃ : HEqCell ((c ◁ ((Gi ◁ (θ ▷ Go)) ▷ c')) ▷ b) ((c ≫ Gi) ◁ (θ ▷ (Go ≫ (c' ≫ b)))) :=
    (HEqCell.whiskerRight rfl HEq.rfl h₂).trans ((HEqCell.whisker_assoc (c ≫ Gi) _ b).trans
      (HEqCell.whiskerLeft rfl HEq.rfl ((HEqCell.whiskerRight_comp θ (Go ≫ c') b).symm.trans
        (HEqCell.whiskerRight rfl (heq_of_eq (Bicategory.Strict.assoc _ _ _)) (HEqCell.refl θ)))))
  exact (HEqCell.whiskerLeft rfl HEq.rfl h₃).trans (HEqCell.comp_whiskerLeft a (c ≫ Gi) _).symm

/-! ### The strands above, accumulated in the order they arrive -/

/-- The strands `Wl` above an object as they arrive in the gap: `wrapObjR (w :: Wl) Y = wrapObjR Wl (obj w ⊗ Y)` (the lowest first,
innermost). -/
def wrapObjR (obj : Strand m → B) : List (Strand m) → B → B
  | [], Y => Y
  | w :: Wl, Y => wrapObjR obj Wl (obj w ⊗ Y)

def wrapHomR (obj : Strand m → B) : (Wl : List (Strand m)) → ∀ {Y Y' : B}, (Y ⟶ Y') → (wrapObjR obj Wl Y ⟶ wrapObjR obj Wl Y')
  | [], _, _, k => k
  | w :: Wl, _, _, k => wrapHomR obj Wl (𝟙 (obj w) ⊗ₘ k)

/-- The braid 1-cell taking the nest `Wl` below the lower letter's strands `X` up into the gap above, strand by strand from the lowest. -/
def gapBraidIn (obj : Strand m → B) : (Wl : List (Strand m)) → (X Y : B) → (wrapObj obj Wl X ⊗ Y ⟶ X ⊗ wrapObjR obj Wl Y)
  | [], _, _ => 𝟙 _
  | w :: Wl, X, Y => (braid (obj w) (wrapObj obj Wl X) ⊗ₘ 𝟙 Y) ≫ (eqToHom (tensorObj_assoc _ _ _) ≫ gapBraidIn obj Wl X (obj w ⊗ Y))

/-- The braid 1-cell bringing the strands back below the lower letter's outputs. -/
def gapBraidOut (obj : Strand m → B) : (Wl : List (Strand m)) → (X' Y' : B) → (X' ⊗ wrapObjR obj Wl Y' ⟶ wrapObj obj Wl X' ⊗ Y')
  | [], _, _ => 𝟙 _
  | w :: Wl, X', Y' =>
      gapBraidOut obj Wl X' (obj w ⊗ Y') ≫ (eqToHom (tensorObj_assoc _ _ _).symm ≫ (braid (wrapObj obj Wl X') (obj w) ⊗ₘ 𝟙 Y'))

/-! ### The dissolution -/

/-- **The nest dissolved (homs).** -/
theorem wrapIso_dissolve_cell (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y'),
    HEqCell (wrapIso obj Wl (blockInterchange f k)).hom
      (gapBraidIn obj Wl X Y ◁ ((blockInterchange f (wrapHomR obj Wl k)).hom ▷ gapBraidOut obj Wl X' Y'))
  | [], _, _, _, _, _, _ => (HEqCell.strip_whisker rfl rfl _).symm
  | w :: Wl, _, _, _, _, f, k =>
    ((wrapIso_blockInterchange_cell obj (w :: Wl) f k).trans
      ((blockInterchange_strandBelow_gap_cell (obj w) (wrapHom obj Wl f) k).trans
        (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
          ((wrapIso_blockInterchange_cell obj Wl f (𝟙 (obj w) ⊗ₘ k)).symm.trans
            (wrapIso_dissolve_cell obj Wl f (𝟙 (obj w) ⊗ₘ k))))))))).trans
      (HEqCell.collapse _ _ _ _ _ _ _)

/-- **The nest dissolved (inverses).** -/
theorem wrapIso_dissolve_cell_inv (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y'),
    HEqCell (wrapIso obj Wl (blockInterchange f k)).inv
      (gapBraidIn obj Wl X Y ◁ ((blockInterchange f (wrapHomR obj Wl k)).inv ▷ gapBraidOut obj Wl X' Y'))
  | [], _, _, _, _, _, _ => (HEqCell.strip_whisker rfl rfl _).symm
  | w :: Wl, _, _, _, _, f, k =>
    ((wrapIso_blockInterchange_cell_inv obj (w :: Wl) f k).trans
      ((blockInterchange_strandBelow_gap_cell_inv (obj w) (wrapHom obj Wl f) k).trans
        (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
          ((wrapIso_blockInterchange_cell_inv obj Wl f (𝟙 (obj w) ⊗ₘ k)).symm.trans
            (wrapIso_dissolve_cell_inv obj Wl f (𝟙 (obj w) ⊗ₘ k))))))))).trans
      (HEqCell.collapse _ _ _ _ _ _ _)

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
