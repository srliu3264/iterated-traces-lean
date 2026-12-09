import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The centrality of the right scalar box is natural and multiplicative in the 1-cell it passes

Two theorems, each an instance of a formal lemma of this module, proved, no `sorry` (proved by SHEAF G4 hand RF2, 2026-12-02).

## In words

`I` is the unit 0-cell, `U_X` the identity 1-cell, `R_X : X ⊗ I ⟶ X` the right unitor and `R•_X` its adjoint inverse. For a scalar
`s : I ⟶ I` the right scalar box at a 0-cell `X` is `[s]_X = R•_X ⊙ (U_X ⊗ s) ⊙ R_X` (`Cattrace.ScalarBox.scalarBox`,
`Cattrace.Bicategory.Monoidal.ScalarBox`). Its centrality cell `Cattrace.ScalarBox.scalarBoxNat g s : [s]_X ⊙ g ≅ g ⊙ [s]_Y` at a 1-cell
`g : X ⟶ Y` is the pasting of three cells: the inverse of the pseudonaturality cell of `R` at `g` (`runitNat g`), the interchange of
the blocks `g` and `s` (`blockInterchange g s`), the inverse of the pseudonaturality cell of `R•` at `g` (`runitInvNaturality g`).

* `Cattrace.ScalarBox.scalarBoxNat_natural₂ ψ s` — the centrality cell is natural in the 1-cell it passes: for a 2-cell `ψ : g ⟶ g'`,
  `[s] ◁ ψ ≫ (scalarBoxNat g' s).hom = (scalarBoxNat g s).hom ≫ ψ ▷ [s]`.
* `Cattrace.ScalarBox.scalarBoxNat_comp g h s` — at a composite `g ⊙ h` it is the pasting of the cells at the two factors:
  `(scalarBoxNat g s).hom ▷ h`, then `g ◁ (scalarBoxNat h s).hom`, between associators.

## The proofs

Each theorem is an instance of a formal lemma over an arbitrary bicategory, one letter per cell: `scalarBoxNat_natural₂_abs` (a three-factor
cell against a 2-cell of the 1-cell it passes, from the naturality of each factor) and `scalarBoxNat_comp_abs` (a three-factor cell at a
composite, when each factor at the composite is the pasting of the factors at `g` and at `h` with a merge `τ`: two interchanges, and
`τ ; τ⁻¹` cancels twice). The cell `scalarBoxNat` is matched with the three-factor chain by unfolding and coherence. The hypotheses
are closed by landed facts:

* naturality in the 1-cell: `runitNat_natural`, `blockInterchange_natural_left`
  (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`), `runitInvNaturality_natural`
  (`Cattrace.Bicategory.Monoidal.SlotGenericCells`);
* the three factors at a composite, with the merge `tensorRightComp g h I`: `runitNat_comp_hom`, `runitInvNat_comp_hom`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp`), `blockInterchange_comp_hom`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst`).

## The class

The two theorems bind `MonoidalBicategoryWeak`, the class over which the scalar box is defined; the formal lemmas hold in any
bicategory. No braiding and no syllepsis occur.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### Formal lemmas (any bicategory) -/

/-- A three-factor centrality cell `S = (rn⁻¹ ; bi ; rin⁻¹)` against a 2-cell `ψ` of the 1-cell it passes, given the naturality of
each factor. -/
theorem scalarBoxNat_natural₂_abs {B' : Type u} [Bicategory.{w, v} B'] {x y xi yi : B'}
    {Rxi : x ⟶ xi} {Ryi : y ⟶ yi} {ux : xi ⟶ xi} {uy : yi ⟶ yi} {Rx : xi ⟶ x} {Ry : yi ⟶ y}
    {g g' : x ⟶ y} {gi gi' : xi ⟶ yi} (ψ : g ⟶ g') (ψi : gi ⟶ gi')
    (rn : gi ≫ Ry ≅ Rx ≫ g) (rn' : gi' ≫ Ry ≅ Rx ≫ g')
    (bi : ux ≫ gi ≅ gi ≫ uy) (bi' : ux ≫ gi' ≅ gi' ≫ uy)
    (rin : g ≫ Ryi ≅ Rxi ≫ gi) (rin' : g' ≫ Ryi ≅ Rxi ≫ gi')
    (hrn : ψi ▷ Ry ≫ rn'.hom = rn.hom ≫ Rx ◁ ψ)
    (hbi : ux ◁ ψi ≫ bi'.hom = bi.hom ≫ ψi ▷ uy)
    (hrin : ψ ▷ Ryi ≫ rin'.hom = rin.hom ≫ Rxi ◁ ψi)
    (S : (Rxi ≫ (ux ≫ Rx)) ≫ g ⟶ g ≫ (Ryi ≫ (uy ≫ Ry)))
    (S' : (Rxi ≫ (ux ≫ Rx)) ≫ g' ⟶ g' ≫ (Ryi ≫ (uy ≫ Ry)))
    (hS : S = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ rn.inv) ⊗≫ Rxi ◁ (bi.hom ▷ Ry) ⊗≫ rin.inv ▷ (uy ≫ Ry) ⊗≫ 𝟙 _)
    (hS' : S' = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ rn'.inv) ⊗≫ Rxi ◁ (bi'.hom ▷ Ry) ⊗≫ rin'.inv ▷ (uy ≫ Ry) ⊗≫ 𝟙 _) :
    (Rxi ≫ (ux ≫ Rx)) ◁ ψ ≫ S' = S ≫ ψ ▷ (Ryi ≫ (uy ≫ Ry)) := by
  have hrn' : Rx ◁ ψ ≫ rn'.inv = rn.inv ≫ ψi ▷ Ry := by
    rw [Iso.comp_inv_eq, Category.assoc, hrn, Iso.inv_hom_id_assoc]
  have hrin' : Rxi ◁ ψi ≫ rin'.inv = rin.inv ≫ ψ ▷ Ryi := by
    rw [Iso.comp_inv_eq, Category.assoc, hrin, Iso.inv_hom_id_assoc]
  subst hS hS'
  calc _ = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ (Rx ◁ ψ ≫ rn'.inv)) ⊗≫ Rxi ◁ (bi'.hom ▷ Ry) ⊗≫ rin'.inv ▷ (uy ≫ Ry) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ rn.inv) ⊗≫ Rxi ◁ ((ux ◁ ψi ≫ bi'.hom) ▷ Ry) ⊗≫ rin'.inv ▷ (uy ≫ Ry) ⊗≫ 𝟙 _ := by
        rw [hrn']; bicategory
    _ = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ rn.inv) ⊗≫ Rxi ◁ (bi.hom ▷ Ry) ⊗≫ (Rxi ◁ ψi ≫ rin'.inv) ▷ (uy ≫ Ry) ⊗≫ 𝟙 _ := by
        rw [hbi]; bicategory
    _ = _ := by
        rw [hrin']; bicategory

/-- A three-factor centrality cell at a composite `g ⊙ h`: with each factor at the composite the pasting of the factors at `g` and
at `h` between the merge `τ` (`hrn`, `hbi`, `hrin`), the cell at `g ⊙ h` is the pasting of the cells at `g` and at `h`. Two
interchanges; `τ ; τ⁻¹` cancels twice. -/
theorem scalarBoxNat_comp_abs {B' : Type u} [Bicategory.{w, v} B'] {x y z xi yi zi : B'}
    {Rxi : x ⟶ xi} {Ryi : y ⟶ yi} {Rzi : z ⟶ zi} {ux : xi ⟶ xi} {uy : yi ⟶ yi} {uz : zi ⟶ zi}
    {Rx : xi ⟶ x} {Ry : yi ⟶ y} {Rz : zi ⟶ z} {g : x ⟶ y} {h : y ⟶ z} {gi : xi ⟶ yi} {hi : yi ⟶ zi}
    {ghi : xi ⟶ zi}
    (τ : gi ≫ hi ≅ ghi)
    (rng : gi ≫ Ry ≅ Rx ≫ g) (rnh : hi ≫ Rz ≅ Ry ≫ h) (rngh : ghi ≫ Rz ≅ Rx ≫ (g ≫ h))
    (big : ux ≫ gi ≅ gi ≫ uy) (bih : uy ≫ hi ≅ hi ≫ uz) (bigh : ux ≫ ghi ≅ ghi ≫ uz)
    (ring : g ≫ Ryi ≅ Rxi ≫ gi) (rinh : h ≫ Rzi ≅ Ryi ≫ hi) (ringh : (g ≫ h) ≫ Rzi ≅ Rxi ≫ ghi)
    (hrn : rngh.hom = τ.inv ▷ Rz ≫ (α_ gi hi Rz).hom ≫ gi ◁ rnh.hom ≫ (α_ gi Ry h).inv ≫ rng.hom ▷ h ≫
      (α_ Rx g h).hom)
    (hbi : bigh.hom = ux ◁ τ.inv ≫ (α_ ux gi hi).inv ≫ big.hom ▷ hi ≫ (α_ gi uy hi).hom ≫ gi ◁ bih.hom ≫
      (α_ gi hi uz).inv ≫ τ.hom ▷ uz)
    (hrin : ringh.hom = (α_ g h Rzi).hom ≫ g ◁ rinh.hom ≫ (α_ g Ryi hi).inv ≫ ring.hom ▷ hi ≫
      (α_ Rxi gi hi).hom ≫ Rxi ◁ τ.hom)
    (Sg : (Rxi ≫ (ux ≫ Rx)) ≫ g ⟶ g ≫ (Ryi ≫ (uy ≫ Ry)))
    (Sh : (Ryi ≫ (uy ≫ Ry)) ≫ h ⟶ h ≫ (Rzi ≫ (uz ≫ Rz)))
    (Sgh : (Rxi ≫ (ux ≫ Rx)) ≫ (g ≫ h) ⟶ (g ≫ h) ≫ (Rzi ≫ (uz ≫ Rz)))
    (hSg : Sg = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ rng.inv) ⊗≫ Rxi ◁ (big.hom ▷ Ry) ⊗≫ ring.inv ▷ (uy ≫ Ry) ⊗≫ 𝟙 _)
    (hSh : Sh = 𝟙 _ ⊗≫ Ryi ◁ (uy ◁ rnh.inv) ⊗≫ Ryi ◁ (bih.hom ▷ Rz) ⊗≫ rinh.inv ▷ (uz ≫ Rz) ⊗≫ 𝟙 _)
    (hSgh : Sgh = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ rngh.inv) ⊗≫ Rxi ◁ (bigh.hom ▷ Rz) ⊗≫ ringh.inv ▷ (uz ≫ Rz) ⊗≫ 𝟙 _) :
    Sgh = (α_ (Rxi ≫ (ux ≫ Rx)) g h).inv ≫ Sg ▷ h ≫ (α_ g (Ryi ≫ (uy ≫ Ry)) h).hom ≫ g ◁ Sh ≫
      (α_ g h (Rzi ≫ (uz ≫ Rz))).inv := by
  have hrn' : rngh.inv = (α_ Rx g h).inv ≫ rng.inv ▷ h ≫ (α_ gi Ry h).hom ≫ gi ◁ rnh.inv ≫
      (α_ gi hi Rz).inv ≫ τ.hom ▷ Rz := by
    rw [← cancel_epi rngh.hom, Iso.hom_inv_id, hrn]
    simp
  have hrin' : ringh.inv = Rxi ◁ τ.inv ≫ (α_ Rxi gi hi).inv ≫ ring.inv ▷ hi ≫ (α_ g Ryi hi).hom ≫
      g ◁ rinh.inv ≫ (α_ g h Rzi).inv := by
    rw [← cancel_epi ringh.hom, Iso.hom_inv_id, hrin]
    simp
  subst hSg hSh hSgh
  rw [hrn', hbi, hrin']
  calc _ = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ (rng.inv ▷ h)) ⊗≫ Rxi ◁ (ux ◁ (gi ◁ rnh.inv)) ⊗≫
          Rxi ◁ (ux ◁ ((τ.hom ≫ τ.inv) ▷ Rz)) ⊗≫ Rxi ◁ (big.hom ▷ (hi ≫ Rz)) ⊗≫
          Rxi ◁ (gi ◁ (bih.hom ▷ Rz)) ⊗≫ Rxi ◁ ((τ.hom ≫ τ.inv) ▷ (uz ≫ Rz)) ⊗≫
          ring.inv ▷ (hi ≫ (uz ≫ Rz)) ⊗≫ g ◁ (rinh.inv ▷ (uz ≫ Rz)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ (rng.inv ▷ h)) ⊗≫ Rxi ◁ ((ux ≫ gi) ◁ rnh.inv ≫ big.hom ▷ (hi ≫ Rz)) ⊗≫
          Rxi ◁ (gi ◁ (bih.hom ▷ Rz)) ⊗≫
          ring.inv ▷ (hi ≫ (uz ≫ Rz)) ⊗≫ g ◁ (rinh.inv ▷ (uz ≫ Rz)) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ (rng.inv ▷ h)) ⊗≫ Rxi ◁ (big.hom ▷ (Ry ≫ h) ≫ (gi ≫ uy) ◁ rnh.inv) ⊗≫
          Rxi ◁ (gi ◁ (bih.hom ▷ Rz)) ⊗≫
          ring.inv ▷ (hi ≫ (uz ≫ Rz)) ⊗≫ g ◁ (rinh.inv ▷ (uz ≫ Rz)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ (rng.inv ▷ h)) ⊗≫ Rxi ◁ (big.hom ▷ (Ry ≫ h)) ⊗≫
          ((Rxi ≫ gi) ◁ (uy ◁ rnh.inv ≫ (α_ uy hi Rz).inv ≫ bih.hom ▷ Rz ≫ (α_ hi uz Rz).hom) ≫
            ring.inv ▷ (hi ≫ (uz ≫ Rz))) ⊗≫ g ◁ (rinh.inv ▷ (uz ≫ Rz)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Rxi ◁ (ux ◁ (rng.inv ▷ h)) ⊗≫ Rxi ◁ (big.hom ▷ (Ry ≫ h)) ⊗≫
          (ring.inv ▷ (uy ≫ (Ry ≫ h)) ≫
            (g ≫ Ryi) ◁ (uy ◁ rnh.inv ≫ (α_ uy hi Rz).inv ≫ bih.hom ▷ Rz ≫ (α_ hi uz Rz).hom)) ⊗≫
          g ◁ (rinh.inv ▷ (uz ≫ Rz)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Cattrace

namespace Cattrace.ScalarBox

open Cattrace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The centrality of the scalar box is natural in the 1-cell it passes**: for `ψ : g ⟹ g'`,
`[s] ◁ ψ ; scalarBoxNat(g', s) = scalarBoxNat(g, s) ; ψ ▷ [s]`. Steps: `runitNat_natural`, `blockInterchange_natural_left`,
`runitInvNaturality_natural` (`scalarBoxNat_natural₂_abs`). -/
theorem scalarBoxNat_natural₂ {X Y : B} {g g' : X ⟶ Y} (ψ : g ⟶ g') (s : unitObj B ⟶ unitObj B) :
    scalarBox s ◁ ψ ≫ (scalarBoxNat g' s).hom = (scalarBoxNat g s).hom ≫ ψ ▷ scalarBox s := by
  refine scalarBoxNat_natural₂_abs ψ ((tensorFun B).map₂ (ψ ×ₘ 𝟙 (𝟙 (unitObj B)))) (runitNat g) (runitNat g')
    (blockInterchange g s) (blockInterchange g' s) (runitInvNaturality g) (runitInvNaturality g')
    (runitNat_natural ψ) (blockInterchange_natural_left ψ s) (runitInvNaturality_natural ψ) _ _ ?hS ?hS'
  case hS =>
    simp only [scalarBoxNat, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  case hS' =>
    simp only [scalarBoxNat, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory

/-- **The centrality of the scalar box at a composite**: `scalarBoxNat(g ⊙ h, s)` is the pasting of
`scalarBoxNat(g, s)` and `scalarBoxNat(h, s)`. Steps: `runitNat_comp_hom`, `blockInterchange_comp_hom`, `runitInvNat_comp_hom`, two
interchanges (`scalarBoxNat_comp_abs`). -/
theorem scalarBoxNat_comp {X Y Z : B} (g : X ⟶ Y) (h : Y ⟶ Z) (s : unitObj B ⟶ unitObj B) :
    (scalarBoxNat (g ≫ h) s).hom =
      (α_ (scalarBox s) g h).inv ≫ (scalarBoxNat g s).hom ▷ h ≫ (α_ g (scalarBox s) h).hom ≫
        g ◁ (scalarBoxNat h s).hom ≫ (α_ g h (scalarBox s)).inv := by
  refine scalarBoxNat_comp_abs (tensorRightComp g h (unitObj B)) (runitNat g) (runitNat h) (runitNat (g ≫ h))
    (blockInterchange g s) (blockInterchange h s) (blockInterchange (g ≫ h) s)
    (runitInvNaturality g) (runitInvNaturality h) (runitInvNaturality (g ≫ h))
    (runitNat_comp_hom g h) (blockInterchange_comp_hom g h s) (runitInvNat_comp_hom g h) _ _ _ ?hSg ?hSh ?hSgh
  case hSg =>
    simp only [scalarBoxNat, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  case hSh =>
    simp only [scalarBoxNat, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  case hSgh =>
    simp only [scalarBoxNat, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory

end Cattrace.ScalarBox
