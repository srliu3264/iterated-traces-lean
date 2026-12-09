import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The centrality of the left scalar box respects composition: `ScalarBoxLNatComp g h s`

One cell and three theorems, proved, no `sorry` (proved by SHEAF G4 hand S1U, 2026-12-02); the last is the proposition
`ScalarBoxLNatComp g h s` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions`, which that module lists as its region (c2).
Generic: 1-cells `g : X ⟶ Y`, `h : Y ⟶ Z` and a scalar `s : I ⟶ I`; no datum, no braiding, no syllepsis cell, no triangle 2-cell of a
duality.

`I` is the unit 0-cell, `U_W` the identity 1-cell, `L_W : I ⊗ W ⟶ W` the left unitor and `L•_W` its adjoint inverse. The left scalar box
is `[s]_W = L•_W ⊙ (s ⊗ U_W) ⊙ L_W` (`scalarBoxL s`), and its centrality `cL_g : [s]_X ⊙ g ≅ g ⊙ [s]_Y` (`scalarBoxLNat g s`,
`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`) is pasted from three cells: the inverse of the pseudonaturality square of `L`
at `g` (`lunitNat g`), the inverse of the interchange of `s` and `g` (`blockInterchange s g`), the inverse of the pseudonaturality
square of `L•` at `g` (`lunitInvNaturality g`).

* `centralPaste lg' bg' ig'` — in any bicategory, the centrality of a box `Lix ⊙ Sx ⊙ Lx` at a 1-cell `g`, pasted from three cells
  `lg' : Lx ⊙ g ≅ Tg ⊙ Ly`, `bg' : Sx ⊙ Tg ≅ Tg ⊙ Sy`, `ig' : Lix ⊙ Tg ≅ g ⊙ Liy`: a 2-isomorphism
  `(Lix ⊙ (Sx ⊙ Lx)) ⊙ g ≅ g ⊙ (Liy ⊙ (Sy ⊙ Ly))`; `centralPaste_hom` is its `hom`, by `rfl`.
* `centralPaste_comp` — in any bicategory, THE PASTE RESPECTS COMPOSITION: if each of the three families of cells at `g ⊙ h` is the
  pasting of its cells at `g` and at `h` through an isomorphism `χ : Tg ⊙ Th ≅ Tgh` (hypotheses `hl`, `hb`, `hi`), then the paste at
  `g ⊙ h` is the paste at `g` whiskered by `h` followed by the paste at `h` whiskered by `g`, with the associators of the bicategory
  between.
* `scalarBoxLNat_comp g h s : ScalarBoxLNatComp g h s` — `cL_{g ⊙ h}` is the associator, `cL_g ▷ h`, the associator, `g ◁ cL_h`, the
  associator: an equation of 2-isomorphisms `[s]_X ⊙ (g ⊙ h) ≅ (g ⊙ h) ⊙ [s]_Z`.

**The class.** `centralPaste`, `centralPaste_hom`, `centralPaste_comp`: any bicategory. `scalarBoxLNat_comp` binds
`SymmetricMonoidalBicategoryWeak`, the class over which the proposition is typed in its module; the three laws it uses are
stated over `MonoidalBicategoryStruct` and `MonoidalBicategoryWeak`.

**Proof.** `scalarBoxLNat g s` is `centralPaste` of its three cells by `rfl`. Their composition laws are landed:
`lunitNat_comp_hom`, `lunitInvNat_comp_hom` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp`) and
`blockInterchange_comp_right` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp`), each through the tensorator
`tensorLeftComp I g h`; they are inverted and given to `centralPaste_comp`, in which the tensorators cancel in pairs and three
interchanges (`whisker_exchange`) sort the six cells. The cells are `lunitNat`, `tensorLeftComp`
(`Cattrace.Bicategory.Monoidal.Struct`), `blockInterchange` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`) and
`lunitInvNaturality` (`Cattrace.Bicategory.Monoidal.NecklaceMoves`).

**Source.** No document states it; it is a formal consequence of the pseudonaturality of `L`, of `L•` and of the interchange. The
statement is the proposition `ScalarBoxLNatComp` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions`, unchanged.

**The consumer.** `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapClosing` and
the assembly of the route (a later module) take `scalarBoxLNat_comp` for the hypotheses of the assembly
`scalarSwapHeadEnd_of_regions`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Abstract

variable {B' : Type u} [Bicategory.{w, v} B'] {x y ix iy : B'}
  {g : x ⟶ y} {Tg : ix ⟶ iy} {Sx : ix ⟶ ix} {Sy : iy ⟶ iy} {Lx : ix ⟶ x} {Ly : iy ⟶ y} {Lix : x ⟶ ix} {Liy : y ⟶ iy}

/-- The centrality of a box `Lix ⊙ Sx ⊙ Lx` at a 1-cell `g`, pasted from three cells (any bicategory): `lg' : Lx ⊙ g ≅ Tg ⊙ Ly`,
`bg' : Sx ⊙ Tg ≅ Tg ⊙ Sy`, `ig' : Lix ⊙ Tg ≅ g ⊙ Liy`. `scalarBoxLNat g s` is this paste of `(lunitNat g).symm`,
`(blockInterchange s g).symm`, `(lunitInvNaturality g).symm` by `rfl`. -/
def centralPaste (lg' : Lx ≫ g ≅ Tg ≫ Ly) (bg' : Sx ≫ Tg ≅ Tg ≫ Sy) (ig' : Lix ≫ Tg ≅ g ≫ Liy) :
    (Lix ≫ (Sx ≫ Lx)) ≫ g ≅ g ≫ (Liy ≫ (Sy ≫ Ly)) :=
  Iso.refl ((Lix ≫ (Sx ≫ Lx)) ≫ g) ≪⊗≫
    whiskerLeftIso Lix (whiskerLeftIso Sx lg') ≪⊗≫
    whiskerLeftIso Lix (whiskerRightIso bg' Ly) ≪⊗≫
    whiskerRightIso ig' (Sy ≫ Ly) ≪⊗≫
    Iso.refl (g ≫ (Liy ≫ (Sy ≫ Ly)))

theorem centralPaste_hom (lg' : Lx ≫ g ≅ Tg ≫ Ly) (bg' : Sx ≫ Tg ≅ Tg ≫ Sy) (ig' : Lix ≫ Tg ≅ g ≫ Liy) :
    (centralPaste lg' bg' ig').hom =
      𝟙 ((Lix ≫ (Sx ≫ Lx)) ≫ g) ⊗≫ Lix ◁ (Sx ◁ lg'.hom) ⊗≫ Lix ◁ (bg'.hom ▷ Ly) ⊗≫ ig'.hom ▷ (Sy ≫ Ly) ⊗≫
        𝟙 (g ≫ (Liy ≫ (Sy ≫ Ly))) := rfl

variable {z iz : B'} {h : y ⟶ z} {Th : iy ⟶ iz} {Tgh : ix ⟶ iz} {Sz : iz ⟶ iz} {Lz : iz ⟶ z} {Liz : z ⟶ iz}

/-- **The paste respects composition** (any bicategory): given the composition laws of the three families of cells through a
tensorator `χ : Tg ⊙ Th ≅ Tgh`. -/
theorem centralPaste_comp (χ : Tg ≫ Th ≅ Tgh)
    (lg' : Lx ≫ g ≅ Tg ≫ Ly) (lh' : Ly ≫ h ≅ Th ≫ Lz) (lgh' : Lx ≫ (g ≫ h) ≅ Tgh ≫ Lz)
    (bg' : Sx ≫ Tg ≅ Tg ≫ Sy) (bh' : Sy ≫ Th ≅ Th ≫ Sz) (bgh' : Sx ≫ Tgh ≅ Tgh ≫ Sz)
    (ig' : Lix ≫ Tg ≅ g ≫ Liy) (ih' : Liy ≫ Th ≅ h ≫ Liz) (igh' : Lix ≫ Tgh ≅ (g ≫ h) ≫ Liz)
    (hl : lgh'.hom = (α_ Lx g h).inv ≫ lg'.hom ▷ h ≫ (α_ Tg Ly h).hom ≫ Tg ◁ lh'.hom ≫ (α_ Tg Th Lz).inv ≫ χ.hom ▷ Lz)
    (hb : bgh'.hom = Sx ◁ χ.inv ≫ (α_ Sx Tg Th).inv ≫ bg'.hom ▷ Th ≫ (α_ Tg Sy Th).hom ≫ Tg ◁ bh'.hom ≫
      (α_ Tg Th Sz).inv ≫ χ.hom ▷ Sz)
    (hi : igh'.hom = Lix ◁ χ.inv ≫ (α_ Lix Tg Th).inv ≫ ig'.hom ▷ Th ≫ (α_ g Liy Th).hom ≫ g ◁ ih'.hom ≫
      (α_ g h Liz).inv) :
    (centralPaste lgh' bgh' igh').hom =
      (α_ (Lix ≫ (Sx ≫ Lx)) g h).inv ≫ (centralPaste lg' bg' ig').hom ▷ h ≫ (α_ g (Liy ≫ (Sy ≫ Ly)) h).hom ≫
        g ◁ (centralPaste lh' bh' ih').hom ≫ (α_ g h (Liz ≫ (Sz ≫ Lz))).inv := by
  rw [centralPaste_hom, centralPaste_hom, centralPaste_hom, hl, hb, hi]
  calc _
      = 𝟙 ((Lix ≫ (Sx ≫ Lx)) ≫ (g ≫ h)) ⊗≫ Lix ◁ (Sx ◁ (lg'.hom ▷ h)) ⊗≫ Lix ◁ (Sx ◁ (Tg ◁ lh'.hom)) ⊗≫
          Lix ◁ (Sx ◁ ((χ.hom ≫ χ.inv) ▷ Lz)) ⊗≫ Lix ◁ ((bg'.hom ▷ Th) ▷ Lz) ⊗≫ Lix ◁ ((Tg ◁ bh'.hom) ▷ Lz) ⊗≫
          Lix ◁ ((χ.hom ≫ χ.inv) ▷ (Sz ≫ Lz)) ⊗≫ (ig'.hom ▷ Th) ▷ (Sz ≫ Lz) ⊗≫ (g ◁ ih'.hom) ▷ (Sz ≫ Lz) ⊗≫
          𝟙 ((g ≫ h) ≫ (Liz ≫ (Sz ≫ Lz))) := by bicategory
    _ = 𝟙 ((Lix ≫ (Sx ≫ Lx)) ≫ (g ≫ h)) ⊗≫ Lix ◁ (Sx ◁ (lg'.hom ▷ h)) ⊗≫
          Lix ◁ ((Sx ≫ Tg) ◁ lh'.hom ≫ bg'.hom ▷ (Th ≫ Lz)) ⊗≫ Lix ◁ ((Tg ◁ bh'.hom) ▷ Lz) ⊗≫
          (ig'.hom ▷ Th) ▷ (Sz ≫ Lz) ⊗≫ (g ◁ ih'.hom) ▷ (Sz ≫ Lz) ⊗≫ 𝟙 ((g ≫ h) ≫ (Liz ≫ (Sz ≫ Lz))) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 ((Lix ≫ (Sx ≫ Lx)) ≫ (g ≫ h)) ⊗≫ Lix ◁ (Sx ◁ (lg'.hom ▷ h)) ⊗≫
          Lix ◁ (bg'.hom ▷ (Ly ≫ h) ≫ (Tg ≫ Sy) ◁ lh'.hom) ⊗≫ Lix ◁ ((Tg ◁ bh'.hom) ▷ Lz) ⊗≫
          (ig'.hom ▷ Th) ▷ (Sz ≫ Lz) ⊗≫ (g ◁ ih'.hom) ▷ (Sz ≫ Lz) ⊗≫ 𝟙 ((g ≫ h) ≫ (Liz ≫ (Sz ≫ Lz))) := by
        rw [whisker_exchange]
    _ = 𝟙 ((Lix ≫ (Sx ≫ Lx)) ≫ (g ≫ h)) ⊗≫ Lix ◁ (Sx ◁ (lg'.hom ▷ h)) ⊗≫ Lix ◁ (bg'.hom ▷ (Ly ≫ h)) ⊗≫
          Lix ◁ (Tg ◁ (Sy ◁ lh'.hom)) ⊗≫
          ((Lix ≫ Tg) ◁ (bh'.hom ▷ Lz) ≫ ig'.hom ▷ ((Th ≫ Sz) ≫ Lz)) ⊗≫ (g ◁ ih'.hom) ▷ (Sz ≫ Lz) ⊗≫
          𝟙 ((g ≫ h) ≫ (Liz ≫ (Sz ≫ Lz))) := by bicategory
    _ = 𝟙 ((Lix ≫ (Sx ≫ Lx)) ≫ (g ≫ h)) ⊗≫ Lix ◁ (Sx ◁ (lg'.hom ▷ h)) ⊗≫ Lix ◁ (bg'.hom ▷ (Ly ≫ h)) ⊗≫
          Lix ◁ (Tg ◁ (Sy ◁ lh'.hom)) ⊗≫
          (ig'.hom ▷ ((Sy ≫ Th) ≫ Lz) ≫ (g ≫ Liy) ◁ (bh'.hom ▷ Lz)) ⊗≫ (g ◁ ih'.hom) ▷ (Sz ≫ Lz) ⊗≫
          𝟙 ((g ≫ h) ≫ (Liz ≫ (Sz ≫ Lz))) := by rw [whisker_exchange]
    _ = 𝟙 ((Lix ≫ (Sx ≫ Lx)) ≫ (g ≫ h)) ⊗≫ Lix ◁ (Sx ◁ (lg'.hom ▷ h)) ⊗≫ Lix ◁ (bg'.hom ▷ (Ly ≫ h)) ⊗≫
          ((Lix ≫ Tg) ◁ (Sy ◁ lh'.hom) ≫ ig'.hom ▷ (Sy ≫ (Th ≫ Lz))) ⊗≫ g ◁ (Liy ◁ (bh'.hom ▷ Lz)) ⊗≫
          (g ◁ ih'.hom) ▷ (Sz ≫ Lz) ⊗≫ 𝟙 ((g ≫ h) ≫ (Liz ≫ (Sz ≫ Lz))) := by bicategory
    _ = 𝟙 ((Lix ≫ (Sx ≫ Lx)) ≫ (g ≫ h)) ⊗≫ Lix ◁ (Sx ◁ (lg'.hom ▷ h)) ⊗≫ Lix ◁ (bg'.hom ▷ (Ly ≫ h)) ⊗≫
          (ig'.hom ▷ (Sy ≫ (Ly ≫ h)) ≫ (g ≫ Liy) ◁ (Sy ◁ lh'.hom)) ⊗≫ g ◁ (Liy ◁ (bh'.hom ▷ Lz)) ⊗≫
          (g ◁ ih'.hom) ▷ (Sz ≫ Lz) ⊗≫ 𝟙 ((g ≫ h) ≫ (Liz ≫ (Sz ≫ Lz))) := by rw [whisker_exchange]
    _ = _ := by bicategory

end Abstract

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(c2)**: the centrality of the left scalar box respects composition (see `ScalarBoxLNatComp`). Steps: `scalarBoxLNat` is
`centralPaste` of its three cells (`rfl`); the inverted composition laws `lunitNat_comp_hom`, `blockInterchange_comp_right`,
`lunitInvNat_comp_hom`; `centralPaste_comp`. Weights `(0, 0) = (0, 0)`. -/
theorem scalarBoxLNat_comp {X Y Z : B} (g : X ⟶ Y) (h : Y ⟶ Z) (s : unitObj B ⟶ unitObj B) : ScalarBoxLNatComp g h s := by
  have hl : (lunitNat (g ≫ h)).symm.hom =
      (α_ _ _ _).inv ≫ (lunitNat g).symm.hom ▷ h ≫ (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ g) ◁ (lunitNat h).symm.hom ≫
        (α_ _ _ _).inv ≫ (tensorLeftComp (unitObj B) g h).hom ▷ lunit Z := by
    rw [Iso.symm_hom, ← cancel_epi (lunitNat (g ≫ h)).hom, Iso.hom_inv_id, lunitNat_comp_hom]
    simp
  have hb : (blockInterchange s (g ≫ h)).symm.hom =
      (s ⊗ₘ 𝟙 X) ◁ (tensorLeftComp (unitObj B) g h).inv ≫ (α_ _ _ _).inv ≫ (blockInterchange s g).symm.hom ▷ (𝟙 (unitObj B) ⊗ₘ h) ≫
        (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ g) ◁ (blockInterchange s h).symm.hom ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp (unitObj B) g h).hom ▷ (s ⊗ₘ 𝟙 Z) := by
    rw [Iso.symm_hom, ← cancel_epi (blockInterchange s (g ≫ h)).hom, Iso.hom_inv_id, blockInterchange_comp_right]
    simp
  have hi : (lunitInvNaturality (g ≫ h)).symm.hom =
      lunitInv X ◁ (tensorLeftComp (unitObj B) g h).inv ≫ (α_ _ _ _).inv ≫ (lunitInvNaturality g).symm.hom ▷ (𝟙 (unitObj B) ⊗ₘ h) ≫
        (α_ _ _ _).hom ≫ g ◁ (lunitInvNaturality h).symm.hom ≫ (α_ _ _ _).inv := by
    have hi0 : (lunitInvNaturality (g ≫ h)).hom =
        (α_ g h (lunitInv Z)).hom ≫ g ◁ (lunitInvNaturality h).hom ≫ (α_ _ _ _).inv ≫
          (lunitInvNaturality g).hom ▷ (𝟙 (unitObj B) ⊗ₘ h) ≫ (α_ _ _ _).hom ≫
          lunitInv X ◁ (tensorLeftComp (unitObj B) g h).hom := lunitInvNat_comp_hom g h
    rw [Iso.symm_hom, ← cancel_epi (lunitInvNaturality (g ≫ h)).hom, Iso.hom_inv_id, hi0]
    simp
  have key := centralPaste_comp (tensorLeftComp (unitObj B) g h) (lunitNat g).symm (lunitNat h).symm (lunitNat (g ≫ h)).symm
    (blockInterchange s g).symm (blockInterchange s h).symm (blockInterchange s (g ≫ h)).symm
    (lunitInvNaturality g).symm (lunitInvNaturality h).symm (lunitInvNaturality (g ≫ h)).symm hl hb hi
  unfold ScalarBoxLNatComp
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  exact key

end Cattrace.MonoidalBicategory
