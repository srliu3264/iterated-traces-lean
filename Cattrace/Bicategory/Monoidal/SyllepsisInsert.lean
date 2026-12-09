import Cattrace.Bicategory.Monoidal.Sylleptic
import Cattrace.Bicategory.Monoidal.Symmetric

/-!
# Inserting the syllepsis on either side of a 1-cell

DAG node `lem_syllepsis_insert_either_side`. Let `B` be a sylleptic monoidal bicategory
(`Cattrace.SyllepticMonoidalBicategoryStruct`: a braided monoidal bicategory with the syllepsis
`ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙 (X ⊗ Y)` and its modification axiom; Campbell–Ponto, Definition 6.10,
`literature/iterated_traces-src/iterated_traces.tex` lines 1052-1083; Stay, *Compact closed
bicategories*, `literature/stay-compact-closed-bicategories/src/ccb.tex` lines 1943-1957 for the
syllepsis and line 621 for modifications). For 1-cells `f : X → X'`, `g : Y → Y'`, creating the pair of
braidings `b_{X',Y'} ⊙ b_{Y',X'}` to the right of `f ⊗ g` by the inverse syllepsis and moving `f ⊗ g`
to the right through `b_{X',Y'}` by the naturality 2-cell of the braiding gives the same 2-cell as
creating the pair `b_{X,Y} ⊙ b_{Y,X}` to the left of `f ⊗ g` and moving `f ⊗ g` to the left through
`b_{Y,X}` by the inverse naturality 2-cell:

`r⁻¹ ; ((f ⊗ g) ◁ ν⁻¹_{X',Y'}) ; a⁻¹ ; (b_{(f,g)} ▷ b_{Y',X'}) ; a = l⁻¹ ; (ν⁻¹_{X,Y} ▷ (f ⊗ g)) ; a ; (b_{X,Y} ◁ b_{(g,f)}⁻¹)`

as 2-cells `f ⊗ g ⇒ b_{X,Y} ⊙ ((g ⊗ f) ⊙ b_{Y',X'})`. It is the modification condition of the syllepsis at
`(f, g)` solved for the inverses; it is what the structure maps `κ_csh`, `κ_dsh`, `κ_sh` of Theorem 6.18
need where `N` crosses a braiding next to the pair of braidings created by the syllepsis (DAG node
`lem_penumbra_B_P3`, step 6, with `f = N`, `g = U_{A*}`). Neither the braiding axioms `R`, `S` nor the
two sylleptic equations nor the symmetry axiom is used: the statement is over
`SyllepticMonoidalBicategoryStruct`, and the paper's symmetric monoidal bicategory
(`Cattrace.SymmetricMonoidalBicategory`, imported for the DAG) is one.

## Conventions and correspondence with the node

As in `Cattrace.Bicategory.Monoidal.Braided` and `Sylleptic`: composition is diagrammatic (`f ≫ g` is the
paper's `f ⊙ g`, `Γ ≫ Δ` the node's `Γ ; Δ`); `f ⊗ₘ g` is the node's `f ⊗ g`; `braid X Y` is `b_{X,Y}`;
`braidNat f g : (f ⊗ₘ g) ≫ braid X' Y' ≅ braid X Y ≫ (g ⊗ₘ f)` is the node's `b_{(f,g)}` (same direction,
Mathlib's `StrongTrans.naturality`), so `braidNat g f : (g ⊗ₘ f) ≫ braid Y' X' ≅ braid Y X ≫ (f ⊗ₘ g)` is the
node's `b_{(g,f)}`; `syllepsis X Y : braid X Y ≫ braid Y X ≅ 𝟙 (X ⊗ Y)` is `ν_{X,Y}` (the node's `σ`, renamed
`ν` by the maintainer's decision); the associator and unitors of `B` are written by name,
`Bicategory.associator`, `Bicategory.leftUnitor`, `Bicategory.rightUnitor` (the node's `a`, `l`, `r`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.SyllepticMonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **Inserting the syllepsis on either side** (DAG node `lem_syllepsis_insert_either_side`, claim). For
`f : X ⟶ X'`, `g : Y ⟶ Y'`:

`r⁻¹_{f⊗g} ; ((f ⊗ g) ◁ ν⁻¹_{X',Y'}) ; a⁻¹_{f⊗g, b_{X',Y'}, b_{Y',X'}} ; (b_{(f,g)} ▷ b_{Y',X'}) ; a_{b_{X,Y}, g⊗f, b_{Y',X'}}
 = l⁻¹_{f⊗g} ; (ν⁻¹_{X,Y} ▷ (f ⊗ g)) ; a_{b_{X,Y}, b_{Y,X}, f⊗g} ; (b_{X,Y} ◁ b_{(g,f)}⁻¹)`

as 2-cells `f ⊗ g ⇒ b_{X,Y} ⊙ ((g ⊗ f) ⊙ b_{Y',X'})`.

**Proof** (the node's two steps). *Step 1.* The modification condition of the syllepsis at the 1-cell
`(f, g)` of `B × B` (`SyllepticMonoidalBicategoryStruct.syllepsis_naturality f g`), with the naturality
2-cell of the composite transformation `b ⊙ b^{sw}` unfolded (`syllepsisSrcNat f g = compNat (braidNat f g)
(braidNat g f)`, whose `hom` is by definition the pasting
`a⁻¹ ≫ (b_{(f,g)} ▷ b_{Y',X'}) ≫ a ≫ (b_{X,Y} ◁ b_{(g,f)}) ≫ a⁻¹`) and the naturality `ρ_ ≪≫ λ_.symm` of the
identity transformation, reads
`((f ⊗ g) ◁ ν_{X',Y'}) ; r_{f⊗g} ; l⁻¹_{f⊗g} = a⁻¹ ; (b_{(f,g)} ▷ b_{Y',X'}) ; a ; (b_{X,Y} ◁ b_{(g,f)}) ; a⁻¹ ; (ν_{X,Y} ▷ (f ⊗ g))`,
as 2-cells `(f ⊗ g) ⊙ (b_{X',Y'} ⊙ b_{Y',X'}) ⇒ 𝟙 (X ⊗ Y) ⊙ (f ⊗ g)`.
*Step 2.* Rearranging in the hom-category `B(X ⊗ Y, X' ⊗ Y')`, all 2-cells being invertible. Compose
both sides on the left with `r⁻¹_{f⊗g} ; ((f ⊗ g) ◁ ν⁻¹_{X',Y'})`: the left side becomes
`r⁻¹ ; ((f ⊗ g) ◁ ν⁻¹) ; ((f ⊗ g) ◁ ν) ; r ; l⁻¹ = l⁻¹_{f⊗g}` (functoriality of whiskering,
`(f ⊗ g) ◁ (ν⁻¹ ; ν) = 𝟙`, `r⁻¹ ; r = 𝟙`). Compose both sides on the right with
`(ν⁻¹_{X,Y} ▷ (f ⊗ g)) ; a_{b_{X,Y}, b_{Y,X}, f⊗g} ; (b_{X,Y} ◁ b_{(g,f)}⁻¹)` and cancel on the right side
`(ν ▷ (f ⊗ g)) ; (ν⁻¹ ▷ (f ⊗ g)) = 𝟙`, `a⁻¹ ; a = 𝟙` and `(b_{X,Y} ◁ b_{(g,f)}) ; (b_{X,Y} ◁ b_{(g,f)}⁻¹) = 𝟙`:
`l⁻¹ ; (ν⁻¹_{X,Y} ▷ (f ⊗ g)) ; a ; (b_{X,Y} ◁ b_{(g,f)}⁻¹) = r⁻¹ ; ((f ⊗ g) ◁ ν⁻¹_{X',Y'}) ; a⁻¹ ; (b_{(f,g)} ▷ b_{Y',X'}) ; a`,
the claim read from right to left. Only the modification condition of `ν` is used. ∎

Lean: `syllepsis_naturality f g`, unfolded by `rfl` through `syllepsisSrcNat`, `compNat`, `Iso.trans_hom`,
`whiskerRightIso_hom`, `whiskerLeftIso_hom`; then `cancel_epi`/`cancel_mono` on the invertible 2-cells
(`Iso.hom_inv_id`, `whiskerLeft_hom_inv`, `hom_inv_whiskerRight`) and `Category.assoc`. -/
theorem syllepsis_insert_either_side {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (Bicategory.rightUnitor (f ⊗ₘ g)).inv ≫
        (f ⊗ₘ g) ◁ (syllepsis X' Y').inv ≫
        (Bicategory.associator (f ⊗ₘ g) (braid X' Y') (braid Y' X')).inv ≫
        (braidNat f g).hom ▷ braid Y' X' ≫
        (Bicategory.associator (braid X Y) (g ⊗ₘ f) (braid Y' X')).hom =
      (Bicategory.leftUnitor (f ⊗ₘ g)).inv ≫
        (syllepsis X Y).inv ▷ (f ⊗ₘ g) ≫
        (Bicategory.associator (braid X Y) (braid Y X) (f ⊗ₘ g)).hom ≫
        braid X Y ◁ (braidNat g f).inv := by
  -- Step 1: the modification condition of `ν` at `(f, g)`, with `syllepsisSrcNat` unfolded through `compNat`.
  have h := SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality f g
  simp only [syllepsisSrcNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h
  -- Step 2: rearrange in the hom-category, all 2-cells being invertible: compose on the right with
  -- `(b ◁ b_{(g,f)}) ; a⁻¹ ; (ν ▷ (f ⊗ g))` and on the left with `((f ⊗ g) ◁ ν') ; r`, cancel, and read off `h`.
  rw [← cancel_mono (braid X Y ◁ (braidNat g f).hom ≫
      (Bicategory.associator (braid X Y) (braid Y X) (f ⊗ₘ g)).inv ≫ (syllepsis X Y).hom ▷ (f ⊗ₘ g)),
    ← cancel_epi ((f ⊗ₘ g) ◁ (syllepsis X' Y').hom ≫ (Bicategory.rightUnitor (f ⊗ₘ g)).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc,
    inv_hom_whiskerRight, Category.comp_id]
  exact h.symm

end Cattrace.SyllepticMonoidalBicategory
