import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_TenZ_Tools
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor

/-! # The hexagon atom `hexSVar₁W` under a rebracketing of its FIRST argument (`hexSVar₁W_assoc₁`)

G1 (SqC worker, on G3's request through lead G1, 2026-10-30); module `Cattrace.Bicategory.Monoidal.SlotUnitForms.HexVarAssoc3`. PROVED, no
`sorry` of its own; axioms: the three standard ones and `sorryAx` through `rebr` only (the bookkeeping node
`lem_3_fold_braid_compat_assoc_bookkeeping`), as `hexSVar₁W_assoc₂`/`_assoc₃`. Landed imports only (`XiCoreL_TenZ_Tools` for the
`rebr`/`rebrConj` calculus and `ctxIso_trans`, `BraidingNaturalityTensorFactor` for `hexSVar₁_isModif`). Helpers `hva3_*` (private).

## What it says

The first-argument twin of `hexSVar₁W_assoc₂` (HexVarAssoc2, whose docstring names this variant): the HS split
`⟦(X Y) ▷ Z⟧ → ⟦Y ▷ Z⟧ ⟦X ▷ Z⟧` (`hexSVar₁W X Y Z : braid (X ⊗ Y) Z ≅ wS₁Tgt X Y Z`) with the first block `X` written `X₁ ⊗ (X₂ ⊗ X₃)`
equals, as a `rebrConj` factor between the same outer words `A`, `C`, the one with `X` written `(X₁ ⊗ X₂) ⊗ X₃`, in the context
extended by `(a•_{X₁,X₂,X₃} ▷ Y) ▷ Z` before the atom and `Z ◁ (a_{X₁,X₂,X₃} ▷ Y)` after it. Naturality of the hexagon variation `Ŝ`
in its first argument along `assoc X₁ X₂ X₃`.

## Consumers

* TenZ SqC, site C.1 (G1): `hexS3_pair` between K_B.2 = `hexS(u, 7⊗(2 3 4), 9)` and γ₁'s C.1 = `hexS(7, 2 3 4, 9)` yields
  `hexS((u ⊗ 7), 2 3 4, 9)` with `u = X₅ ⊗ X₆`, while the frame-Z letter ct1 (`xcLC_ten`) is `hexS(Zb, 2 3 4, 9)` with
  `Zb = X₅ ⊗ (X₆ ⊗ X₇)`: instance `(X₁, X₂, X₃, Y, Z) = (X₅, X₆, X₇, X₂ ⊗ (X₃ ⊗ X₄), X₉)`, read backwards.
* TenZ SqA, site A.5 (G2): the three-fold split of `⟦(u 7 4) ▷ 3⟧` — `hexS3` between S1.1 = `hexS(u, 7⊗4, 3)` and A.5 = `hexS(7, 4, 3)`
  yields `hexS((u ⊗ 7), 4, 3)`, while AZ.4 is `hexS(Zb, 4, 3)`: instance `(X₅, X₆, X₇, X₄, X₃)`.

## Route (HexVarAssoc2's, mirrored)

`hexSVar₁_isModif a• (𝟙 Y) (𝟙 Z)` (BraidingNaturalityTensorFactor): the mover square `braidNat (a• ⊗ₘ 𝟙 Y) (𝟙 Z)` is
`(Cell.braidNatL ((a• ▷ Y)) rfl Z).eval`; the carry of the five letters of `wS₁Tgt` along `a•` on the first slot is the formal cell
`hva3_cellN` — `Cell.assocNatL a• Y Z`, the hole-free inner letter `X ◁ b_{Y,Z}` passed by the mover as `Cell.interchange a• (braid Y Z)`
(`whiskerNatLeft_braidNat_id_id`, XiYangBaxter), `Cell.assocInvNatL a• Z Y`, the carried braid `b_{X,Z} ▷ Y` as
`Cell.whiskerR (Cell.braidNatL a• rfl Z) Y` between the tensorators (`whiskerNatRight_id_hom`, Hex), `Cell.assocNatM Z a• Y` — whose
2-cell is the `compNat` chain of the axiom (`hva3_cellN_eval_hom`: `dsimp [Cell.eval]`, the two hom lemmas, `bicategory`). The atom
identity `hva3_atom` (`rebr_eq_cell` with the unit cell `hva3_cellU` of `Z ◁ (a• ▷ Y) ⊣ Z ◁ (a ▷ Y)`, the conjugation identity
`hva3_conj_eq`), then `ctxIso_trans`, `ctxIso_rebr`, `rebrConj_congr_of_iso`, `rebrConj_ctx_nest`. Measured 3.8 s. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Cells

variable (X₁ X₂ X₃ Y Z : Obj B)

/-- The mover `a•_{X₁,X₂,X₃}`. -/
private abbrev hva3_m : Word (X₁.tensor (X₂.tensor X₃)) ((X₁.tensor X₂).tensor X₃) := Word.assocInv X₁ X₂ X₃
/-- The pre letter `(a• ▷ Y) ▷ Z` (the `x` of the modification law). -/
private abbrev hva3_x : Word (((X₁.tensor (X₂.tensor X₃)).tensor Y).tensor Z) ((((X₁.tensor X₂).tensor X₃).tensor Y).tensor Z) :=
  Word.whiskerR (Word.whiskerR (hva3_m X₁ X₂ X₃) Y) Z
/-- The letter `Z ◁ (a• ▷ Y)` (the `y` of the modification law). -/
private abbrev hva3_y' : Word (Z.tensor ((X₁.tensor (X₂.tensor X₃)).tensor Y)) (Z.tensor (((X₁.tensor X₂).tensor X₃).tensor Y)) :=
  Word.whiskerL Z (Word.whiskerR (hva3_m X₁ X₂ X₃) Y)

-- the letters of `wS₁Tgt` at `X' = (X₁ ⊗ X₂) ⊗ X₃` (primed) and at `X = X₁ ⊗ (X₂ ⊗ X₃)`
private abbrev hva3_A' := Word.assoc ((X₁.tensor X₂).tensor X₃) Y Z
private abbrev hva3_A := Word.assoc (X₁.tensor (X₂.tensor X₃)) Y Z
private abbrev hva3_B' := Word.whiskerL ((X₁.tensor X₂).tensor X₃) (Word.braid Y Z)
private abbrev hva3_B := Word.whiskerL (X₁.tensor (X₂.tensor X₃)) (Word.braid Y Z)
private abbrev hva3_C' := Word.assocInv ((X₁.tensor X₂).tensor X₃) Z Y
private abbrev hva3_C := Word.assocInv (X₁.tensor (X₂.tensor X₃)) Z Y
private abbrev hva3_D' := Word.whiskerR (Word.braid ((X₁.tensor X₂).tensor X₃) Z) Y
private abbrev hva3_D := Word.whiskerR (Word.braid (X₁.tensor (X₂.tensor X₃)) Z) Y
private abbrev hva3_E' := Word.assoc Z ((X₁.tensor X₂).tensor X₃) Y
private abbrev hva3_E := Word.assoc Z (X₁.tensor (X₂.tensor X₃)) Y
-- the carried letter at its four intermediate positions
private abbrev hva3_k₁ := Word.whiskerR (hva3_m X₁ X₂ X₃) (Y.tensor Z)
private abbrev hva3_k₂ := Word.whiskerR (hva3_m X₁ X₂ X₃) (Z.tensor Y)
private abbrev hva3_k₃ := Word.whiskerR (Word.whiskerR (hva3_m X₁ X₂ X₃) Z) Y
private abbrev hva3_k₄ := Word.whiskerR (Word.whiskerL Z (hva3_m X₁ X₂ X₃)) Y
-- the tails
private abbrev hva3_R₃' := (hva3_D' X₁ X₂ X₃ Y Z).comp (hva3_E' X₁ X₂ X₃ Y Z)
private abbrev hva3_R₂' := (hva3_C' X₁ X₂ X₃ Y Z).comp (hva3_R₃' X₁ X₂ X₃ Y Z)
private abbrev hva3_R₁' := (hva3_B' X₁ X₂ X₃ Y Z).comp (hva3_R₂' X₁ X₂ X₃ Y Z)

/-- The carried letter past `b_{X',Z} ▷ Y`: `braidNatL` under `_ ▷ Y`, between the tensorators. -/
private abbrev hva3_m₄ : Cell ((hva3_k₃ X₁ X₂ X₃ Y Z).comp (hva3_D' X₁ X₂ X₃ Y Z)) ((hva3_D X₁ X₂ X₃ Y Z).comp (hva3_k₄ X₁ X₂ X₃ Y Z)) :=
  Cell.trans (Cell.whiskerRComp (Word.whiskerR (hva3_m X₁ X₂ X₃) Z) (Word.braid ((X₁.tensor X₂).tensor X₃) Z) Y)
    (Cell.trans (Cell.whiskerR (Cell.braidNatL (hva3_m X₁ X₂ X₃) rfl Z) Y)
      (Cell.symm (Cell.whiskerRComp (Word.braid (X₁.tensor (X₂.tensor X₃)) Z) (Word.whiskerL Z (hva3_m X₁ X₂ X₃)) Y)))

private abbrev hva3_inner₃ : Cell ((hva3_k₃ X₁ X₂ X₃ Y Z).comp (hva3_R₃' X₁ X₂ X₃ Y Z))
    ((hva3_D X₁ X₂ X₃ Y Z).comp ((hva3_E X₁ X₂ X₃ Y Z).comp (hva3_y' X₁ X₂ X₃ Y Z))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva3_k₃ X₁ X₂ X₃ Y Z) (hva3_D' X₁ X₂ X₃ Y Z) (hva3_E' X₁ X₂ X₃ Y Z)))
    (Cell.trans (Cell.compR (hva3_m₄ X₁ X₂ X₃ Y Z) (hva3_E' X₁ X₂ X₃ Y Z))
      (Cell.trans (Cell.compAssoc (hva3_D X₁ X₂ X₃ Y Z) (hva3_k₄ X₁ X₂ X₃ Y Z) (hva3_E' X₁ X₂ X₃ Y Z))
        (Cell.compL (hva3_D X₁ X₂ X₃ Y Z) (Cell.assocNatM Z (hva3_m X₁ X₂ X₃) Y))))

private abbrev hva3_inner₂ : Cell ((hva3_k₂ X₁ X₂ X₃ Y Z).comp (hva3_R₂' X₁ X₂ X₃ Y Z))
    ((hva3_C X₁ X₂ X₃ Y Z).comp ((hva3_k₃ X₁ X₂ X₃ Y Z).comp (hva3_R₃' X₁ X₂ X₃ Y Z))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva3_k₂ X₁ X₂ X₃ Y Z) (hva3_C' X₁ X₂ X₃ Y Z) (hva3_R₃' X₁ X₂ X₃ Y Z)))
    (Cell.trans (Cell.compR (Cell.assocInvNatL (hva3_m X₁ X₂ X₃) Z Y) (hva3_R₃' X₁ X₂ X₃ Y Z))
      (Cell.compAssoc (hva3_C X₁ X₂ X₃ Y Z) (hva3_k₃ X₁ X₂ X₃ Y Z) (hva3_R₃' X₁ X₂ X₃ Y Z)))

private abbrev hva3_inner₁ : Cell ((hva3_k₁ X₁ X₂ X₃ Y Z).comp (hva3_R₁' X₁ X₂ X₃ Y Z))
    ((hva3_B X₁ X₂ X₃ Y Z).comp ((hva3_k₂ X₁ X₂ X₃ Y Z).comp (hva3_R₂' X₁ X₂ X₃ Y Z))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva3_k₁ X₁ X₂ X₃ Y Z) (hva3_B' X₁ X₂ X₃ Y Z) (hva3_R₂' X₁ X₂ X₃ Y Z)))
    (Cell.trans (Cell.compR (Cell.interchange (hva3_m X₁ X₂ X₃) (Word.braid Y Z) (Or.inl rfl)) (hva3_R₂' X₁ X₂ X₃ Y Z))
      (Cell.compAssoc (hva3_B X₁ X₂ X₃ Y Z) (hva3_k₂ X₁ X₂ X₃ Y Z) (hva3_R₂' X₁ X₂ X₃ Y Z)))

/-- The carried letter through the five letters, right-nested. -/
private abbrev hva3_outer : Cell ((hva3_x X₁ X₂ X₃ Y Z).comp ((hva3_A' X₁ X₂ X₃ Y Z).comp (hva3_R₁' X₁ X₂ X₃ Y Z)))
    ((hva3_A X₁ X₂ X₃ Y Z).comp ((hva3_B X₁ X₂ X₃ Y Z).comp ((hva3_C X₁ X₂ X₃ Y Z).comp
      ((hva3_D X₁ X₂ X₃ Y Z).comp ((hva3_E X₁ X₂ X₃ Y Z).comp (hva3_y' X₁ X₂ X₃ Y Z)))))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva3_x X₁ X₂ X₃ Y Z) (hva3_A' X₁ X₂ X₃ Y Z) (hva3_R₁' X₁ X₂ X₃ Y Z)))
    (Cell.trans (Cell.compR (Cell.assocNatL (hva3_m X₁ X₂ X₃) Y Z) (hva3_R₁' X₁ X₂ X₃ Y Z))
      (Cell.trans (Cell.compAssoc (hva3_A X₁ X₂ X₃ Y Z) (hva3_k₁ X₁ X₂ X₃ Y Z) (hva3_R₁' X₁ X₂ X₃ Y Z))
        (Cell.compL (hva3_A X₁ X₂ X₃ Y Z) (Cell.trans (hva3_inner₁ X₁ X₂ X₃ Y Z)
          (Cell.compL (hva3_B X₁ X₂ X₃ Y Z) (Cell.trans (hva3_inner₂ X₁ X₂ X₃ Y Z)
            (Cell.compL (hva3_C X₁ X₂ X₃ Y Z) (hva3_inner₃ X₁ X₂ X₃ Y Z))))))))

/-- `wS₁Tgt X Y Z ⊙ y'` right-nested. -/
private abbrev hva3_reassoc : Cell ((wS₁Tgt (X₁.tensor (X₂.tensor X₃)) Y Z).comp (hva3_y' X₁ X₂ X₃ Y Z))
    ((hva3_A X₁ X₂ X₃ Y Z).comp ((hva3_B X₁ X₂ X₃ Y Z).comp ((hva3_C X₁ X₂ X₃ Y Z).comp
      ((hva3_D X₁ X₂ X₃ Y Z).comp ((hva3_E X₁ X₂ X₃ Y Z).comp (hva3_y' X₁ X₂ X₃ Y Z)))))) :=
  Cell.trans (Cell.compAssoc (hva3_A X₁ X₂ X₃ Y Z) _ (hva3_y' X₁ X₂ X₃ Y Z))
    (Cell.compL (hva3_A X₁ X₂ X₃ Y Z) (Cell.trans (Cell.compAssoc (hva3_B X₁ X₂ X₃ Y Z) _ (hva3_y' X₁ X₂ X₃ Y Z))
      (Cell.compL (hva3_B X₁ X₂ X₃ Y Z) (Cell.trans (Cell.compAssoc (hva3_C X₁ X₂ X₃ Y Z) _ (hva3_y' X₁ X₂ X₃ Y Z))
        (Cell.compL (hva3_C X₁ X₂ X₃ Y Z)
          (Cell.compAssoc (hva3_D X₁ X₂ X₃ Y Z) (hva3_E X₁ X₂ X₃ Y Z) (hva3_y' X₁ X₂ X₃ Y Z)))))))

/-- The five-square carry of `wS₁Tgt` along `a•_{X₁,X₂,X₃}` on the first argument as a formal bookkeeping cell. -/
private def hva3_cellN :
    Cell ((hva3_x X₁ X₂ X₃ Y Z).comp (wS₁Tgt ((X₁.tensor X₂).tensor X₃) Y Z))
      ((wS₁Tgt (X₁.tensor (X₂.tensor X₃)) Y Z).comp (hva3_y' X₁ X₂ X₃ Y Z)) :=
  Cell.trans (hva3_outer X₁ X₂ X₃ Y Z) (Cell.symm (hva3_reassoc X₁ X₂ X₃ Y Z))

set_option linter.unusedSimpArgs false in
/-- The five-square carry (the `n'` of `hexSVar₁_isModif a• (𝟙 Y) (𝟙 Z)`) is the 2-cell of the formal cell. -/
private theorem hva3_cellN_eval_hom :
    (hva3_cellN X₁ X₂ X₃ Y Z).eval.hom =
      (compNat (assocNat (Word.assocInv X₁ X₂ X₃).eval (𝟙 Y.eval) (𝟙 Z.eval))
        (compNat (whiskerNatLeft (Word.assocInv X₁ X₂ X₃).eval (braidNat (𝟙 Y.eval) (𝟙 Z.eval)))
          (compNat (assocInvNat (Word.assocInv X₁ X₂ X₃).eval (𝟙 Z.eval) (𝟙 Y.eval))
            (compNat (whiskerNatRight (braidNat (Word.assocInv X₁ X₂ X₃).eval (𝟙 Z.eval)) (𝟙 Y.eval))
              (assocNat (𝟙 Z.eval) (Word.assocInv X₁ X₂ X₃).eval (𝟙 Y.eval)))))).hom := by
  dsimp only [hva3_cellN, hva3_outer, hva3_reassoc, hva3_inner₁, hva3_inner₂, hva3_inner₃, hva3_m₄, Cell.eval, Word.eval,
    Obj.eval, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  simp only [compNat_hom, whiskerNatLeft_braidNat_id_id, whiskerNatRight_id_hom, tensorIsoR, trIso, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The post letter `Z ◁ (a_{X₁,X₂,X₃} ▷ Y)` of the statement. -/
private abbrev hva3_y : Word (Z.tensor (((X₁.tensor X₂).tensor X₃).tensor Y)) (Z.tensor ((X₁.tensor (X₂.tensor X₃)).tensor Y)) :=
  Word.whiskerL Z (Word.whiskerR (Word.assoc X₁ X₂ X₃) Y)

/-- The unit of the whiskered adjoint equivalence `Z ◁ (a• ▷ Y) ⊣ Z ◁ (a ▷ Y)` as a formal cell: `𝟙 ⟶ y' ⊙ y`. -/
private def hva3_cellU : Cell (Word.id (Z.tensor ((X₁.tensor (X₂.tensor X₃)).tensor Y)))
    ((hva3_y' X₁ X₂ X₃ Y Z).comp (hva3_y X₁ X₂ X₃ Y Z)) :=
  Cell.trans (Cell.symm (Cell.whiskerLId Z ((X₁.tensor (X₂.tensor X₃)).tensor Y)))
    (Cell.trans (Cell.whiskerL Z (Cell.symm (Cell.whiskerRId (X₁.tensor (X₂.tensor X₃)) Y)))
      (Cell.trans (Cell.whiskerL Z (Cell.whiskerR (Cell.symm (Cell.assocCounit X₁ X₂ X₃)) Y))
        (Cell.trans (Cell.whiskerL Z (Cell.symm (Cell.whiskerRComp (Word.assocInv X₁ X₂ X₃) (Word.assoc X₁ X₂ X₃) Y)))
          (Cell.symm (Cell.whiskerLComp Z (Word.whiskerR (Word.assocInv X₁ X₂ X₃) Y) (Word.whiskerR (Word.assoc X₁ X₂ X₃) Y))))))

/-- The bookkeeping from `b_{X⊗Y,Z}` to `x ⊙ b_{X'⊗Y,Z} ⊙ y`: the unit, then `braidNatL` backwards. -/
private abbrev hva3_cell₁ : Cell (Word.braid ((X₁.tensor (X₂.tensor X₃)).tensor Y) Z)
    ((hva3_x X₁ X₂ X₃ Y Z).comp ((Word.braid (((X₁.tensor X₂).tensor X₃).tensor Y) Z).comp (hva3_y X₁ X₂ X₃ Y Z))) :=
  Cell.trans (Cell.symm (Cell.compId (Word.braid ((X₁.tensor (X₂.tensor X₃)).tensor Y) Z)))
    (Cell.trans (Cell.compL (Word.braid ((X₁.tensor (X₂.tensor X₃)).tensor Y) Z) (hva3_cellU X₁ X₂ X₃ Y Z))
      (Cell.trans (Cell.symm (Cell.compAssoc (Word.braid ((X₁.tensor (X₂.tensor X₃)).tensor Y) Z) (hva3_y' X₁ X₂ X₃ Y Z)
          (hva3_y X₁ X₂ X₃ Y Z)))
        (Cell.trans (Cell.compR (Cell.symm (Cell.braidNatL (Word.whiskerR (Word.assocInv X₁ X₂ X₃) Y) rfl Z))
            (hva3_y X₁ X₂ X₃ Y Z))
          (Cell.compAssoc (hva3_x X₁ X₂ X₃ Y Z) (Word.braid (((X₁.tensor X₂).tensor X₃).tensor Y) Z) (hva3_y X₁ X₂ X₃ Y Z)))))

/-- The bookkeeping from `x ⊙ wS₁Tgt X' Y Z ⊙ y` to `wS₁Tgt X Y Z`: the carry cell, then the unit backwards. -/
private abbrev hva3_cell₂ : Cell ((hva3_x X₁ X₂ X₃ Y Z).comp ((wS₁Tgt ((X₁.tensor X₂).tensor X₃) Y Z).comp (hva3_y X₁ X₂ X₃ Y Z)))
    (wS₁Tgt (X₁.tensor (X₂.tensor X₃)) Y Z) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva3_x X₁ X₂ X₃ Y Z) (wS₁Tgt ((X₁.tensor X₂).tensor X₃) Y Z) (hva3_y X₁ X₂ X₃ Y Z)))
    (Cell.trans (Cell.compR (hva3_cellN X₁ X₂ X₃ Y Z) (hva3_y X₁ X₂ X₃ Y Z))
      (Cell.trans (Cell.compAssoc (wS₁Tgt (X₁.tensor (X₂.tensor X₃)) Y Z) (hva3_y' X₁ X₂ X₃ Y Z) (hva3_y X₁ X₂ X₃ Y Z))
        (Cell.trans (Cell.compL (wS₁Tgt (X₁.tensor (X₂.tensor X₃)) Y Z) (Cell.symm (hva3_cellU X₁ X₂ X₃ Y Z)))
          (Cell.compId (wS₁Tgt (X₁.tensor (X₂.tensor X₃)) Y Z)))))

omit [Bicategory B] [SymmetricMonoidalBicategory B] in
private theorem hva3_braids₁ :
    (Word.braid ((X₁.tensor (X₂.tensor X₃)).tensor Y) Z).braids =
      ((hva3_x X₁ X₂ X₃ Y Z).comp ((Word.braid (((X₁.tensor X₂).tensor X₃).tensor Y) Z).comp (hva3_y X₁ X₂ X₃ Y Z))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory B] [SymmetricMonoidalBicategory B] in
private theorem hva3_braids₂ :
    ((hva3_x X₁ X₂ X₃ Y Z).comp ((wS₁Tgt ((X₁.tensor X₂).tensor X₃) Y Z).comp (hva3_y X₁ X₂ X₃ Y Z))).braids =
      (wS₁Tgt (X₁.tensor (X₂.tensor X₃)) Y Z).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Cells

/-- **The conjugation identity** (any bicategory; the `hva2_conj_eq` of HexVarAssoc2, restated). -/
private theorem hva3_conj_eq {C : Type u} [Bicategory.{w, v} C] {P P' Q Q' : C} {x : P ⟶ P'} {bZ' TZ' : P' ⟶ Q'}
    {bZ TZ : P ⟶ Q} {y' : Q ⟶ Q'} {y : Q' ⟶ Q} (N : x ≫ bZ' ≅ bZ ≫ y') {N' : x ≫ TZ' ⟶ TZ ≫ y'} {R' : bZ' ⟶ TZ'}
    {R : bZ ⟶ TZ} (hI : x ◁ R' ≫ N' = N.hom ≫ R ▷ y') (u : 𝟙 Q ≅ y' ≫ y) :
    ((ρ_ bZ).inv ≫ bZ ◁ u.hom ≫ (α_ bZ y' y).inv ≫ N.inv ▷ y ≫ (α_ x bZ' y).hom) ≫ x ◁ (R' ▷ y) ≫
      ((α_ x TZ' y).inv ≫ N' ▷ y ≫ (α_ TZ y' y).hom ≫ TZ ◁ u.inv ≫ (ρ_ TZ).hom) = R := by
  calc _ = 𝟙 _ ⊗≫ bZ ◁ u.hom ⊗≫ (N.inv ≫ x ◁ R' ≫ N') ▷ y ⊗≫ TZ ◁ u.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ bZ ◁ u.hom ⊗≫ (R ▷ y') ▷ y ⊗≫ TZ ◁ u.inv ⊗≫ 𝟙 _ := by rw [hI, Iso.inv_hom_id_assoc]
    _ = 𝟙 _ ⊗≫ (bZ ◁ u.hom ≫ R ▷ (y' ≫ y)) ⊗≫ TZ ◁ u.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (R ▷ 𝟙 Q ≫ TZ ◁ u.hom) ⊗≫ TZ ◁ u.inv ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ R ▷ 𝟙 Q ⊗≫ (TZ ◁ u.hom ≫ TZ ◁ u.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = R := by rw [whiskerLeft_hom_inv]; bicategory

section Atom

variable (X₁ X₂ X₃ Y Z : Obj B)

/-- **The atom under the rebracketing of its first argument**: `Ŝ(X₁⊗(X₂⊗X₃), Y, Z)` is `Ŝ((X₁⊗X₂)⊗X₃, Y, Z)` in the context
`x ◁ _ ▷ y`, framed by bookkeeping (`hexSVar₁_isModif a• (𝟙 Y) (𝟙 Z)`). -/
private theorem hva3_atom :
    hexSVar₁W (X₁.tensor (X₂.tensor X₃)) Y Z =
      rebr (Word.braid ((X₁.tensor (X₂.tensor X₃)).tensor Y) Z)
          ((hva3_x X₁ X₂ X₃ Y Z).comp ((Word.braid (((X₁.tensor X₂).tensor X₃).tensor Y) Z).comp (hva3_y X₁ X₂ X₃ Y Z)))
          (hva3_braids₁ X₁ X₂ X₃ Y Z) ≪≫
        ctxIso (hva3_x X₁ X₂ X₃ Y Z) (hexSVar₁W ((X₁.tensor X₂).tensor X₃) Y Z) (hva3_y X₁ X₂ X₃ Y Z) ≪≫
        rebr ((hva3_x X₁ X₂ X₃ Y Z).comp ((wS₁Tgt ((X₁.tensor X₂).tensor X₃) Y Z).comp (hva3_y X₁ X₂ X₃ Y Z)))
          (wS₁Tgt (X₁.tensor (X₂.tensor X₃)) Y Z) (hva3_braids₂ X₁ X₂ X₃ Y Z) := by
  have hI := (hexSVar₁_isModif (assocInv X₁.eval X₂.eval X₃.eval) (𝟙 Y.eval) (𝟙 Z.eval)).eq
  ext
  rw [Iso.trans_hom, Iso.trans_hom, rebr_eq_cell (hva3_cell₁ X₁ X₂ X₃ Y Z), rebr_eq_cell (hva3_cell₂ X₁ X₂ X₃ Y Z)]
  dsimp only [hva3_cell₁, hva3_cell₂, Cell.eval, Word.eval, Obj.eval, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso,
    ctxIso]
  rw [hva3_cellN_eval_hom]
  exact (hva3_conj_eq (braidNat (assocInv X₁.eval X₂.eval X₃.eval ⊗ₘ 𝟙 Y.eval) (𝟙 Z.eval)) hI
    (hva3_cellU X₁ X₂ X₃ Y Z).eval).symm

end Atom

/-- **`hexSVar₁W` under a rebracketing of its first argument**: the HS split `⟦(X Y) ▷ Z⟧ → ⟦Y▷Z⟧ ⟦X▷Z⟧` with the block `X` written
`X₁ ⊗ (X₂ ⊗ X₃)` equals the one with `(X₁ ⊗ X₂) ⊗ X₃`, as `rebrConj` factors between the same outer words (`(a•_{X₁,X₂,X₃} ▷ Y) ▷ Z`
before, `Z ◁ (a_{X₁,X₂,X₃} ▷ Y)` after). Naturality of the hexagon variation in its first argument along `assoc X₁ X₂ X₃`
(`hexSVar₁_isModif a• (𝟙 Y) (𝟙 Z)`; the first-argument twin of `hexSVar₁W_assoc₂`, HexVarAssoc2). Consumers: TenZ SqC site C.1,
TenZ SqA site A.5 (module docstring). -/
theorem hexSVar₁W_assoc₁ (X₁ X₂ X₃ Y Z : Obj B) {a b : Obj B}
    (pre : Word a (((X₁.tensor (X₂.tensor X₃)).tensor Y).tensor Z))
    (post : Word (Z.tensor ((X₁.tensor (X₂.tensor X₃)).tensor Y)) b)
    {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((Word.braid ((X₁.tensor (X₂.tensor X₃)).tensor Y) Z).comp post)).braids)
    (h₂ : (pre.comp ((wS₁Tgt (X₁.tensor (X₂.tensor X₃)) Y Z).comp post)).braids = C.braids)
    (h₁' : A.braids = ((pre.comp (Word.whiskerR (Word.whiskerR (Word.assocInv X₁ X₂ X₃) Y) Z)).comp
      ((Word.braid (((X₁.tensor X₂).tensor X₃).tensor Y) Z).comp
        ((Word.whiskerL Z (Word.whiskerR (Word.assoc X₁ X₂ X₃) Y)).comp post))).braids)
    (h₂' : ((pre.comp (Word.whiskerR (Word.whiskerR (Word.assocInv X₁ X₂ X₃) Y) Z)).comp
      ((wS₁Tgt ((X₁.tensor X₂).tensor X₃) Y Z).comp
        ((Word.whiskerL Z (Word.whiskerR (Word.assoc X₁ X₂ X₃) Y)).comp post))).braids = C.braids) :
    rebrConj A C (ctxIso pre (hexSVar₁W (X₁.tensor (X₂.tensor X₃)) Y Z) post) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerR (Word.whiskerR (Word.assocInv X₁ X₂ X₃) Y) Z))
        (hexSVar₁W ((X₁.tensor X₂).tensor X₃) Y Z)
        ((Word.whiskerL Z (Word.whiskerR (Word.assoc X₁ X₂ X₃) Y)).comp post)) h₁' h₂' := by
  rw [hva3_atom, ctxIso_trans, ctxIso_trans, ctxIso_rebr, ctxIso_rebr, rebrConj_congr_of_iso _ _ _ _ rfl,
    rebrConj_ctx_nest]

end BraidedMonoidalBicategory

end Cattrace
