import Cattrace.Bicategory.Monoidal.SlotUnitForms.HexVarAssoc

/-! # The hexagon atom `hexSVar₁W` under a NESTED rebracketing of its third argument (`hexSVar₁W_assoc₃_nested`)

STATEMENT FILE (G2 worker aed0, 2026-10-27 06:05Z, on G3's assignment through lead G2, for G1's worker A — γ₁'s E1, and E2; proposed module
`Cattrace.Bicategory.Monoidal.SlotUnitForms.HexVarAssoc3Nested`). PROVED (aed0, 06:25Z; no `sorry` of its own; statement byte-identical
to the one sent for the form check at 06:05Z, md5 3b977a80bddeacd8d4ad9953261ac528). The one import `HexVarAssoc` (landed
20261027T032557-G3-1750008; its closure has everything the route uses — nothing of `HexVarAssoc` itself, its helpers being private: the module
compiles with HexVarAssoc's own three imports in its place, checked); profile: rebr (bookkeeping) — `hexSVar₁W_assoc₃` (HexVarAssoc l.334)
with the rebracketing letter `a•_{Z₁,Z₂,Z₃}` replaced by the NESTED letter `Z₁ ◁ a•_{Z₂,Z₃,Z₄}`. Helpers `hva3n_*` (private), before the
theorem's docstring.

## Source: why it is needed (G1's worker A, γ₁'s E1; E2 hits it too)

The frozen `A1⁻¹` is `hexSVar₁W X₃ X₄ (X₅ ⊗ (X₆ ⊗ (X₇ ⊗ X₈)))`; `shuffle22_pair` (XiShuffles l.635) with `Z = Zb = X₅ ⊗ (X₆ ⊗ X₇)`, `W = X₈`
gives `hexSVar₁W X₃ X₄ ((X₅ ⊗ (X₆ ⊗ X₇)) ⊗ X₈)`; the landed `hexSVar₁W_assoc₃` (at `Z₁ = X₅`, `Z₂ = X₆ ⊗ X₇`, `Z₃ = X₈`) reaches
`X₅ ⊗ ((X₆ ⊗ X₇) ⊗ X₈)`; the last step to `X₅ ⊗ (X₆ ⊗ (X₇ ⊗ X₈))` is the edge `X₅ ⊗ ((X₆ X₇) X₈) → X₅ ⊗ (X₆ (X₇ X₈))` of the associahedron
pentagon on `X₅ X₆ X₇ X₈`, which rebrackets INSIDE the third argument under `X₅ ◁ _`: this lemma. Instance: `X = X₃`, `Y = X₄`, `Z₁ = X₅`,
`(Z₂, Z₃, Z₄) = (X₆, X₇, X₈)`. (The GENERAL form — `hexSVar₁W X Y Z` natural along any braid-free `w : Word Z Z'` with an inverse `w'` and a
counit cell, subsuming `assoc₃` and this lemma — has the same proof with `w` abstract; it is not stated here so that this lemma does not wait on it.)

## What it says

The HS split `⟦(X Y) ▷ Z⟧ → ⟦Y ▷ Z⟧ ⟦X ▷ Z⟧` (`hexSVar₁W X Y Z : braid (X ⊗ Y) Z ≅ wS₁Tgt X Y Z`, XiNormalForm l.104/109) with the block
`Z = Z₁ ⊗ (Z₂ ⊗ (Z₃ ⊗ Z₄))` equals, as a `rebrConj` factor between the same outer words `A`, `C`, the one with `Z = Z₁ ⊗ ((Z₂ ⊗ Z₃) ⊗ Z₄)`
in the context extended by `(X ⊗ Y) ◁ (Z₁ ◁ a•_{Z₂,Z₃,Z₄})` before the atom and `(Z₁ ◁ a_{Z₂,Z₃,Z₄}) ▷ (X ⊗ Y)` after it (the two letters are
absorbed by the stations' `rebr`s: the braid letters and the two `wS₁Tgt`s have the same `braids`). Naturality of the hexagon variation `Ŝ`
in its third argument along `𝟙 Z₁ ⊗ₘ assoc Z₂ Z₃ Z₄`. Edge-tested at the instance (`scratch/EdgeTest_HexVarAssoc3Nested.lean`: both sides
typecheck, the four `braids` hypotheses close by `simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append,
List.append_nil]`, with trivial and with G4-shaped outer context).

## Route (the S-half of HexVarAssoc with `w := Word.whiskerL Z₁ (Word.assocInv Z₂ Z₃ Z₄)`, in the atom architecture of `hexSVar₁W_assoc₂`)

1. `hexSVar₁_isModif (𝟙 X) (𝟙 Y) w.eval` (BraidingNaturalityTensorFactor l.85), `w.eval = 𝟙 Z₁ ⊗ₘ a•_{Z₂,Z₃,Z₄}`: the axiom
   `((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ w) ◁ Ŝ(X,Y,Z').hom ≫ N'.hom = (braidNat (𝟙 X ⊗ₘ 𝟙 Y) w).hom ≫ Ŝ(X,Y,Z).hom ▷ (w ⊗ₘ (𝟙 X ⊗ₘ 𝟙 Y))`, `N'` the pasting of
   the five letters' squares `assocNat (𝟙 X) (𝟙 Y) w`, `whiskerNatLeft (𝟙 X) (braidNat (𝟙 Y) w)`, `assocInvNat (𝟙 X) w (𝟙 Y)`,
   `whiskerNatRight (braidNat (𝟙 X) w) (𝟙 Y)`, `assocNat w (𝟙 X) (𝟙 Y)` — every letter contains the mover (no inert braid).
2. The mover square of the Cell calculus is `braidNat (𝟙 (X ⊗ Y)) w` (`Cell.braidNatR (X ⊗ Y) w rfl`; `w.braids = []` by `rfl`): it is
   the axiom's `braidNat (𝟙 X ⊗ₘ 𝟙 Y) w` between the unit constraints `ι_{X,Y}` (`hva_S_braidNat_conj` of HexVarAssoc: `braidNat_natural` at
   `(tensorFun B).mapId (X, Y)`; restated here), so the carry cell is stated between `tensorIdLeft X Y w` and `tensorIdRight w X Y`
   (`IsModif.conj_letters`, as `hva_S_isModif`). The carry cell `hva3n_cellN : Cell (((X ⊗ Y) ◁ w) ⊙ wS₁Tgt X Y Z') (wS₁Tgt X Y Z ⊙ (w ▷ (X ⊗ Y)))`
   is `assocNatR X Y w`, `whiskerL X (braidNatR Y w rfl)` with `whiskerLComp`, `assocInvNatM X w Y`, `whiskerR (braidNatR X w rfl) Y` with
   `whiskerRComp`, `assocNatL w X Y`, and the `compAssoc` re-bracketings (`hva_S_c₂` with `w` in place of `a•`); its `eval` is `N'` conjugated
   by `ι` (`ext; dsimp only [Cell.eval, Word.eval, Obj.eval, wS₁Tgt, compNat, tlComp₂₂, trComp₂₂, tlWhisk, trWhisk, tlIso, trIso, tensorIdLeft,
   tensorIdRight, tensorIsoL, tensorIsoR, Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, PrelaxFunctor.map₂Iso, Iso.prod];
   bicategory`, then `tlComp₂₂_eq_whiskerNatLeft`, `trComp₂₂_eq_whiskerNatRight`).
3. The atom identity (`hva3n_atom`): `Ŝ(X,Y,Z) = rebr b (x ⊙ b' ⊙ y) ≪≫ ctxIso x Ŝ(X,Y,Z') y ≪≫ rebr (x ⊙ wS₁Tgt' ⊙ y) wS₁Tgt` with
   `x = (X ⊗ Y) ◁ w`, `y = (Z₁ ◁ a_{Z₂,Z₃,Z₄}) ▷ (X ⊗ Y)`, from the unit cell `𝟙 ⟶ (w ▷ (X ⊗ Y)) ⊙ y` (`whiskerRId`, `whiskerR (whiskerL Z₁
   (assocCounit Z₂ Z₃ Z₄)⁻¹) (X ⊗ Y)`, `whiskerLComp`, `whiskerRComp`) and the conjugation identity `hva_R_conj_eq` (restated) at the law of
   step 1 — exactly `hva2_atom` of HexVarAssoc2 with the roles of the second and third argument exchanged and the `ι`-conjugated law.
4. The theorem: `rw [hva3n_atom, ctxIso_trans, ctxIso_trans, ctxIso_rebr, ctxIso_rebr, rebrConj_congr_of_iso _ _ _ _ rfl, rebrConj_ctx_nest]`.
   Implemented exactly so (`hva3n_cellN`, `hva3n_cellN_eval`, `hva3n_isModif`, `hva3n_cellU`, `hva3n_cell₁/₂`, `hva3n_braids₁/₂`,
   `hva3n_braidNat_conj`, `hva3n_conj_eq`, `hva3n_atom`); `w.braids = []` is `rfl`. Measured `SHEAF_GROUP=G2 tools/lean_file.sh`: 4.3 s
   for the module (assoc₂: 3.8 s).

## Footprint

Axioms: the standard three + `sorryAx` through `rebr` only (the bookkeeping node `lem_3_fold_braid_compat_assoc_bookkeeping`), as
`hexSVar₁W_assoc₃`/`assoc₂`; no unit leaf, no `syllepsis_unit_left` (checked on a separate copy, `scratch/AxCheck_HexVarAssoc3Nested.lean`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Cells

variable (X Y Z₁ Z₂ Z₃ Z₄ : Obj B)

/-- The nested rebracketing letter `Z₁ ◁ a•_{Z₂,Z₃,Z₄}` (the mover `w`). -/
private abbrev hva3n_w : Word (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))) (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄)) :=
  Word.whiskerL Z₁ (Word.assocInv Z₂ Z₃ Z₄)

/-- The pre letter `(X ⊗ Y) ◁ w` (the `x` of the modification law). -/
private abbrev hva3n_x : Word ((X.tensor Y).tensor (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) ((X.tensor Y).tensor (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))) :=
  Word.whiskerL (X.tensor Y) (hva3n_w Z₁ Z₂ Z₃ Z₄)

/-- The letter `w ▷ (X ⊗ Y)` (the `y` of the modification law). -/
private abbrev hva3n_y' : Word ((Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))).tensor (X.tensor Y)) ((Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄)).tensor (X.tensor Y)) :=
  Word.whiskerR (hva3n_w Z₁ Z₂ Z₃ Z₄) (X.tensor Y)

-- the letters of `wS₁Tgt` at `Z' = Z₁ ⊗ ((Z₂ ⊗ Z₃) ⊗ Z₄)` (primed) and at `Z = Z₁ ⊗ (Z₂ ⊗ (Z₃ ⊗ Z₄))`
private abbrev hva3n_A' := Word.assoc X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))
private abbrev hva3n_A := Word.assoc X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))
private abbrev hva3n_B' := Word.whiskerL X (Word.braid Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄)))
private abbrev hva3n_B := Word.whiskerL X (Word.braid Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))))
private abbrev hva3n_C' := Word.assocInv X (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄)) Y
private abbrev hva3n_C := Word.assocInv X (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))) Y
private abbrev hva3n_D' := Word.whiskerR (Word.braid X (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))) Y
private abbrev hva3n_D := Word.whiskerR (Word.braid X (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) Y
private abbrev hva3n_E' := Word.assoc (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄)) X Y
private abbrev hva3n_E := Word.assoc (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))) X Y
-- the carried letter at its four intermediate positions
private abbrev hva3n_k₁ := Word.whiskerL X (Word.whiskerL Y (hva3n_w Z₁ Z₂ Z₃ Z₄))
private abbrev hva3n_k₂ := Word.whiskerL X (Word.whiskerR (hva3n_w Z₁ Z₂ Z₃ Z₄) Y)
private abbrev hva3n_k₃ := Word.whiskerR (Word.whiskerL X (hva3n_w Z₁ Z₂ Z₃ Z₄)) Y
private abbrev hva3n_k₄ := Word.whiskerR (Word.whiskerR (hva3n_w Z₁ Z₂ Z₃ Z₄) X) Y
-- the tails
private abbrev hva3n_R₃' := (hva3n_D' X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_E' X Y Z₁ Z₂ Z₃ Z₄)
private abbrev hva3n_R₂' := (hva3n_C' X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_R₃' X Y Z₁ Z₂ Z₃ Z₄)
private abbrev hva3n_R₁' := (hva3n_B' X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_R₂' X Y Z₁ Z₂ Z₃ Z₄)

/-- The carried letter past `X ◁ b_{Y,Z'}`: `braidNatR` under `X ◁ _`, between the tensorators. -/
private abbrev hva3n_m₂ : Cell ((hva3n_k₁ X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_B' X Y Z₁ Z₂ Z₃ Z₄)) ((hva3n_B X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_k₂ X Y Z₁ Z₂ Z₃ Z₄)) :=
  Cell.trans (Cell.whiskerLComp X (Word.whiskerL Y (hva3n_w Z₁ Z₂ Z₃ Z₄)) (Word.braid Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))))
    (Cell.trans (Cell.whiskerL X (Cell.braidNatR Y (hva3n_w Z₁ Z₂ Z₃ Z₄) rfl))
      (Cell.symm (Cell.whiskerLComp X (Word.braid Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) (Word.whiskerR (hva3n_w Z₁ Z₂ Z₃ Z₄) Y))))

/-- The carried letter past `b_{X,Z'} ▷ Y`: `braidNatR` under `_ ▷ Y`, between the tensorators. -/
private abbrev hva3n_m₄ : Cell ((hva3n_k₃ X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_D' X Y Z₁ Z₂ Z₃ Z₄)) ((hva3n_D X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_k₄ X Y Z₁ Z₂ Z₃ Z₄)) :=
  Cell.trans (Cell.whiskerRComp (Word.whiskerL X (hva3n_w Z₁ Z₂ Z₃ Z₄)) (Word.braid X (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))) Y)
    (Cell.trans (Cell.whiskerR (Cell.braidNatR X (hva3n_w Z₁ Z₂ Z₃ Z₄) rfl) Y)
      (Cell.symm (Cell.whiskerRComp (Word.braid X (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) (Word.whiskerR (hva3n_w Z₁ Z₂ Z₃ Z₄) X) Y)))

private abbrev hva3n_inner₃ : Cell ((hva3n_k₃ X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_R₃' X Y Z₁ Z₂ Z₃ Z₄))
    ((hva3n_D X Y Z₁ Z₂ Z₃ Z₄).comp ((hva3n_E X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva3n_k₃ X Y Z₁ Z₂ Z₃ Z₄) (hva3n_D' X Y Z₁ Z₂ Z₃ Z₄) (hva3n_E' X Y Z₁ Z₂ Z₃ Z₄)))
    (Cell.trans (Cell.compR (hva3n_m₄ X Y Z₁ Z₂ Z₃ Z₄) (hva3n_E' X Y Z₁ Z₂ Z₃ Z₄))
      (Cell.trans (Cell.compAssoc (hva3n_D X Y Z₁ Z₂ Z₃ Z₄) (hva3n_k₄ X Y Z₁ Z₂ Z₃ Z₄) (hva3n_E' X Y Z₁ Z₂ Z₃ Z₄))
        (Cell.compL (hva3n_D X Y Z₁ Z₂ Z₃ Z₄) (Cell.assocNatL (hva3n_w Z₁ Z₂ Z₃ Z₄) X Y))))

private abbrev hva3n_inner₂ : Cell ((hva3n_k₂ X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_R₂' X Y Z₁ Z₂ Z₃ Z₄))
    ((hva3n_C X Y Z₁ Z₂ Z₃ Z₄).comp ((hva3n_k₃ X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_R₃' X Y Z₁ Z₂ Z₃ Z₄))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva3n_k₂ X Y Z₁ Z₂ Z₃ Z₄) (hva3n_C' X Y Z₁ Z₂ Z₃ Z₄) (hva3n_R₃' X Y Z₁ Z₂ Z₃ Z₄)))
    (Cell.trans (Cell.compR (Cell.assocInvNatM X (hva3n_w Z₁ Z₂ Z₃ Z₄) Y) (hva3n_R₃' X Y Z₁ Z₂ Z₃ Z₄))
      (Cell.compAssoc (hva3n_C X Y Z₁ Z₂ Z₃ Z₄) (hva3n_k₃ X Y Z₁ Z₂ Z₃ Z₄) (hva3n_R₃' X Y Z₁ Z₂ Z₃ Z₄)))

private abbrev hva3n_inner₁ : Cell ((hva3n_k₁ X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_R₁' X Y Z₁ Z₂ Z₃ Z₄))
    ((hva3n_B X Y Z₁ Z₂ Z₃ Z₄).comp ((hva3n_k₂ X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_R₂' X Y Z₁ Z₂ Z₃ Z₄))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva3n_k₁ X Y Z₁ Z₂ Z₃ Z₄) (hva3n_B' X Y Z₁ Z₂ Z₃ Z₄) (hva3n_R₂' X Y Z₁ Z₂ Z₃ Z₄)))
    (Cell.trans (Cell.compR (hva3n_m₂ X Y Z₁ Z₂ Z₃ Z₄) (hva3n_R₂' X Y Z₁ Z₂ Z₃ Z₄))
      (Cell.compAssoc (hva3n_B X Y Z₁ Z₂ Z₃ Z₄) (hva3n_k₂ X Y Z₁ Z₂ Z₃ Z₄) (hva3n_R₂' X Y Z₁ Z₂ Z₃ Z₄)))

/-- The carried letter through the five letters, right-nested. -/
private abbrev hva3n_outer : Cell ((hva3n_x X Y Z₁ Z₂ Z₃ Z₄).comp ((hva3n_A' X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_R₁' X Y Z₁ Z₂ Z₃ Z₄)))
    ((hva3n_A X Y Z₁ Z₂ Z₃ Z₄).comp ((hva3n_B X Y Z₁ Z₂ Z₃ Z₄).comp ((hva3n_C X Y Z₁ Z₂ Z₃ Z₄).comp
      ((hva3n_D X Y Z₁ Z₂ Z₃ Z₄).comp ((hva3n_E X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄)))))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva3n_x X Y Z₁ Z₂ Z₃ Z₄) (hva3n_A' X Y Z₁ Z₂ Z₃ Z₄) (hva3n_R₁' X Y Z₁ Z₂ Z₃ Z₄)))
    (Cell.trans (Cell.compR (Cell.assocNatR X Y (hva3n_w Z₁ Z₂ Z₃ Z₄)) (hva3n_R₁' X Y Z₁ Z₂ Z₃ Z₄))
      (Cell.trans (Cell.compAssoc (hva3n_A X Y Z₁ Z₂ Z₃ Z₄) (hva3n_k₁ X Y Z₁ Z₂ Z₃ Z₄) (hva3n_R₁' X Y Z₁ Z₂ Z₃ Z₄))
        (Cell.compL (hva3n_A X Y Z₁ Z₂ Z₃ Z₄) (Cell.trans (hva3n_inner₁ X Y Z₁ Z₂ Z₃ Z₄)
          (Cell.compL (hva3n_B X Y Z₁ Z₂ Z₃ Z₄) (Cell.trans (hva3n_inner₂ X Y Z₁ Z₂ Z₃ Z₄)
            (Cell.compL (hva3n_C X Y Z₁ Z₂ Z₃ Z₄) (hva3n_inner₃ X Y Z₁ Z₂ Z₃ Z₄))))))))

/-- `wS₁Tgt X Y Z ⊙ y'` right-nested. -/
private abbrev hva3n_reassoc : Cell ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))).comp (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄))
    ((hva3n_A X Y Z₁ Z₂ Z₃ Z₄).comp ((hva3n_B X Y Z₁ Z₂ Z₃ Z₄).comp ((hva3n_C X Y Z₁ Z₂ Z₃ Z₄).comp
      ((hva3n_D X Y Z₁ Z₂ Z₃ Z₄).comp ((hva3n_E X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄)))))) :=
  Cell.trans (Cell.compAssoc (hva3n_A X Y Z₁ Z₂ Z₃ Z₄) _ (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄))
    (Cell.compL (hva3n_A X Y Z₁ Z₂ Z₃ Z₄) (Cell.trans (Cell.compAssoc (hva3n_B X Y Z₁ Z₂ Z₃ Z₄) _ (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄))
      (Cell.compL (hva3n_B X Y Z₁ Z₂ Z₃ Z₄) (Cell.trans (Cell.compAssoc (hva3n_C X Y Z₁ Z₂ Z₃ Z₄) _ (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄))
        (Cell.compL (hva3n_C X Y Z₁ Z₂ Z₃ Z₄)
          (Cell.compAssoc (hva3n_D X Y Z₁ Z₂ Z₃ Z₄) (hva3n_E X Y Z₁ Z₂ Z₃ Z₄) (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄)))))))

/-- The five-square carry of `wS₁Tgt` along the nested letter `w = Z₁ ◁ a•_{Z₂,Z₃,Z₄}` on the third argument as a formal
bookkeeping cell (`hva_S_c₂` of HexVarAssoc with `w` in place of `a•`). -/
private def hva3n_cellN :
    Cell ((hva3n_x X Y Z₁ Z₂ Z₃ Z₄).comp (wS₁Tgt X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))))
      ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))).comp (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄)) :=
  Cell.trans (hva3n_outer X Y Z₁ Z₂ Z₃ Z₄) (Cell.symm (hva3n_reassoc X Y Z₁ Z₂ Z₃ Z₄))

set_option linter.unusedSimpArgs false in
/-- The carry cell evaluates to the target naturality chain of `hexSVar₁_isModif (𝟙 X) (𝟙 Y) w` between the unit constraints
`ι_{X,Y}` (`tensorIdLeft`, `tensorIdRight`). -/
private theorem hva3n_cellN_eval :
    (hva3n_cellN X Y Z₁ Z₂ Z₃ Z₄).eval =
      whiskerRightIso (tensorIdLeft X.eval Y.eval (hva3n_w Z₁ Z₂ Z₃ Z₄).eval).symm (wS₁Tgt X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))).eval ≪≫
        compNat (assocNat (𝟙 X.eval) (𝟙 Y.eval) (hva3n_w Z₁ Z₂ Z₃ Z₄).eval)
          (compNat (whiskerNatLeft (𝟙 X.eval) (braidNat (𝟙 Y.eval) (hva3n_w Z₁ Z₂ Z₃ Z₄).eval))
            (compNat (assocInvNat (𝟙 X.eval) (hva3n_w Z₁ Z₂ Z₃ Z₄).eval (𝟙 Y.eval))
              (compNat (whiskerNatRight (braidNat (𝟙 X.eval) (hva3n_w Z₁ Z₂ Z₃ Z₄).eval) (𝟙 Y.eval))
                (assocNat (hva3n_w Z₁ Z₂ Z₃ Z₄).eval (𝟙 X.eval) (𝟙 Y.eval))))) ≪≫
        whiskerLeftIso (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))).eval (tensorIdRight (hva3n_w Z₁ Z₂ Z₃ Z₄).eval X.eval Y.eval) := by
  ext
  dsimp only [hva3n_cellN, hva3n_outer, hva3n_reassoc, hva3n_inner₁, hva3n_inner₂, hva3n_inner₃, hva3n_m₂, hva3n_m₄, Cell.eval,
    Word.eval, Obj.eval, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  simp only [compNat_hom, whiskerNatLeft_id_hom, whiskerNatRight_id_hom, tensorIsoL, tensorIsoR, tensorIdLeft, tensorIdRight, tlIso, trIso,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The post letter `(Z₁ ◁ a_{Z₂,Z₃,Z₄}) ▷ (X ⊗ Y)` of the statement. -/
private abbrev hva3n_y : Word ((Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄)).tensor (X.tensor Y)) ((Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))).tensor (X.tensor Y)) :=
  Word.whiskerR (Word.whiskerL Z₁ (Word.assoc Z₂ Z₃ Z₄)) (X.tensor Y)

/-- The unit of the whiskered adjoint equivalence `(Z₁ ◁ a•) ▷ (X ⊗ Y) ⊣ (Z₁ ◁ a) ▷ (X ⊗ Y)` as a formal cell: `𝟙 ⟶ y' ⊙ y`. -/
private def hva3n_cellU : Cell (Word.id ((Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))).tensor (X.tensor Y)))
    ((hva3n_y' X Y Z₁ Z₂ Z₃ Z₄).comp (hva3n_y X Y Z₁ Z₂ Z₃ Z₄)) :=
  Cell.trans (Cell.symm (Cell.whiskerRId (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))) (X.tensor Y)))
    (Cell.trans (Cell.whiskerR (Cell.symm (Cell.whiskerLId Z₁ (Z₂.tensor (Z₃.tensor Z₄)))) (X.tensor Y))
      (Cell.trans (Cell.whiskerR (Cell.whiskerL Z₁ (Cell.symm (Cell.assocCounit Z₂ Z₃ Z₄))) (X.tensor Y))
        (Cell.trans (Cell.whiskerR (Cell.symm (Cell.whiskerLComp Z₁ (Word.assocInv Z₂ Z₃ Z₄) (Word.assoc Z₂ Z₃ Z₄))) (X.tensor Y))
          (Cell.symm (Cell.whiskerRComp (Word.whiskerL Z₁ (Word.assocInv Z₂ Z₃ Z₄)) (Word.whiskerL Z₁ (Word.assoc Z₂ Z₃ Z₄)) (X.tensor Y))))))

/-- The bookkeeping from `b_{X⊗Y,Z}` to `x ⊙ b_{X⊗Y,Z'} ⊙ y`: the unit, then `braidNatR` backwards. -/
private abbrev hva3n_cell₁ : Cell (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))))
    ((hva3n_x X Y Z₁ Z₂ Z₃ Z₄).comp ((Word.braid (X.tensor Y) (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))).comp (hva3n_y X Y Z₁ Z₂ Z₃ Z₄))) :=
  Cell.trans (Cell.symm (Cell.compId (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))))))
    (Cell.trans (Cell.compL (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) (hva3n_cellU X Y Z₁ Z₂ Z₃ Z₄))
      (Cell.trans (Cell.symm (Cell.compAssoc (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄)
          (hva3n_y X Y Z₁ Z₂ Z₃ Z₄)))
        (Cell.trans (Cell.compR (Cell.symm (Cell.braidNatR (X.tensor Y) (hva3n_w Z₁ Z₂ Z₃ Z₄) rfl)) (hva3n_y X Y Z₁ Z₂ Z₃ Z₄))
          (Cell.compAssoc (hva3n_x X Y Z₁ Z₂ Z₃ Z₄) (Word.braid (X.tensor Y) (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))) (hva3n_y X Y Z₁ Z₂ Z₃ Z₄)))))

/-- The bookkeeping from `x ⊙ wS₁Tgt X Y Z' ⊙ y` to `wS₁Tgt X Y Z`: the carry cell, then the unit backwards. -/
private abbrev hva3n_cell₂ : Cell ((hva3n_x X Y Z₁ Z₂ Z₃ Z₄).comp ((wS₁Tgt X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))).comp (hva3n_y X Y Z₁ Z₂ Z₃ Z₄)))
    (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) :=
  Cell.trans (Cell.symm (Cell.compAssoc (hva3n_x X Y Z₁ Z₂ Z₃ Z₄) (wS₁Tgt X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))) (hva3n_y X Y Z₁ Z₂ Z₃ Z₄)))
    (Cell.trans (Cell.compR (hva3n_cellN X Y Z₁ Z₂ Z₃ Z₄) (hva3n_y X Y Z₁ Z₂ Z₃ Z₄))
      (Cell.trans (Cell.compAssoc (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) (hva3n_y' X Y Z₁ Z₂ Z₃ Z₄) (hva3n_y X Y Z₁ Z₂ Z₃ Z₄))
        (Cell.trans (Cell.compL (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) (Cell.symm (hva3n_cellU X Y Z₁ Z₂ Z₃ Z₄)))
          (Cell.compId (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))))))))

omit [Bicategory B] [SymmetricMonoidalBicategory B] in
private theorem hva3n_braids₁ :
    (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))).braids =
      ((hva3n_x X Y Z₁ Z₂ Z₃ Z₄).comp ((Word.braid (X.tensor Y) (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))).comp (hva3n_y X Y Z₁ Z₂ Z₃ Z₄))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

omit [Bicategory B] [SymmetricMonoidalBicategory B] in
private theorem hva3n_braids₂ :
    ((hva3n_x X Y Z₁ Z₂ Z₃ Z₄).comp ((wS₁Tgt X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))).comp (hva3n_y X Y Z₁ Z₂ Z₃ Z₄))).braids =
      (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end Cells

set_option linter.unusedSimpArgs false in
/-- The braid letter's naturality cell at `(U_X ⊗ U_Y, h)` is the one at `(U_{X⊗Y}, h)` between the unit constraints
(`braidNat_natural` at `ι_{X,Y}`; the `hva_S_braidNat_conj` of HexVarAssoc, restated). -/
private theorem hva3n_braidNat_conj {X Y Z Z' : B} (h : Z ⟶ Z') :
    braidNat (𝟙 (X ⊗ Y)) h =
      whiskerRightIso (tensorIdLeft X Y h).symm (braid (X ⊗ Y) Z') ≪≫ braidNat (𝟙 X ⊗ₘ 𝟙 Y) h ≪≫
        whiskerLeftIso (braid (X ⊗ Y) Z) (tensorIdRight h X Y) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  have e : (tensorIdLeft X Y h).hom ▷ braid (X ⊗ Y) Z' ≫ (braidNat (𝟙 (X ⊗ Y)) h).hom =
      (braidNat (𝟙 X ⊗ₘ 𝟙 Y) h).hom ≫ braid (X ⊗ Y) Z ◁ (tensorIdRight h X Y).hom :=
    braidNat_natural ((tensorFun B).mapId (X, Y)).hom (𝟙 h)
  rw [← e, inv_hom_whiskerRight_assoc]

/-- **The conjugation identity** (any bicategory; the `hva_R_conj_eq` of HexVarAssoc, restated): for a square
`N : x ⊙ bZ' ≅ bZ ⊙ y'`, a 2-cell `N'` and `R`, `R'` with the modification law `x ◁ R' ≫ N' = N ≫ R ▷ y'`, and
`u : 𝟙 ≅ y' ⊙ y`, the conjugate of `x ◁ R' ▷ y` by the unit and the two squares is `R`. -/
private theorem hva3n_conj_eq {C : Type u} [Bicategory.{w, v} C] {P P' Q Q' : C} {x : P ⟶ P'} {bZ' TZ' : P' ⟶ Q'}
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

variable (X Y Z₁ Z₂ Z₃ Z₄ : Obj B)

/-- The modification axiom of `hexSVar₁` at `(U_X, U_Y, w)`, `w = Z₁ ◁ a•_{Z₂,Z₃,Z₄}`, with the mover square at `U_{X⊗Y}` (the Cell
calculus' `braidNatR`) and the carry cell `hva3n_cellN` (`hexSVar₁_isModif`, letters conjugated by `ι_{X,Y}`). -/
private theorem hva3n_isModif :
    IsModif (braidNat (𝟙 (X.tensor Y).eval) (hva3n_w Z₁ Z₂ Z₃ Z₄).eval) (hva3n_cellN X Y Z₁ Z₂ Z₃ Z₄).eval
      (hexSVar₁W X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))).hom (hexSVar₁W X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))).hom := by
  refine IsModif.congr_sq (IsModif.conj_letters (hexSVar₁_isModif (𝟙 X.eval) (𝟙 Y.eval) (hva3n_w Z₁ Z₂ Z₃ Z₄).eval)
    (tensorIdLeft X.eval Y.eval (hva3n_w Z₁ Z₂ Z₃ Z₄).eval).symm (tensorIdRight (hva3n_w Z₁ Z₂ Z₃ Z₄).eval X.eval Y.eval)) ?_ ?_
  · exact (hva3n_braidNat_conj (hva3n_w Z₁ Z₂ Z₃ Z₄).eval).symm
  · exact (hva3n_cellN_eval X Y Z₁ Z₂ Z₃ Z₄).symm

/-- **The atom under the nested rebracketing of its third argument**: `Ŝ(X, Y, Z₁⊗(Z₂⊗(Z₃⊗Z₄)))` is `Ŝ(X, Y, Z₁⊗((Z₂⊗Z₃)⊗Z₄))` in the
context `x ◁ _ ▷ y`, framed by bookkeeping. -/
private theorem hva3n_atom :
    hexSVar₁W X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))) =
      rebr (Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))))
          ((hva3n_x X Y Z₁ Z₂ Z₃ Z₄).comp ((Word.braid (X.tensor Y) (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))).comp (hva3n_y X Y Z₁ Z₂ Z₃ Z₄)))
          (hva3n_braids₁ X Y Z₁ Z₂ Z₃ Z₄) ≪≫
        ctxIso (hva3n_x X Y Z₁ Z₂ Z₃ Z₄) (hexSVar₁W X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))) (hva3n_y X Y Z₁ Z₂ Z₃ Z₄) ≪≫
        rebr ((hva3n_x X Y Z₁ Z₂ Z₃ Z₄).comp ((wS₁Tgt X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))).comp (hva3n_y X Y Z₁ Z₂ Z₃ Z₄)))
          (wS₁Tgt X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) (hva3n_braids₂ X Y Z₁ Z₂ Z₃ Z₄) := by
  have hI := (hva3n_isModif X Y Z₁ Z₂ Z₃ Z₄).eq
  ext
  rw [Iso.trans_hom, Iso.trans_hom, rebr_eq_cell (hva3n_cell₁ X Y Z₁ Z₂ Z₃ Z₄), rebr_eq_cell (hva3n_cell₂ X Y Z₁ Z₂ Z₃ Z₄)]
  dsimp only [hva3n_cell₁, hva3n_cell₂, Cell.eval, Word.eval, Obj.eval, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso, ctxIso]
  exact (hva3n_conj_eq (braidNat (𝟙 (X.tensor Y).eval) (hva3n_w Z₁ Z₂ Z₃ Z₄).eval) hI (hva3n_cellU X Y Z₁ Z₂ Z₃ Z₄).eval).symm

end Atom


/-- **`hexSVar₁W` under a nested rebracketing of its third argument**: the HS split `⟦(X Y) ▷ Z⟧ → ⟦Y▷Z⟧ ⟦X▷Z⟧` with the block `Z` written
`Z₁ ⊗ (Z₂ ⊗ (Z₃ ⊗ Z₄))` equals the one with `Z₁ ⊗ ((Z₂ ⊗ Z₃) ⊗ Z₄)`, as `rebrConj` factors between the same outer words
(`(X ⊗ Y) ◁ (Z₁ ◁ a•_{Z₂,Z₃,Z₄})` before, `(Z₁ ◁ a_{Z₂,Z₃,Z₄}) ▷ (X ⊗ Y)` after). Naturality of the hexagon modification `S` in its third
argument along `𝟙 Z₁ ⊗ₘ assoc Z₂ Z₃ Z₄` (`hexSVar₁_isModif (𝟙 X) (𝟙 Y) (𝟙 Z₁ ⊗ₘ a•)`; `hexSVar₁W_assoc₃` with the nested letter). Source and
the E1 instance (`X₃`, `X₄`, `X₅`, `(X₆, X₇, X₈)`) in the module docstring. -/
theorem hexSVar₁W_assoc₃_nested (X Y Z₁ Z₂ Z₃ Z₄ : Obj B) {a b : Obj B}
    (pre : Word a ((X.tensor Y).tensor (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))))
    (post : Word ((Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄))).tensor (X.tensor Y)) b)
    {A C : Word a b}
    (h₁ : A.braids = (pre.comp ((Word.braid (X.tensor Y) (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))).comp post)).braids)
    (h₂ : (pre.comp ((wS₁Tgt X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))).comp post)).braids = C.braids)
    (h₁' : A.braids = ((pre.comp (Word.whiskerL (X.tensor Y) (Word.whiskerL Z₁ (Word.assocInv Z₂ Z₃ Z₄)))).comp
      ((Word.braid (X.tensor Y) (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))).comp
        ((Word.whiskerR (Word.whiskerL Z₁ (Word.assoc Z₂ Z₃ Z₄)) (X.tensor Y)).comp post))).braids)
    (h₂' : ((pre.comp (Word.whiskerL (X.tensor Y) (Word.whiskerL Z₁ (Word.assocInv Z₂ Z₃ Z₄)))).comp
      ((wS₁Tgt X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄))).comp
        ((Word.whiskerR (Word.whiskerL Z₁ (Word.assoc Z₂ Z₃ Z₄)) (X.tensor Y)).comp post))).braids = C.braids) :
    rebrConj A C (ctxIso pre (hexSVar₁W X Y (Z₁.tensor (Z₂.tensor (Z₃.tensor Z₄)))) post) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.whiskerL (X.tensor Y) (Word.whiskerL Z₁ (Word.assocInv Z₂ Z₃ Z₄))))
        (hexSVar₁W X Y (Z₁.tensor ((Z₂.tensor Z₃).tensor Z₄)))
        ((Word.whiskerR (Word.whiskerL Z₁ (Word.assoc Z₂ Z₃ Z₄)) (X.tensor Y)).comp post)) h₁' h₂' := by
  rw [hva3n_atom, ctxIso_trans, ctxIso_trans, ctxIso_rebr, ctxIso_rebr, rebrConj_congr_of_iso _ _ _ _ rfl,
    rebrConj_ctx_nest]

end BraidedMonoidalBicategory

end Cattrace
