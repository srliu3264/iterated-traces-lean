import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The unit core of the source pass up to its defect, abstractly: four pastings in an arbitrary bicategory

Four theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only (its two bicategory tactic modules), no monoidal structure
(proved by SHEAF G3 hand PX for G4, 2026-12-02). One letter per 1-cell and per 2-isomorphism; the facts of the braided monoidal
bicategory enter as hypotheses, in the forms of the landed statements and definitions. The four declarations stand in the namespace
`Cattrace.BraidedMonoidalBicategory`, beside their only application, `sourcePassCoreDefect_holds`
(`Cattrace.Bicategory.Monoidal.Weak.SourcePassUnitCoreDefect`). There `Z`, `T` are two 0-cells (the theorem's `R'`, `A`), `I` is the unit
0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors, `L•`, `R•` their
adjoint inverses, `ζ_W : b_{W,I} ⊙ L_W ≅ R_W` the unit cell `braidUnitZetaIso W`, `ζ•_W : R•_W ⊙ b_{W,I} ≅ L•_W` the cell `braidUnitInvZeta W`,
and the letters are (read off the cells that the application passes):

**1-cells.** `b = b_{Z,T}`; under `U_Z ⊗ −`: `zr = U_Z ⊗ R•_T`, `zb = U_Z ⊗ b_{T,I}`, `zl = U_Z ⊗ L_T`, `zl' = U_Z ⊗ L•_T`, `zR = U_Z ⊗ R_T`,
`zw = U_Z ⊗ (R•_T ⊙ b_{T,I})`; under `− ⊗ U_Z`: `rT' = R•_T ⊗ U_Z`, `bTI = b_{T,I} ⊗ U_Z`, `lT = L_T ⊗ U_Z`, `lT' = L•_T ⊗ U_Z`,
`qw = (R•_T ⊙ b_{T,I}) ⊗ U_Z`; the crossings `bZ = b_{Z,T⊗I}`, `bZ' = b_{Z,I⊗T}`; at the tensor: `Ri = R•_{Z⊗T}`, `R = R_{Z⊗T}`,
`a = a_{Z,T,I}`, `bI = b_{Z⊗T,I}`, `L = L_{Z⊗T}`, `Li = L•_{Z⊗T}`, `Ib = U_I ⊗ b_{Z,T}`, `ai = a•_{I,T,Z}`, `L2 = L_{T⊗Z}`, `L2i = L•_{T⊗Z}`; the
letters of the two hexagons `a₂' = a•_{Z,I,T}`, `d = b_{Z,I} ⊗ U_T`, `a₃ = a_{I,Z,T}`.

**2-isomorphisms.** `M1`, `B1`, `N`, `N'`, `Nw`: the pseudonaturality squares of the braiding (`braidNat`) at `(U_Z, R•_T)`,
`(U_Z, b_{T,I})`, `(U_Z, L_T)`, `(U_Z, L•_T)`, `(U_Z, R•_T ⊙ b_{T,I})`; `HR = hexRVar₁ Z I T`, `HS = hexSVar₁ Z T I`;
`m2 = runitInvTensor Z T`; `zs = ζ•_{Z⊗T}`, `ζ = ζ_{Z⊗T}`; `ℓ1 = trComp₂₁ (braidUnitInvZeta T) Z` (`ζ•_T ⊗ U_Z`),
`ℓ1z = tlComp₂₁ Z (braidUnitInvZeta T)` (`U_Z ⊗ ζ•_T`); `ℓ2 = lunitInvTensor T Z`; `ℓ3 = DualPair.lunitInvNat (braid Z T)` (the naturality
cell of `L•` at `b_{Z,T}`); `σ = tensorLeftIso₁₂ Z (braidUnitZetaIso T).symm` (the inverse of `U_Z ⊗ ζ_T`);
`τ = tlComp₁₂ Z (varSrcLast (lunitUnit T) (braidUnitZetaIso T))`; `ρ = rightTwoUnitor Z T`; `lam' = leftTwoUnitorAssocInv T Z`;
`lamn = lunitNat (braid Z T)`; `Δc = unitZetaCrossingDefect Z T` (a 2-automorphism of `b`); `εR` the counit of `R_{Z⊗T}`; `ηL`, `εL` the
unit and counit of `L_{Z⊗T}`; `ηL2`, `εL2` those of `L_{T⊗Z}`; `ηZ`, `εZ` the tensored unit and counit of `U_Z ⊗ R_T`; `ηZl`, `εzl` those of
`U_Z ⊗ L_T`; `ηlT` the tensored unit of `L_T ⊗ U_Z`; `cL = tensorLeftComp Z (runitInv T) (braid T I)`,
`cR = tensorRightComp (runitInv T) (braid T I) Z` the two tensorators; `wL = tensorLeftIso₁₁ Z (braidUnitInvZeta T)`,
`wR = tensorRightIso₁₁ (braidUnitInvZeta T) Z`.

* `sourcePass_R_side`: the five cells `ρ`, `σ`, `m2⁻¹`, `ℓ1z`, `εzl`, whiskered and composed in this order, are `εR` — 2-cells
  `Ri ⊙ R ⟹ 𝟙`. Hypotheses: the left triangle identities of `(ηZ, εZ)` and of `(ηZl, εzl)`; `m2⁻¹` written through `ηZ`, `ρ⁻¹`, `εR`
  (`hm2`); `ℓ1z` as `τ` followed by `εZ` (`hℓ1z`); `τ` as `ηZl` followed by `σ⁻¹` (`hτ`). Three interchanges, the two triangle
  identities, and `σ`, `ρ` cancelled against their inverses.
* `sourcePass_L_side`: `zs⁻¹`, then the three cells `ηlT`, `lam'`, `lamn` (together `Ib ⊙ ai ⟹ L ⊙ b ⊙ lT'`), then `ζ`, `εR`, `ℓ2`, `ℓ3⁻¹`,
  whiskered and composed in this order, are the identity of `Li ⊙ Ib ⊙ ai`. Hypotheses: the left triangle identities of `(ηL, εL)` and
  of `(ηL2, εL2)`; `zs⁻¹` written through `εR⁻¹`, `ζ⁻¹`, `ηL⁻¹` (`hzs`); `ℓ2` through `εL2⁻¹`, `lam'⁻¹`, `ηlT⁻¹` (`hℓ2`); `ℓ3⁻¹` through
  `εL⁻¹`, `lamn⁻¹`, `ηL2⁻¹` (`hℓ3`). Six interchanges, the two triangle identities (the first solved for the inverse of the unit, the
  second inverted), and six cancellations of a cell against its inverse.
* `sourcePass_squares`: `B1` behind `zr`, `M1` before `bTI`, `ℓ1` behind `b`, composed in this order, are `ℓ1z` before `bZ'` followed
  by `N'` — 2-cells `zr ⊙ zb ⊙ bZ' ⟹ b ⊙ lT'`. Hypotheses: `ℓ1` is `cR` followed by `wR` and `ℓ1z` is `cL` followed by `wL` (`hℓ1`,
  `hℓ1z`); the pasting of the squares `M1`, `B1` followed by `cR` is `cL` followed by `Nw` (`hmerge`: the square of the braiding at a
  composite, between the tensorators); `wL` followed by `N'` is `Nw` followed by `wR` (`hwin`: the 2-naturality of the braiding).
* `sourcePass_main`: the ten cells `zs⁻¹`, `HS`, `HR⁻¹`, `B1`, `m2⁻¹`, `M1`, `Δc⁻¹`, `ℓ1`, `ℓ2`, `ℓ3⁻¹`, whiskered and composed in this
  order, are the identity of `Li ⊙ Ib ⊙ ai`. In the application the first six are the inverse of the mirror route of the unit core
  of the source pass, the seventh is its defect cell and the last three are its lower route. Hypotheses: the conclusion of
  `sourcePass_squares` (`hpaste`); `N'` as the vertical mate of `N` along `εzl` and `ηlT` (`hN'`); `N⁻¹` behind `a ⊙ zb` as the eight
  cells `HR`, `lam'`, `lamn`, `HS⁻¹`, `ζ`, `Δc` behind `R`, `ρ`, `σ` (`hNi`: the definition of the defect, solved for the square); the
  conclusions of `sourcePass_R_side` (`hR`) and of `sourcePass_L_side` (`hL`). Six interchanges; `HR`, `HS` and `Δc` are cancelled
  against their inverses.

Each calc step rewrites by interchanges (`whisker_exchange`), by hypotheses and by cancellations of a cell against its inverse, and the
tactic `bicategory` proves the re-bracketings.

**Source.** No document states them; they are the bookkeeping of the proof of `sourcePassCoreDefect_holds`, separated from the monoidal
bicategory so that each step elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- The `R` side: `ρ`, `σ`, the inverse of `m2`, `ℓ1z` and the tensored counit of `L_T` are the counit of `R` at the tensor. -/
theorem sourcePass_R_side {P P₁ P₂ P₃ : C} {zr : P ⟶ P₁} {zb : P₁ ⟶ P₂} {zl : P₂ ⟶ P} {zl' : P ⟶ P₂} {zR : P₁ ⟶ P}
    {Ri : P ⟶ P₃} {R : P₃ ⟶ P} {a : P₃ ⟶ P₁}
    (m2 : zr ≅ Ri ≫ a) (ρ : R ≅ a ≫ zR) (σ : zR ≅ zb ≫ zl) (τ : zb ≅ zR ≫ zl') (ℓ1z : zr ≫ zb ≅ zl')
    (εR : Ri ≫ R ≅ 𝟙 P) (ηZ : 𝟙 P₁ ≅ zR ≫ zr) (εZ : zr ≫ zR ≅ 𝟙 P) (ηZl : 𝟙 P₂ ≅ zl ≫ zl') (εzl : zl' ≫ zl ≅ 𝟙 P)
    (triZ : ηZ.hom ▷ zR ≫ (α_ zR zr zR).hom ≫ zR ◁ εZ.hom = (λ_ zR).hom ≫ (ρ_ zR).inv)
    (triZl : ηZl.hom ▷ zl ≫ (α_ zl zl' zl).hom ≫ zl ◁ εzl.hom = (λ_ zl).hom ≫ (ρ_ zl).inv)
    (hm2 : m2.inv = 𝟙 _ ⊗≫ (Ri ≫ a) ◁ ηZ.hom ⊗≫ Ri ◁ ρ.inv ▷ zr ⊗≫ εR.hom ▷ zr ⊗≫ 𝟙 _)
    (hℓ1z : ℓ1z.hom = 𝟙 _ ⊗≫ zr ◁ τ.hom ⊗≫ εZ.hom ▷ zl' ⊗≫ 𝟙 _)
    (hτ : τ.hom = 𝟙 _ ⊗≫ zb ◁ ηZl.hom ⊗≫ σ.inv ▷ zl' ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ Ri ◁ ρ.hom ⊗≫ (Ri ≫ a) ◁ σ.hom ⊗≫ m2.inv ▷ (zb ≫ zl) ⊗≫ ℓ1z.hom ▷ zl ⊗≫ εzl.hom : Ri ≫ R ⟶ 𝟙 P) =
      εR.hom := by
  calc _ = 𝟙 _ ⊗≫ Ri ◁ ρ.hom ⊗≫ ((Ri ≫ a) ◁ σ.hom ≫ m2.inv ▷ (zb ≫ zl)) ⊗≫ ℓ1z.hom ▷ zl ⊗≫ εzl.hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ Ri ◁ ρ.hom ⊗≫ m2.inv ▷ zR ⊗≫ zr ◁ σ.hom ⊗≫ (zr ≫ zb) ◁ ηZl.hom ▷ zl ⊗≫
        ((𝟙 _ ⊗≫ zr ◁ σ.inv ⊗≫ εZ.hom : zr ≫ zb ≫ zl ⟶ 𝟙 P) ▷ (zl' ≫ zl) ≫ 𝟙 P ◁ εzl.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, hℓ1z, hτ]; bicategory
    _ = 𝟙 _ ⊗≫ Ri ◁ ρ.hom ⊗≫ m2.inv ▷ zR ⊗≫ zr ◁ σ.hom ⊗≫
        (zr ≫ zb) ◁ (ηZl.hom ▷ zl ≫ (α_ zl zl' zl).hom ≫ zl ◁ εzl.hom) ⊗≫ zr ◁ σ.inv ⊗≫ εZ.hom := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ Ri ◁ ρ.hom ⊗≫ m2.inv ▷ zR ⊗≫ zr ◁ (σ.hom ≫ σ.inv) ⊗≫ εZ.hom := by
        rw [triZl]; bicategory
    _ = 𝟙 _ ⊗≫ Ri ◁ ρ.hom ⊗≫ (Ri ≫ a) ◁ ηZ.hom ▷ zR ⊗≫
        ((𝟙 _ ⊗≫ Ri ◁ ρ.inv ⊗≫ εR.hom : Ri ≫ a ≫ zR ⟶ 𝟙 P) ▷ (zr ≫ zR) ≫ 𝟙 P ◁ εZ.hom) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, hm2]; bicategory
    _ = 𝟙 _ ⊗≫ Ri ◁ ρ.hom ⊗≫ (Ri ≫ a) ◁ (ηZ.hom ▷ zR ≫ (α_ zR zr zR).hom ≫ zR ◁ εZ.hom) ⊗≫ Ri ◁ ρ.inv ⊗≫ εR.hom := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ Ri ◁ (ρ.hom ≫ ρ.inv) ⊗≫ εR.hom := by
        rw [triZ]; bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

/-- The `L` side: `ζ•` at the tensor against `ζ`, and the leaf's `L`-cells against `ℓ2`, `ℓ3`, cancel. -/
theorem sourcePass_L_side {P Q P₃ P₄ P₅ Q₂ : C} {b : P ⟶ Q} {Ri : P ⟶ P₃} {R : P₃ ⟶ P} {bI : P₃ ⟶ P₄} {L : P₄ ⟶ P}
    {Li : P ⟶ P₄} {Ib : P₄ ⟶ P₅} {ai : P₅ ⟶ Q₂} {L2 : P₅ ⟶ Q} {L2i : Q ⟶ P₅} {lT : Q₂ ⟶ Q} {lT' : Q ⟶ Q₂}
    (zs : Ri ≫ bI ≅ Li) (ζ : bI ≫ L ≅ R) (ℓ2 : lT' ≅ L2i ≫ ai) (ℓ3 : Li ≫ Ib ≅ b ≫ L2i) (lam' : ai ≫ lT ≅ L2)
    (lamn : Ib ≫ L2 ≅ L ≫ b)
    (εR : Ri ≫ R ≅ 𝟙 P) (ηL : 𝟙 P₄ ≅ L ≫ Li) (εL : Li ≫ L ≅ 𝟙 P) (ηL2 : 𝟙 P₅ ≅ L2 ≫ L2i) (εL2 : L2i ≫ L2 ≅ 𝟙 Q)
    (ηlT : 𝟙 Q₂ ≅ lT ≫ lT')
    (triL : ηL.hom ▷ L ≫ (α_ L Li L).hom ≫ L ◁ εL.hom = (λ_ L).hom ≫ (ρ_ L).inv)
    (triL2 : ηL2.hom ▷ L2 ≫ (α_ L2 L2i L2).hom ≫ L2 ◁ εL2.hom = (λ_ L2).hom ≫ (ρ_ L2).inv)
    (hzs : zs.inv = 𝟙 _ ⊗≫ εR.inv ▷ Li ⊗≫ Ri ◁ ζ.inv ▷ Li ⊗≫ (Ri ≫ bI) ◁ ηL.inv ⊗≫ 𝟙 _)
    (hℓ2 : ℓ2.hom = 𝟙 _ ⊗≫ εL2.inv ▷ lT' ⊗≫ L2i ◁ lam'.inv ▷ lT' ⊗≫ (L2i ≫ ai) ◁ ηlT.inv ⊗≫ 𝟙 _)
    (hℓ3 : ℓ3.inv = 𝟙 _ ⊗≫ εL.inv ▷ (b ≫ L2i) ⊗≫ Li ◁ lamn.inv ▷ L2i ⊗≫ (Li ≫ Ib) ◁ ηL2.inv ⊗≫ 𝟙 _) :
    (𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫
        (Ri ≫ bI) ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
          Ib ≫ ai ⟶ L ≫ b ≫ lT') ⊗≫
        Ri ◁ ζ.hom ▷ (b ≫ lT') ⊗≫ εR.hom ▷ (b ≫ lT') ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ :
        Li ≫ Ib ≫ ai ⟶ Li ≫ Ib ≫ ai) = 𝟙 _ := by
  have hL' : ηL.inv ▷ L = (α_ L Li L).hom ≫ L ◁ εL.hom ≫ (ρ_ L).hom ≫ (λ_ L).inv := by
    rw [← cancel_epi (ηL.hom ▷ L), hom_inv_whiskerRight, reassoc_of% triL]
    simp
  have hL2' : L2 ◁ εL2.inv ≫ (α_ L2 L2i L2).inv ≫ ηL2.inv ▷ L2 = (ρ_ L2).hom ≫ (λ_ L2).inv := by
    have hI : whiskerRightIso ηL2 L2 ≪≫ α_ L2 L2i L2 ≪≫ whiskerLeftIso L2 εL2 = λ_ L2 ≪≫ (ρ_ L2).symm := by
      apply Iso.ext
      simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
      exact triL2
    have h := congrArg Iso.inv hI
    simpa only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] using h
  calc _ = 𝟙 _ ⊗≫ εR.inv ▷ (Li ≫ Ib ≫ ai) ⊗≫ Ri ◁ ζ.inv ▷ (Li ≫ Ib ≫ ai) ⊗≫
        (Ri ≫ bI) ◁ (ηL.inv ▷ (Ib ≫ ai) ≫
          𝟙 P₄ ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
            Ib ≫ ai ⟶ L ≫ b ≫ lT')) ⊗≫
        Ri ◁ ζ.hom ▷ (b ≫ lT') ⊗≫ εR.hom ▷ (b ≫ lT') ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [hzs]; bicategory
    _ = 𝟙 _ ⊗≫ εR.inv ▷ (Li ≫ Ib ≫ ai) ⊗≫ Ri ◁ ζ.inv ▷ (Li ≫ Ib ≫ ai) ⊗≫
        (Ri ≫ bI ≫ L ≫ Li) ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
          Ib ≫ ai ⟶ L ≫ b ≫ lT') ⊗≫
        (Ri ≫ bI) ◁ (ηL.inv ▷ L) ▷ (b ≫ lT') ⊗≫
        Ri ◁ ζ.hom ▷ (b ≫ lT') ⊗≫ εR.hom ▷ (b ≫ lT') ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ εR.inv ▷ (Li ≫ Ib ≫ ai) ⊗≫ Ri ◁ ζ.inv ▷ (Li ≫ Ib ≫ ai) ⊗≫
        Ri ◁ ((bI ≫ L) ◁ (𝟙 _ ⊗≫
              Li ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
                Ib ≫ ai ⟶ L ≫ b ≫ lT') ⊗≫
              εL.hom ▷ (b ≫ lT') ⊗≫ 𝟙 _ : Li ≫ Ib ≫ ai ⟶ b ≫ lT') ≫
          ζ.hom ▷ (b ≫ lT')) ⊗≫
        εR.hom ▷ (b ≫ lT') ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [hL']; bicategory
    _ = 𝟙 _ ⊗≫ εR.inv ▷ (Li ≫ Ib ≫ ai) ⊗≫ Ri ◁ (ζ.inv ≫ ζ.hom) ▷ (Li ≫ Ib ≫ ai) ⊗≫
        ((Ri ≫ R) ◁ (𝟙 _ ⊗≫
              Li ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
                Ib ≫ ai ⟶ L ≫ b ≫ lT') ⊗≫
              εL.hom ▷ (b ≫ lT') ⊗≫ 𝟙 _ : Li ≫ Ib ≫ ai ⟶ b ≫ lT') ≫
          εR.hom ▷ (b ≫ lT')) ⊗≫
        b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (εR.inv ≫ εR.hom) ▷ (Li ≫ Ib ≫ ai) ⊗≫
        Li ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
          Ib ≫ ai ⟶ L ≫ b ≫ lT') ⊗≫
        εL.hom ▷ (b ≫ lT') ⊗≫ (𝟙 P ◁ (b ◁ ℓ2.hom) ≫ εL.inv ▷ (b ≫ L2i ≫ ai)) ⊗≫
        Li ◁ lamn.inv ▷ (L2i ≫ ai) ⊗≫ (Li ≫ Ib) ◁ ηL2.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, whisker_exchange, hℓ3]; bicategory
    _ = 𝟙 _ ⊗≫
        Li ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
          Ib ≫ ai ⟶ L ≫ b ≫ lT') ⊗≫
        (εL.hom ≫ εL.inv) ▷ (b ≫ lT') ⊗≫ Li ◁ ((L ≫ b) ◁ ℓ2.hom ≫ lamn.inv ▷ (L2i ≫ ai)) ⊗≫
        (Li ≫ Ib) ◁ ηL2.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ Ib ≫ ai) ◁ ηlT.hom ⊗≫ (Li ≫ Ib) ◁ lam'.hom ▷ lT' ⊗≫ Li ◁ (lamn.hom ≫ lamn.inv) ▷ lT' ⊗≫
        (Li ≫ Ib ≫ L2) ◁ ℓ2.hom ⊗≫ (Li ≫ Ib) ◁ ηL2.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ Ib ≫ ai) ◁ ηlT.hom ⊗≫ (Li ≫ Ib) ◁ lam'.hom ▷ lT' ⊗≫ (Li ≫ Ib ≫ L2) ◁ εL2.inv ▷ lT' ⊗≫
        (Li ≫ Ib) ◁ ((L2 ≫ L2i) ◁ (𝟙 _ ⊗≫ lam'.inv ▷ lT' ⊗≫ ai ◁ ηlT.inv ⊗≫ 𝟙 _ : L2 ≫ lT' ⟶ ai) ≫
          ηL2.inv ▷ ai) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, hℓ2]; bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ Ib ≫ ai) ◁ ηlT.hom ⊗≫ (Li ≫ Ib) ◁ lam'.hom ▷ lT' ⊗≫
        (Li ≫ Ib) ◁ (L2 ◁ εL2.inv ≫ (α_ L2 L2i L2).inv ≫ ηL2.inv ▷ L2) ▷ lT' ⊗≫
        (Li ≫ Ib) ◁ (𝟙 _ ⊗≫ lam'.inv ▷ lT' ⊗≫ ai ◁ ηlT.inv ⊗≫ 𝟙 _ : L2 ≫ lT' ⟶ ai) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ Ib ≫ ai) ◁ ηlT.hom ⊗≫ (Li ≫ Ib) ◁ (lam'.hom ≫ lam'.inv) ▷ lT' ⊗≫
        (Li ≫ Ib ≫ ai) ◁ ηlT.inv ⊗≫ 𝟙 _ := by
        rw [hL2']; bicategory
    _ = 𝟙 _ ⊗≫ (Li ≫ Ib ≫ ai) ◁ (ηlT.hom ≫ ηlT.inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

/-- The two squares of the braiding against the first cell of the lower route: the squares at `R•_T` and at `b_{T,I}`, pasted, are the
square at `L•_T` between `Z ⊗ ζ•_T` and `ζ•_T ⊗ Z` — from the merge of the two squares along the tensorators (`hmerge`) and the
2-naturality of the braiding at `ζ•_T` (`hwin`). -/
theorem sourcePass_squares {P Q P₁ P₂ Q₁ Q₂ : C} {b : P ⟶ Q} {zr : P ⟶ P₁} {zb : P₁ ⟶ P₂} {zl' zw : P ⟶ P₂}
    {rT' : Q ⟶ Q₁} {bTI : Q₁ ⟶ Q₂} {lT' qw : Q ⟶ Q₂} {bZ : P₁ ⟶ Q₁} {bZ' : P₂ ⟶ Q₂}
    (M1 : zr ≫ bZ ≅ b ≫ rT') (B1 : zb ≫ bZ' ≅ bZ ≫ bTI) (Nw : zw ≫ bZ' ≅ b ≫ qw) (N' : zl' ≫ bZ' ≅ b ≫ lT')
    (cL : zr ≫ zb ≅ zw) (cR : rT' ≫ bTI ≅ qw) (wL : zw ≅ zl') (wR : qw ≅ lT')
    (ℓ1 : rT' ≫ bTI ≅ lT') (ℓ1z : zr ≫ zb ≅ zl')
    (hℓ1 : ℓ1.hom = cR.hom ≫ wR.hom) (hℓ1z : ℓ1z.hom = cL.hom ≫ wL.hom)
    (hmerge : ((α_ zr zb bZ').hom ≫ zr ◁ B1.hom ≫ (α_ zr bZ bTI).inv ≫ M1.hom ▷ bTI ≫ (α_ b rT' bTI).hom) ≫ b ◁ cR.hom =
      cL.hom ▷ bZ' ≫ Nw.hom)
    (hwin : 𝟙 (zw ≫ bZ') ⊗≫ wL.hom ▷ bZ' ⊗≫ N'.hom ⊗≫ 𝟙 (b ≫ lT') =
      𝟙 (zw ≫ bZ') ⊗≫ Nw.hom ⊗≫ b ◁ wR.hom ⊗≫ 𝟙 (b ≫ lT')) :
    (𝟙 _ ⊗≫ zr ◁ B1.hom ⊗≫ M1.hom ▷ bTI ⊗≫ b ◁ ℓ1.hom ⊗≫ 𝟙 _ : zr ≫ zb ≫ bZ' ⟶ b ≫ lT') =
      𝟙 _ ⊗≫ ℓ1z.hom ▷ bZ' ⊗≫ N'.hom ⊗≫ 𝟙 _ := by
  rw [hℓ1, hℓ1z]
  calc _ = 𝟙 _ ⊗≫ (((α_ zr zb bZ').hom ≫ zr ◁ B1.hom ≫ (α_ zr bZ bTI).inv ≫ M1.hom ▷ bTI ≫ (α_ b rT' bTI).hom) ≫
          b ◁ cR.hom) ⊗≫ b ◁ wR.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ cL.hom ▷ bZ' ⊗≫ (𝟙 (zw ≫ bZ') ⊗≫ Nw.hom ⊗≫ b ◁ wR.hom ⊗≫ 𝟙 (b ≫ lT')) ⊗≫ 𝟙 _ := by
        rw [hmerge]; bicategory
    _ = _ := by
        rw [← hwin]; bicategory

/-- **The pasting**: the inverse of the mirror route, the defect cell `Δc⁻¹` whiskered, and the lower route compose to the identity. -/
theorem sourcePass_main {P Q P₁ P₂ Q₁ Q₂ P₃ P₄ P₅ H₁ H₂ : C}
    {b : P ⟶ Q} {zr : P ⟶ P₁} {zb : P₁ ⟶ P₂} {zl : P₂ ⟶ P} {zl' : P ⟶ P₂} {zR : P₁ ⟶ P}
    {rT' : Q ⟶ Q₁} {bTI : Q₁ ⟶ Q₂} {lT : Q₂ ⟶ Q} {lT' : Q ⟶ Q₂} {bZ : P₁ ⟶ Q₁} {bZ' : P₂ ⟶ Q₂}
    {Ri : P ⟶ P₃} {R : P₃ ⟶ P} {a : P₃ ⟶ P₁} {bI : P₃ ⟶ P₄} {L : P₄ ⟶ P} {Li : P ⟶ P₄} {Ib : P₄ ⟶ P₅} {ai : P₅ ⟶ Q₂}
    {L2 : P₅ ⟶ Q} {L2i : Q ⟶ P₅} {a₂' : P₂ ⟶ H₁} {d : H₁ ⟶ H₂} {a₃ : H₂ ⟶ P₄}
    (M1 : zr ≫ bZ ≅ b ≫ rT') (B1 : zb ≫ bZ' ≅ bZ ≫ bTI) (N : zl ≫ b ≅ bZ' ≫ lT) (N' : zl' ≫ bZ' ≅ b ≫ lT')
    (m2 : zr ≅ Ri ≫ a) (HR : bZ' ≅ a₂' ≫ d ≫ a₃ ≫ Ib ≫ ai) (HS : bI ≅ a ≫ zb ≫ a₂' ≫ d ≫ a₃)
    (zs : Ri ≫ bI ≅ Li) (ℓ1 : rT' ≫ bTI ≅ lT') (ℓ1z : zr ≫ zb ≅ zl') (ℓ2 : lT' ≅ L2i ≫ ai) (ℓ3 : Li ≫ Ib ≅ b ≫ L2i)
    (σ : zR ≅ zb ≫ zl) (ρ : R ≅ a ≫ zR) (ζ : bI ≫ L ≅ R) (lamn : Ib ≫ L2 ≅ L ≫ b) (lam' : ai ≫ lT ≅ L2)
    (Δc : b ≅ b) (εR : Ri ≫ R ≅ 𝟙 P) (εzl : zl' ≫ zl ≅ 𝟙 P) (ηlT : 𝟙 Q₂ ≅ lT ≫ lT')
    (hpaste : (𝟙 _ ⊗≫ zr ◁ B1.hom ⊗≫ M1.hom ▷ bTI ⊗≫ b ◁ ℓ1.hom ⊗≫ 𝟙 _ : zr ≫ zb ≫ bZ' ⟶ b ≫ lT') =
      𝟙 _ ⊗≫ ℓ1z.hom ▷ bZ' ⊗≫ N'.hom ⊗≫ 𝟙 _)
    (hN' : N'.hom = 𝟙 _ ⊗≫ (zl' ≫ bZ') ◁ ηlT.hom ⊗≫ zl' ◁ N.inv ▷ lT' ⊗≫ εzl.hom ▷ (b ≫ lT') ⊗≫ 𝟙 _)
    (hNi : (a ≫ zb) ◁ N.inv = 𝟙 _ ⊗≫ (a ≫ zb) ◁ HR.hom ▷ lT ⊗≫ (a ≫ zb ≫ a₂' ≫ d ≫ a₃ ≫ Ib) ◁ lam'.hom ⊗≫
      (a ≫ zb ≫ a₂' ≫ d ≫ a₃) ◁ lamn.hom ⊗≫ HS.inv ▷ (L ≫ b) ⊗≫ ζ.hom ▷ b ⊗≫ R ◁ Δc.hom ⊗≫ ρ.hom ▷ b ⊗≫
      a ◁ σ.hom ▷ b ⊗≫ 𝟙 _)
    (hR : (𝟙 _ ⊗≫ Ri ◁ ρ.hom ⊗≫ (Ri ≫ a) ◁ σ.hom ⊗≫ m2.inv ▷ (zb ≫ zl) ⊗≫ ℓ1z.hom ▷ zl ⊗≫ εzl.hom : Ri ≫ R ⟶ 𝟙 P) =
      εR.hom)
    (hL : (𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫
        (Ri ≫ bI) ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
          Ib ≫ ai ⟶ L ≫ b ≫ lT') ⊗≫
        Ri ◁ ζ.hom ▷ (b ≫ lT') ⊗≫ εR.hom ▷ (b ≫ lT') ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ :
        Li ≫ Ib ≫ ai ⟶ Li ≫ Ib ≫ ai) = 𝟙 _) :
    (𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫ Ri ◁ HS.hom ▷ (Ib ≫ ai) ⊗≫ (Ri ≫ a ≫ zb) ◁ HR.inv ⊗≫ (Ri ≫ a) ◁ B1.hom ⊗≫
        m2.inv ▷ (bZ ≫ bTI) ⊗≫ M1.hom ▷ bTI ⊗≫ Δc.inv ▷ (rT' ≫ bTI) ⊗≫ b ◁ ℓ1.hom ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ :
        Li ≫ Ib ≫ ai ⟶ Li ≫ Ib ≫ ai) = 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫ Ri ◁ HS.hom ▷ (Ib ≫ ai) ⊗≫ (Ri ≫ a ≫ zb) ◁ HR.inv ⊗≫
        ((Ri ≫ a) ◁ B1.hom ≫ m2.inv ▷ (bZ ≫ bTI)) ⊗≫ M1.hom ▷ bTI ⊗≫ (Δc.inv ▷ (rT' ≫ bTI) ≫ b ◁ ℓ1.hom) ⊗≫
        b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫ Ri ◁ HS.hom ▷ (Ib ≫ ai) ⊗≫ (Ri ≫ a ≫ zb) ◁ HR.inv ⊗≫ m2.inv ▷ (zb ≫ bZ') ⊗≫
        (𝟙 _ ⊗≫ zr ◁ B1.hom ⊗≫ M1.hom ▷ bTI ⊗≫ b ◁ ℓ1.hom ⊗≫ 𝟙 _ : zr ≫ zb ≫ bZ' ⟶ b ≫ lT') ⊗≫
        Δc.inv ▷ lT' ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [whisker_exchange m2.inv B1.hom, ← whisker_exchange Δc.inv ℓ1.hom]; bicategory
    _ = 𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫ Ri ◁ HS.hom ▷ (Ib ≫ ai) ⊗≫ (Ri ≫ a ≫ zb) ◁ HR.inv ⊗≫
        ((𝟙 _ ⊗≫ m2.inv ▷ zb ⊗≫ ℓ1z.hom ⊗≫ 𝟙 _ : (Ri ≫ a) ≫ zb ⟶ zl') ▷ bZ' ≫
          zl' ◁ (𝟙 _ ⊗≫ bZ' ◁ ηlT.hom ⊗≫ N.inv ▷ lT' ⊗≫ 𝟙 _ : bZ' ⟶ zl ≫ b ≫ lT')) ⊗≫
        εzl.hom ▷ (b ≫ lT') ⊗≫ Δc.inv ▷ lT' ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [hpaste, hN']; bicategory
    _ = 𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫ Ri ◁ HS.hom ▷ (Ib ≫ ai) ⊗≫ (Ri ≫ a ≫ zb) ◁ HR.inv ⊗≫
        (Ri ≫ a ≫ zb ≫ bZ') ◁ ηlT.hom ⊗≫ Ri ◁ ((a ≫ zb) ◁ N.inv) ▷ lT' ⊗≫ m2.inv ▷ (zb ≫ zl ≫ b ≫ lT') ⊗≫
        ℓ1z.hom ▷ (zl ≫ b ≫ lT') ⊗≫ εzl.hom ▷ (b ≫ lT') ⊗≫ Δc.inv ▷ lT' ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫ Ri ◁ HS.hom ▷ (Ib ≫ ai) ⊗≫
        (Ri ≫ a ≫ zb) ◁ (HR.inv ▷ 𝟙 Q₂ ≫ bZ' ◁ ηlT.hom) ⊗≫ (Ri ≫ a ≫ zb) ◁ HR.hom ▷ (lT ≫ lT') ⊗≫
        (Ri ≫ a ≫ zb ≫ a₂' ≫ d ≫ a₃ ≫ Ib) ◁ lam'.hom ▷ lT' ⊗≫ (Ri ≫ a ≫ zb ≫ a₂' ≫ d ≫ a₃) ◁ lamn.hom ▷ lT' ⊗≫
        Ri ◁ HS.inv ▷ (L ≫ b ≫ lT') ⊗≫ Ri ◁ ζ.hom ▷ (b ≫ lT') ⊗≫ (Ri ≫ R) ◁ Δc.hom ▷ lT' ⊗≫
        Ri ◁ ρ.hom ▷ (b ≫ lT') ⊗≫ (Ri ≫ a) ◁ σ.hom ▷ (b ≫ lT') ⊗≫ m2.inv ▷ (zb ≫ zl ≫ b ≫ lT') ⊗≫
        ℓ1z.hom ▷ (zl ≫ b ≫ lT') ⊗≫ εzl.hom ▷ (b ≫ lT') ⊗≫ Δc.inv ▷ lT' ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [hNi]; bicategory
    _ = 𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫ Ri ◁ HS.hom ▷ (Ib ≫ ai) ⊗≫ (Ri ≫ a ≫ zb ≫ a₂' ≫ d ≫ a₃ ≫ Ib ≫ ai) ◁ ηlT.hom ⊗≫
        (Ri ≫ a ≫ zb) ◁ (HR.inv ≫ HR.hom) ▷ (lT ≫ lT') ⊗≫
        (Ri ≫ a ≫ zb ≫ a₂' ≫ d ≫ a₃ ≫ Ib) ◁ lam'.hom ▷ lT' ⊗≫ (Ri ≫ a ≫ zb ≫ a₂' ≫ d ≫ a₃) ◁ lamn.hom ▷ lT' ⊗≫
        Ri ◁ HS.inv ▷ (L ≫ b ≫ lT') ⊗≫ Ri ◁ ζ.hom ▷ (b ≫ lT') ⊗≫ (Ri ≫ R) ◁ Δc.hom ▷ lT' ⊗≫
        Ri ◁ ρ.hom ▷ (b ≫ lT') ⊗≫ (Ri ≫ a) ◁ σ.hom ▷ (b ≫ lT') ⊗≫ m2.inv ▷ (zb ≫ zl ≫ b ≫ lT') ⊗≫
        ℓ1z.hom ▷ (zl ≫ b ≫ lT') ⊗≫ εzl.hom ▷ (b ≫ lT') ⊗≫ Δc.inv ▷ lT' ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫
        Ri ◁ (HS.hom ▷ (Ib ≫ ai) ≫
          (a ≫ zb ≫ a₂' ≫ d ≫ a₃) ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
            Ib ≫ ai ⟶ L ≫ b ≫ lT')) ⊗≫
        Ri ◁ HS.inv ▷ (L ≫ b ≫ lT') ⊗≫ Ri ◁ ζ.hom ▷ (b ≫ lT') ⊗≫ (Ri ≫ R) ◁ Δc.hom ▷ lT' ⊗≫
        Ri ◁ ρ.hom ▷ (b ≫ lT') ⊗≫ (Ri ≫ a) ◁ σ.hom ▷ (b ≫ lT') ⊗≫ m2.inv ▷ (zb ≫ zl ≫ b ≫ lT') ⊗≫
        ℓ1z.hom ▷ (zl ≫ b ≫ lT') ⊗≫ εzl.hom ▷ (b ≫ lT') ⊗≫ Δc.inv ▷ lT' ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫
        (Ri ≫ bI) ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
          Ib ≫ ai ⟶ L ≫ b ≫ lT') ⊗≫
        Ri ◁ (HS.hom ≫ HS.inv) ▷ (L ≫ b ≫ lT') ⊗≫ Ri ◁ ζ.hom ▷ (b ≫ lT') ⊗≫
        ((Ri ≫ R) ◁ (Δc.hom ▷ lT') ≫
          (𝟙 _ ⊗≫ Ri ◁ ρ.hom ⊗≫ (Ri ≫ a) ◁ σ.hom ⊗≫ m2.inv ▷ (zb ≫ zl) ⊗≫ ℓ1z.hom ▷ zl ⊗≫ εzl.hom : Ri ≫ R ⟶ 𝟙 P) ▷
            (b ≫ lT')) ⊗≫
        Δc.inv ▷ lT' ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫
        (Ri ≫ bI) ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
          Ib ≫ ai ⟶ L ≫ b ≫ lT') ⊗≫
        Ri ◁ ζ.hom ▷ (b ≫ lT') ⊗≫ εR.hom ▷ (b ≫ lT') ⊗≫ (Δc.hom ≫ Δc.inv) ▷ lT' ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, hR, whisker_exchange]; bicategory
    _ = (𝟙 _ ⊗≫ zs.inv ▷ (Ib ≫ ai) ⊗≫
        (Ri ≫ bI) ◁ (𝟙 _ ⊗≫ (Ib ≫ ai) ◁ ηlT.hom ⊗≫ Ib ◁ lam'.hom ▷ lT' ⊗≫ lamn.hom ▷ lT' ⊗≫ 𝟙 _ :
          Ib ≫ ai ⟶ L ≫ b ≫ lT') ⊗≫
        Ri ◁ ζ.hom ▷ (b ≫ lT') ⊗≫ εR.hom ▷ (b ≫ lT') ⊗≫ b ◁ ℓ2.hom ⊗≫ ℓ3.inv ▷ ai ⊗≫ 𝟙 _ :
        Li ≫ Ib ≫ ai ⟶ Li ≫ Ib ≫ ai) := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := hL

end BraidedMonoidalBicategory

end Cattrace
