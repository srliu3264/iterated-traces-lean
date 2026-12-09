import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The bridge to the unit-syllepsis product, abstractly: seventeen cells compose to one syllepsis

Five theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G1 hand JP for G4,
2026-12-02; the text is generated, by G1's script `lean/.sandbox/G1/direct_plans/JP/itemG/gen/gen_bridge.py`). One letter per 1-cell and
per 2-isomorphism; the facts of the monoidal bicategory enter as hypotheses, in their landed forms. The only application is
`unitSyllepsisProduct_of_hexProduct` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridge`). There `I` is the unit 0-cell, `U_W`
the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L`, `R` the unitors, `ν` the syllepsis, and the
letters are (read off the types of the cells that the application passes):

`p = U_I ⊗ b_{X,Z}`, `q = b_{I,Z⊗X}`, `q' = b_{Z⊗X,I}`, `l = L_{Z⊗X}`, `r = b_{Z,X}`, `rr = R_{Z⊗X}`, `a1 = a_{Z,X,I}`, `zb = U_Z ⊗ b_{X,I}`,
`zl = U_Z ⊗ L_X`, `zr = U_Z ⊗ R_X`, `t1 = a•_{Z,I,X}`, `t2 = b_{Z,I} ⊗ U_X`, `t3 = a_{I,Z,X}`, `ib = U_I ⊗ b_{Z,X}`, `ai = a•_{I,X,Z}`,
`lz = L_X ⊗ U_Z`, `k = b_{Z,I⊗X}`, `lxz = L_{X⊗Z}`, `qq = b_{I,X⊗Z}`, `pi = b_{X,Z} ⊗ U_I`, `rxz = R_{X⊗Z}`, `bxz = b_{X,Z}`, `c = b_{I,X} ⊗ U_Z`,
`d = R_X ⊗ U_Z`, `s1 = a_{X,I,Z}`, `s2 = U_X ⊗ b_{I,Z}`, `s3 = a•_{X,Z,I}`, `kk = b_{X⊗I,Z}`, `kb = b_{I⊗X,Z}`, `zbb = U_Z ⊗ b_{I,X}`;

`S1`, `R2`, `R1`, `S2` the four hexagons with a unit slot (`hexSVar₁ Z X I`, `hexRVar₁ Z I X`, `hexRVar₁ I X Z`, `hexSVar₁ X I Z`), `n7`,
`nH`, `nJ`, `nL`, `fc` pseudonaturality squares of the braiding, `rn`, `lN`, `lN'` those of the unitors, `rho`, `lam` the 2-unitors,
`uz = u_X ⊗ U_Z`, `zu = U_Z ⊗ u_X`, `zζ = U_Z ⊗ ζ_X`, `zν = U_Z ⊗ ν_{I,X}`, `iν = U_I ⊗ ν_{X,Z}`, `ν1 = ν_{I,Z⊗X}`, `ν2 = ν_{I⊗X,Z}`, `ν3 = ν_{X,Z}`.

* `middle_abs` (K1), `strand_abs` (K2), `face_abs` (K3), `lambda_abs` (K4): four local lemmas — cancellations of a pair around a
  block (K1, K4), and the replacement of two cells by the hypotheses `hB4` (K2) and `hB3`, `hB5` (K3).
* `bridge_abs`: the seventeen cells of the left side of the consumer form of the product (`UnitSyllepsisProduct X Z`, unfolded), in
  order, compose to `ν1` behind `p`, given as hypotheses the facts (B3) `hB3`, (B4) `hB4`, (B5) `hB5`
  (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProductBridgeParts`), (B8) `hB8` (`Cattrace.Bicategory.Monoidal.Weak.LunitNatCounit`)
  and the hexagon side (HEX) `hHEX` (`UnitSyllepsisHexProduct X Z`, unfolded). Nine steps: (K1); (K3); the block of the cells 5, 6 past the
  block of the cells 8, 10, 13, `fc` (interchange); (K2); cell 1 behind the cells 2, 3 (interchange); (HEX); `ν1` before the cells 2, 3
  (interchange); (K4); (B8).

Every step replaces a slice of a chain by ONE fact under `congrArg`, and the tactic `bicategory` proves the two re-bracketings.

**Source.** No document states it; it is the bookkeeping of the bridge, separated from the monoidal bicategory so that each step
elaborates on letters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.UnitSyllepsisProductBridgeAbstract

variable {C : Type u} [Bicategory.{w, v} C] {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 : C}
variable
  {p : o1 ⟶ o2}
  {q : o2 ⟶ o3}
  {q' : o3 ⟶ o2}
  {l : o2 ⟶ o4}
  {r : o4 ⟶ o5}
  {rr : o3 ⟶ o4}
  {a1 : o3 ⟶ o6}
  {zb : o6 ⟶ o7}
  {zl : o7 ⟶ o4}
  {zr : o6 ⟶ o4}
  {t1 : o7 ⟶ o8}
  {t2 : o8 ⟶ o9}
  {t3 : o9 ⟶ o2}
  {ib : o2 ⟶ o1}
  {ai : o1 ⟶ o10}
  {lz : o10 ⟶ o5}
  {k : o7 ⟶ o10}
  {lxz : o1 ⟶ o5}
  {qq : o1 ⟶ o11}
  {pi : o11 ⟶ o3}
  {rxz : o11 ⟶ o5}
  {bxz : o5 ⟶ o4}
  {c : o10 ⟶ o12}
  {d : o12 ⟶ o5}
  {s1 : o12 ⟶ o13}
  {s2 : o13 ⟶ o14}
  {s3 : o14 ⟶ o11}
  {kk : o12 ⟶ o6}
  {kb : o10 ⟶ o7}
  {zbb : o7 ⟶ o6}

/-- (K1) The middle: the pair `rho⁻¹ … rho` and the pair `rn … rn⁻¹` around `n7`, `R1` cancel (two interchanges, two cancellations). -/
theorem middle_abs
    (R1 : qq ≅ ai ≫ c ≫ s1 ≫ s2 ≫ s3)
    (n7 : p ≫ q ≅ qq ≫ pi)
    (rn : pi ≫ rr ≅ rxz ≫ bxz)
    (rho : rr ≅ a1 ≫ zr) :
    𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ (p ≫ q) ◁ rho.inv ⊗≫ n7.hom ▷ rr ⊗≫ qq ◁ rn.hom ⊗≫ R1.hom ▷ (rxz ≫ bxz) ⊗≫
        (ai ≫ c ≫ s1 ≫ s2 ≫ s3) ◁ rn.inv ⊗≫ (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ rho.hom ⊗≫
        𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr) =
      𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ n7.hom ▷ (a1 ≫ zr) ⊗≫ R1.hom ▷ (pi ≫ a1 ≫ zr) ⊗≫
        𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr) := by
  calc 𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ (p ≫ q) ◁ rho.inv ⊗≫ n7.hom ▷ rr ⊗≫ qq ◁ rn.hom ⊗≫ R1.hom ▷ (rxz ≫ bxz) ⊗≫
        (ai ≫ c ≫ s1 ≫ s2 ≫ s3) ◁ rn.inv ⊗≫ (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ rho.hom ⊗≫
        𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr)
      = 𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ (p ≫ q) ◁ rho.inv ⊗≫ n7.hom ▷ rr ⊗≫ R1.hom ▷ (pi ≫ rr) ⊗≫
        (ai ≫ c ≫ s1 ≫ s2 ≫ s3) ◁ rn.hom ⊗≫ (ai ≫ c ≫ s1 ≫ s2 ≫ s3) ◁ rn.inv ⊗≫
        (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ rho.hom ⊗≫ 𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ (p ≫ q) ◁ rho.inv ⊗≫ n7.hom ▷ rr ⊗≫ θ ⊗≫ (ai ≫ c ≫ s1 ≫ s2 ≫ s3) ◁ rn.inv ⊗≫
            (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ rho.hom ⊗≫ 𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr)) (whisker_exchange R1.hom rn.hom)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ (p ≫ q) ◁ rho.inv ⊗≫ n7.hom ▷ rr ⊗≫ R1.hom ▷ (pi ≫ rr) ⊗≫
        (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ rho.hom ⊗≫ 𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ (p ≫ q) ◁ rho.inv ⊗≫ n7.hom ▷ rr ⊗≫ R1.hom ▷ (pi ≫ rr) ⊗≫
            (ai ≫ c ≫ s1 ≫ s2 ≫ s3) ◁ θ ⊗≫ (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ rho.hom ⊗≫
            𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr)) (Iso.hom_inv_id rn)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ n7.hom ▷ (a1 ≫ zr) ⊗≫ R1.hom ▷ (pi ≫ a1 ≫ zr) ⊗≫
        (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ rho.inv ⊗≫ (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ rho.hom ⊗≫
        𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ θ ⊗≫ (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ rho.hom ⊗≫
            𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr)) (whisker_exchange (n7.hom ≫ R1.hom ▷ pi) rho.inv)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ n7.hom ▷ (a1 ≫ zr) ⊗≫ R1.hom ▷ (pi ≫ a1 ≫ zr) ⊗≫
        𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ q ≫ a1 ≫ zr) ⊗≫ n7.hom ▷ (a1 ≫ zr) ⊗≫ R1.hom ▷ (pi ≫ a1 ≫ zr) ⊗≫
            (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ θ ⊗≫ 𝟙 (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1 ≫ zr)) (Iso.inv_hom_id rho)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory

/-- (K2) The strand: by (B4) the cells `zζ`, `zu` are `zν`; it passes `nH⁻¹`, which then cancels `nH` (one interchange, one cancellation). -/
theorem strand_abs
    (nH : zl ≫ r ≅ k ≫ lz)
    (zu : zbb ≫ zr ≅ zl)
    (zζ : zb ≫ zl ≅ zr)
    (zν : zbb ≫ zb ≅ 𝟙 o7)
    (hB4 : (α_ zbb zb zl).hom ≫ zbb ◁ zζ.hom ≫ zu.hom = zν.hom ▷ zl ≫ (λ_ zl).hom) :
    𝟙 (zbb ≫ zb ≫ k ≫ lz) ⊗≫ (zbb ≫ zb) ◁ nH.inv ⊗≫ zbb ◁ (zζ.hom ▷ r) ⊗≫ zu.hom ▷ r ⊗≫ nH.hom ⊗≫ 𝟙 (k ≫ lz) =
      𝟙 (zbb ≫ zb ≫ k ≫ lz) ⊗≫ zν.hom ▷ (k ≫ lz) ⊗≫ 𝟙 (k ≫ lz) := by
  calc 𝟙 (zbb ≫ zb ≫ k ≫ lz) ⊗≫ (zbb ≫ zb) ◁ nH.inv ⊗≫ zbb ◁ (zζ.hom ▷ r) ⊗≫ zu.hom ▷ r ⊗≫ nH.hom ⊗≫ 𝟙 (k ≫ lz)
      = 𝟙 (zbb ≫ zb ≫ k ≫ lz) ⊗≫ (zbb ≫ zb) ◁ nH.inv ⊗≫ zν.hom ▷ (zl ≫ r) ⊗≫ nH.hom ⊗≫ 𝟙 (k ≫ lz) := by
        have key := congrArg (fun θ =>
            𝟙 (zbb ≫ zb ≫ k ≫ lz) ⊗≫ (zbb ≫ zb) ◁ nH.inv ⊗≫ θ ▷ r ⊗≫ nH.hom ⊗≫ 𝟙 (k ≫ lz)) (hB4)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (zbb ≫ zb ≫ k ≫ lz) ⊗≫ zν.hom ▷ (k ≫ lz) ⊗≫ nH.inv ⊗≫ nH.hom ⊗≫ 𝟙 (k ≫ lz) := by
        have key := congrArg (fun θ =>
            𝟙 (zbb ≫ zb ≫ k ≫ lz) ⊗≫ θ ⊗≫ nH.hom ⊗≫ 𝟙 (k ≫ lz)) (whisker_exchange zν.hom nH.inv)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (zbb ≫ zb ≫ k ≫ lz) ⊗≫ zν.hom ▷ (k ≫ lz) ⊗≫ 𝟙 (k ≫ lz) := by
        have key := congrArg (fun θ =>
            𝟙 (zbb ≫ zb ≫ k ≫ lz) ⊗≫ zν.hom ▷ (k ≫ lz) ⊗≫ θ ⊗≫ 𝟙 (k ≫ lz)) (Iso.inv_hom_id nH)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory

/-- (K3) The face: by (B3) the cells `nJ⁻¹`, `uz` are `fc`, `zu`, `nL⁻¹`, and by (B5) `nL⁻¹` is `nH`, `ν2`, `ν3⁻¹` (no interchange). -/
theorem face_abs
    (nH : zl ≫ r ≅ k ≫ lz)
    (nJ : d ≫ bxz ≅ kk ≫ zr)
    (nL : lz ≫ bxz ≅ kb ≫ zl)
    (fc : c ≫ kk ≅ kb ≫ zbb)
    (uz : c ≫ d ≅ lz)
    (zu : zbb ≫ zr ≅ zl)
    (ν2 : kb ≫ k ≅ 𝟙 o10)
    (ν3 : bxz ≫ r ≅ 𝟙 o5)
    (hB3 : nL = whiskerRightIso uz.symm bxz ≪≫ (α_ c d bxz ≪≫ whiskerLeftIso c nJ ≪≫ (α_ c kk zr).symm ≪≫
        whiskerRightIso fc zr ≪≫ α_ kb zbb zr) ≪≫ whiskerLeftIso kb zu)
    (hB5 : (α_ kb k lz).hom ≫ kb ◁ nH.inv ≫ (α_ kb zl r).inv ≫ nL.inv ▷ r ≫ (α_ lz bxz r).hom =
        ν2.hom ▷ lz ≫ (λ_ lz).hom ≫ (ρ_ lz).inv ≫ lz ◁ ν3.inv) :
    𝟙 (c ≫ kk ≫ zr ≫ r) ⊗≫ c ◁ (nJ.inv ▷ r) ⊗≫ uz.hom ▷ (bxz ≫ r) ⊗≫ 𝟙 (lz ≫ bxz ≫ r) =
      𝟙 (c ≫ kk ≫ zr ≫ r) ⊗≫ fc.hom ▷ (zr ≫ r) ⊗≫ kb ◁ (zu.hom ▷ r) ⊗≫ kb ◁ nH.hom ⊗≫ ν2.hom ▷ lz ⊗≫ lz ◁ ν3.inv ⊗≫
        𝟙 (lz ≫ bxz ≫ r) := by
  have e3 : c ◁ nJ.inv ≫ (α_ c d bxz).inv ≫ uz.hom ▷ bxz =
      (α_ c kk zr).inv ≫ fc.hom ▷ zr ≫ (α_ kb zbb zr).hom ≫ kb ◁ zu.hom ≫ nL.inv := by
    rw [hB3]
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  have e5 : nL.inv ▷ r =
      (α_ kb zl r).hom ≫ kb ◁ nH.hom ≫ (α_ kb k lz).inv ≫
        (ν2.hom ▷ lz ≫ (λ_ lz).hom ≫ (ρ_ lz).inv ≫ lz ◁ ν3.inv) ≫ (α_ lz bxz r).inv := by
    rw [← hB5]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  calc 𝟙 (c ≫ kk ≫ zr ≫ r) ⊗≫ c ◁ (nJ.inv ▷ r) ⊗≫ uz.hom ▷ (bxz ≫ r) ⊗≫ 𝟙 (lz ≫ bxz ≫ r)
      = 𝟙 (c ≫ kk ≫ zr ≫ r) ⊗≫ fc.hom ▷ (zr ≫ r) ⊗≫ kb ◁ (zu.hom ▷ r) ⊗≫ nL.inv ▷ r ⊗≫ 𝟙 (lz ≫ bxz ≫ r) := by
        have key := congrArg (fun θ =>
            𝟙 (c ≫ kk ≫ zr ≫ r) ⊗≫ θ ▷ r ⊗≫ 𝟙 (lz ≫ bxz ≫ r)) (e3)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (c ≫ kk ≫ zr ≫ r) ⊗≫ fc.hom ▷ (zr ≫ r) ⊗≫ kb ◁ (zu.hom ▷ r) ⊗≫ kb ◁ nH.hom ⊗≫ ν2.hom ▷ lz ⊗≫ lz ◁ ν3.inv ⊗≫
        𝟙 (lz ≫ bxz ≫ r) := by
        have key := congrArg (fun θ =>
            𝟙 (c ≫ kk ≫ zr ≫ r) ⊗≫ fc.hom ▷ (zr ≫ r) ⊗≫ kb ◁ (zu.hom ▷ r) ⊗≫ θ ⊗≫ 𝟙 (lz ≫ bxz ≫ r)) (e5)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory

/-- (K4) The pair `lam⁻¹ … lam` around `iν`, `ν3⁻¹` cancels (two interchanges, one cancellation). -/
theorem lambda_abs
    (lam : ai ≫ lz ≅ lxz)
    (ν3 : bxz ≫ r ≅ 𝟙 o5)
    (iν : p ≫ ib ≅ 𝟙 o1) :
    𝟙 (p ≫ ib ≫ lxz) ⊗≫ (p ≫ ib) ◁ lam.inv ⊗≫ iν.hom ▷ (ai ≫ lz) ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫
        𝟙 (lxz ≫ bxz ≫ r) =
      𝟙 (p ≫ ib ≫ lxz) ⊗≫ iν.hom ▷ lxz ⊗≫ lxz ◁ ν3.inv ⊗≫ 𝟙 (lxz ≫ bxz ≫ r) := by
  calc 𝟙 (p ≫ ib ≫ lxz) ⊗≫ (p ≫ ib) ◁ lam.inv ⊗≫ iν.hom ▷ (ai ≫ lz) ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫
        𝟙 (lxz ≫ bxz ≫ r)
      = 𝟙 (p ≫ ib ≫ lxz) ⊗≫ iν.hom ▷ lxz ⊗≫ lam.inv ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ 𝟙 (lxz ≫ bxz ≫ r) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ib ≫ lxz) ⊗≫ θ ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ 𝟙 (lxz ≫ bxz ≫ r)) (whisker_exchange iν.hom lam.inv)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ ib ≫ lxz) ⊗≫ iν.hom ▷ lxz ⊗≫ lam.inv ⊗≫ lam.hom ⊗≫ lxz ◁ ν3.inv ⊗≫ 𝟙 (lxz ≫ bxz ≫ r) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ib ≫ lxz) ⊗≫ iν.hom ▷ lxz ⊗≫ lam.inv ⊗≫ θ ⊗≫ 𝟙 (lxz ≫ bxz ≫ r)) (whisker_exchange lam.hom ν3.inv)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ ib ≫ lxz) ⊗≫ iν.hom ▷ lxz ⊗≫ lxz ◁ ν3.inv ⊗≫ 𝟙 (lxz ≫ bxz ≫ r) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ib ≫ lxz) ⊗≫ iν.hom ▷ lxz ⊗≫ θ ⊗≫ lxz ◁ ν3.inv ⊗≫ 𝟙 (lxz ≫ bxz ≫ r)) (Iso.inv_hom_id lam)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory

/-- **The bridge, abstractly**: the seventeen cells of the consumer's left side compose to `ν1` behind `p`, given (B3), (B4), (B5), (B8) and (HEX) in the letters of the module docstring. -/
theorem bridge_abs
    (S1 : q' ≅ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3)
    (R2 : k ≅ t1 ≫ t2 ≫ t3 ≫ ib ≫ ai)
    (R1 : qq ≅ ai ≫ c ≫ s1 ≫ s2 ≫ s3)
    (S2 : kk ≅ s1 ≫ s2 ≫ s3 ≫ pi ≫ a1)
    (n7 : p ≫ q ≅ qq ≫ pi)
    (rn : pi ≫ rr ≅ rxz ≫ bxz)
    (lN : p ≫ l ≅ lxz ≫ bxz)
    (lN' : ib ≫ lxz ≅ l ≫ r)
    (nH : zl ≫ r ≅ k ≫ lz)
    (nJ : d ≫ bxz ≅ kk ≫ zr)
    (nL : lz ≫ bxz ≅ kb ≫ zl)
    (fc : c ≫ kk ≅ kb ≫ zbb)
    (rho : rr ≅ a1 ≫ zr)
    (lam : ai ≫ lz ≅ lxz)
    (uz : c ≫ d ≅ lz)
    (zu : zbb ≫ zr ≅ zl)
    (zζ : zb ≫ zl ≅ zr)
    (zν : zbb ≫ zb ≅ 𝟙 o7)
    (ν1 : q ≫ q' ≅ 𝟙 o2)
    (ν2 : kb ≫ k ≅ 𝟙 o10)
    (ν3 : bxz ≫ r ≅ 𝟙 o5)
    (iν : p ≫ ib ≅ 𝟙 o1)
    (hB3 : nL = whiskerRightIso uz.symm bxz ≪≫ (α_ c d bxz ≪≫ whiskerLeftIso c nJ ≪≫ (α_ c kk zr).symm ≪≫
        whiskerRightIso fc zr ≪≫ α_ kb zbb zr) ≪≫ whiskerLeftIso kb zu)
    (hB4 : (α_ zbb zb zl).hom ≫ zbb ◁ zζ.hom ≫ zu.hom = zν.hom ▷ zl ≫ (λ_ zl).hom)
    (hB5 : (α_ kb k lz).hom ≫ kb ◁ nH.inv ≫ (α_ kb zl r).inv ≫ nL.inv ▷ r ≫ (α_ lz bxz r).hom =
        ν2.hom ▷ lz ≫ (λ_ lz).hom ≫ (ρ_ lz).inv ≫ lz ◁ ν3.inv)
    (hB8 : p ◁ lN'.inv ≫ (α_ p ib lxz).inv ≫ iν.hom ▷ lxz ≫ (λ_ lxz).hom ≫ (ρ_ lxz).inv ≫ lxz ◁ ν3.inv ≫
        (α_ lxz bxz r).inv ≫ lN.inv ▷ r ≫ (α_ p l r).hom = 𝟙 (p ≫ (l ≫ r)))
    (hHEX : 𝟙 (p ≫ ((q ≫ q') ≫ (ib ≫ ai))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (ib ≫ ai)) ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ R2.inv ⊗≫
        n7.hom ▷ (a1 ≫ zb ≫ k) ⊗≫ R1.hom ▷ (pi ≫ a1 ≫ zb ≫ k) ⊗≫ (ai ≫ c) ◁ (S2.inv ▷ (zb ≫ k)) ⊗≫
        ai ◁ (fc.hom ▷ (zb ≫ k)) ⊗≫ (ai ≫ kb) ◁ (zν.hom ▷ k) ⊗≫ ai ◁ ν2.hom ⊗≫ 𝟙 (ai) =
      𝟙 (p ≫ ((q ≫ q') ≫ (ib ≫ ai))) ⊗≫ p ◁ (ν1.hom ▷ (ib ≫ ai)) ⊗≫ iν.hom ▷ ai ⊗≫ 𝟙 (ai)) :
    𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (l ≫ r)) ⊗≫ (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3) ◁ lN'.inv ⊗≫
        (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3 ≫ ib) ◁ lam.inv ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫
        (p ≫ q ≫ a1 ≫ zb) ◁ nH.inv ⊗≫ (p ≫ q ≫ a1) ◁ (zζ.hom ▷ r) ⊗≫ (p ≫ q) ◁ (rho.inv ▷ r) ⊗≫ n7.hom ▷ (rr ≫ r) ⊗≫
        qq ◁ (rn.hom ▷ r) ⊗≫ R1.hom ▷ (rxz ≫ bxz ≫ r) ⊗≫ (ai ≫ c ≫ s1 ≫ s2 ≫ s3) ◁ (rn.inv ▷ r) ⊗≫
        (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ (rho.hom ▷ r) ⊗≫ (ai ≫ c) ◁ (S2.inv ▷ (zr ≫ r)) ⊗≫ (ai ≫ c) ◁ (nJ.inv ▷ r) ⊗≫
        ai ◁ (uz.hom ▷ (bxz ≫ r)) ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r)) =
      𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ p ◁ (ν1.hom ▷ (l ≫ r)) ⊗≫ 𝟙 (p ≫ (l ≫ r)) := by
  calc 𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (l ≫ r)) ⊗≫ (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3) ◁ lN'.inv ⊗≫
        (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3 ≫ ib) ◁ lam.inv ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫
        (p ≫ q ≫ a1 ≫ zb) ◁ nH.inv ⊗≫ (p ≫ q ≫ a1) ◁ (zζ.hom ▷ r) ⊗≫ (p ≫ q) ◁ (rho.inv ▷ r) ⊗≫ n7.hom ▷ (rr ≫ r) ⊗≫
        qq ◁ (rn.hom ▷ r) ⊗≫ R1.hom ▷ (rxz ≫ bxz ≫ r) ⊗≫ (ai ≫ c ≫ s1 ≫ s2 ≫ s3) ◁ (rn.inv ▷ r) ⊗≫
        (ai ≫ c ≫ s1 ≫ s2 ≫ s3 ≫ pi) ◁ (rho.hom ▷ r) ⊗≫ (ai ≫ c) ◁ (S2.inv ▷ (zr ≫ r)) ⊗≫ (ai ≫ c) ◁ (nJ.inv ▷ r) ⊗≫
        ai ◁ (uz.hom ▷ (bxz ≫ r)) ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r))
      = 𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (l ≫ r)) ⊗≫ (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3) ◁ lN'.inv ⊗≫
        (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3 ≫ ib) ◁ lam.inv ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫
        (p ≫ q ≫ a1 ≫ zb) ◁ nH.inv ⊗≫ (p ≫ q ≫ a1) ◁ (zζ.hom ▷ r) ⊗≫ n7.hom ▷ (a1 ≫ zr ≫ r) ⊗≫
        R1.hom ▷ (pi ≫ a1 ≫ zr ≫ r) ⊗≫ (ai ≫ c) ◁ (S2.inv ▷ (zr ≫ r)) ⊗≫ (ai ≫ c) ◁ (nJ.inv ▷ r) ⊗≫
        ai ◁ (uz.hom ▷ (bxz ≫ r)) ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r)) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (l ≫ r)) ⊗≫
            (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3) ◁ lN'.inv ⊗≫ (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3 ≫ ib) ◁ lam.inv ⊗≫
            (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ nH.inv ⊗≫ (p ≫ q ≫ a1) ◁ (zζ.hom ▷ r) ⊗≫ θ ▷ r ⊗≫
            (ai ≫ c) ◁ (S2.inv ▷ (zr ≫ r)) ⊗≫ (ai ≫ c) ◁ (nJ.inv ▷ r) ⊗≫ ai ◁ (uz.hom ▷ (bxz ≫ r)) ⊗≫
            lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r))) (middle_abs R1 n7 rn rho)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (l ≫ r)) ⊗≫ (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3) ◁ lN'.inv ⊗≫
        (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3 ≫ ib) ◁ lam.inv ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫
        (p ≫ q ≫ a1 ≫ zb) ◁ nH.inv ⊗≫ (p ≫ q ≫ a1) ◁ (zζ.hom ▷ r) ⊗≫ n7.hom ▷ (a1 ≫ zr ≫ r) ⊗≫
        R1.hom ▷ (pi ≫ a1 ≫ zr ≫ r) ⊗≫ (ai ≫ c) ◁ (S2.inv ▷ (zr ≫ r)) ⊗≫ ai ◁ (fc.hom ▷ (zr ≫ r)) ⊗≫
        (ai ≫ kb) ◁ (zu.hom ▷ r) ⊗≫ (ai ≫ kb) ◁ nH.hom ⊗≫ ai ◁ (ν2.hom ▷ lz) ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫
        lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r)) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (l ≫ r)) ⊗≫
            (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3) ◁ lN'.inv ⊗≫ (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3 ≫ ib) ◁ lam.inv ⊗≫
            (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ nH.inv ⊗≫ (p ≫ q ≫ a1) ◁ (zζ.hom ▷ r) ⊗≫
            n7.hom ▷ (a1 ≫ zr ≫ r) ⊗≫ R1.hom ▷ (pi ≫ a1 ≫ zr ≫ r) ⊗≫ (ai ≫ c) ◁ (S2.inv ▷ (zr ≫ r)) ⊗≫ ai ◁ θ ⊗≫
            lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r))) (face_abs nH nJ nL fc uz zu ν2 ν3 hB3 hB5)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (l ≫ r)) ⊗≫ (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3) ◁ lN'.inv ⊗≫
        (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3 ≫ ib) ◁ lam.inv ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫
        n7.hom ▷ (a1 ≫ zb ≫ k ≫ lz) ⊗≫ R1.hom ▷ (pi ≫ a1 ≫ zb ≫ k ≫ lz) ⊗≫ (ai ≫ c) ◁ (S2.inv ▷ (zb ≫ k ≫ lz)) ⊗≫
        ai ◁ (fc.hom ▷ (zb ≫ k ≫ lz)) ⊗≫ (ai ≫ kb ≫ zbb ≫ zb) ◁ nH.inv ⊗≫ (ai ≫ kb ≫ zbb) ◁ (zζ.hom ▷ r) ⊗≫
        (ai ≫ kb) ◁ (zu.hom ▷ r) ⊗≫ (ai ≫ kb) ◁ nH.hom ⊗≫ ai ◁ (ν2.hom ▷ lz) ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫
        lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r)) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (l ≫ r)) ⊗≫
            (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3) ◁ lN'.inv ⊗≫ (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3 ≫ ib) ◁ lam.inv ⊗≫
            (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫ θ ⊗≫ (ai ≫ kb) ◁ (zu.hom ▷ r) ⊗≫ (ai ≫ kb) ◁ nH.hom ⊗≫
            ai ◁ (ν2.hom ▷ lz) ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r))) (whisker_exchange
          (𝟙 (p ≫ q ≫ a1) ⊗≫ n7.hom ▷ a1 ⊗≫ R1.hom ▷ (pi ≫ a1) ⊗≫ (ai ≫ c) ◁ S2.inv ⊗≫ ai ◁ fc.hom ⊗≫
            𝟙 (ai ≫ kb ≫ zbb))
          (𝟙 (zb ≫ k ≫ lz) ⊗≫ zb ◁ nH.inv ⊗≫ zζ.hom ▷ r ⊗≫ 𝟙 (zr ≫ r)))
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (l ≫ r)) ⊗≫ (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3) ◁ lN'.inv ⊗≫
        (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3 ≫ ib) ◁ lam.inv ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫
        n7.hom ▷ (a1 ≫ zb ≫ k ≫ lz) ⊗≫ R1.hom ▷ (pi ≫ a1 ≫ zb ≫ k ≫ lz) ⊗≫ (ai ≫ c) ◁ (S2.inv ▷ (zb ≫ k ≫ lz)) ⊗≫
        ai ◁ (fc.hom ▷ (zb ≫ k ≫ lz)) ⊗≫ (ai ≫ kb) ◁ (zν.hom ▷ (k ≫ lz)) ⊗≫ ai ◁ (ν2.hom ▷ lz) ⊗≫
        (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r)) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ (S1.hom ▷ (l ≫ r)) ⊗≫
            (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3) ◁ lN'.inv ⊗≫ (p ≫ q ≫ a1 ≫ zb ≫ t1 ≫ t2 ≫ t3 ≫ ib) ◁ lam.inv ⊗≫
            (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫ n7.hom ▷ (a1 ≫ zb ≫ k ≫ lz) ⊗≫ R1.hom ▷ (pi ≫ a1 ≫ zb ≫ k ≫ lz) ⊗≫
            (ai ≫ c) ◁ (S2.inv ▷ (zb ≫ k ≫ lz)) ⊗≫ ai ◁ (fc.hom ▷ (zb ≫ k ≫ lz)) ⊗≫ (ai ≫ kb) ◁ θ ⊗≫
            ai ◁ (ν2.hom ▷ lz) ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r))) (strand_abs nH zu zζ zν hB4)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q ≫ q') ◁ lN'.inv ⊗≫ (p ≫ q ≫ q' ≫ ib) ◁ lam.inv ⊗≫
        (p ≫ q) ◁ (S1.hom ▷ (ib ≫ ai ≫ lz)) ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫ n7.hom ▷ (a1 ≫ zb ≫ k ≫ lz) ⊗≫
        R1.hom ▷ (pi ≫ a1 ≫ zb ≫ k ≫ lz) ⊗≫ (ai ≫ c) ◁ (S2.inv ▷ (zb ≫ k ≫ lz)) ⊗≫ ai ◁ (fc.hom ▷ (zb ≫ k ≫ lz)) ⊗≫
        (ai ≫ kb) ◁ (zν.hom ▷ (k ≫ lz)) ⊗≫ ai ◁ (ν2.hom ▷ lz) ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫
        lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r)) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q) ◁ θ ⊗≫ (p ≫ q ≫ a1 ≫ zb) ◁ (R2.inv ▷ lz) ⊗≫
            n7.hom ▷ (a1 ≫ zb ≫ k ≫ lz) ⊗≫ R1.hom ▷ (pi ≫ a1 ≫ zb ≫ k ≫ lz) ⊗≫ (ai ≫ c) ◁ (S2.inv ▷ (zb ≫ k ≫ lz)) ⊗≫
            ai ◁ (fc.hom ▷ (zb ≫ k ≫ lz)) ⊗≫ (ai ≫ kb) ◁ (zν.hom ▷ (k ≫ lz)) ⊗≫ ai ◁ (ν2.hom ▷ lz) ⊗≫
            (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r))) ((whisker_exchange S1.hom
          (𝟙 (l ≫ r) ⊗≫ lN'.inv ⊗≫ ib ◁ lam.inv ⊗≫ 𝟙 (ib ≫ ai ≫ lz))).symm)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q ≫ q') ◁ lN'.inv ⊗≫ (p ≫ q ≫ q' ≫ ib) ◁ lam.inv ⊗≫
        p ◁ (ν1.hom ▷ (ib ≫ ai ≫ lz)) ⊗≫ iν.hom ▷ (ai ≫ lz) ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫
        lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r)) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ (p ≫ q ≫ q') ◁ lN'.inv ⊗≫ (p ≫ q ≫ q' ≫ ib) ◁ lam.inv ⊗≫ θ ▷ lz ⊗≫
            (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r))) (hHEX)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ p ◁ (ν1.hom ▷ (l ≫ r)) ⊗≫ p ◁ lN'.inv ⊗≫ (p ≫ ib) ◁ lam.inv ⊗≫
        iν.hom ▷ (ai ≫ lz) ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫ lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r)) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ p ◁ θ ⊗≫ iν.hom ▷ (ai ≫ lz) ⊗≫ (ai ≫ lz) ◁ ν3.inv ⊗≫
            lam.hom ▷ (bxz ≫ r) ⊗≫ lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r))) (whisker_exchange ν1.hom
          (𝟙 (l ≫ r) ⊗≫ lN'.inv ⊗≫ ib ◁ lam.inv ⊗≫ 𝟙 (ib ≫ ai ≫ lz)))
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ p ◁ (ν1.hom ▷ (l ≫ r)) ⊗≫ p ◁ lN'.inv ⊗≫ iν.hom ▷ lxz ⊗≫ lxz ◁ ν3.inv ⊗≫
        lN.inv ▷ r ⊗≫ 𝟙 (p ≫ (l ≫ r)) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ p ◁ (ν1.hom ▷ (l ≫ r)) ⊗≫ p ◁ lN'.inv ⊗≫ θ ⊗≫ lN.inv ▷ r ⊗≫
            𝟙 (p ≫ (l ≫ r))) (lambda_abs lam ν3 iν)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory
    _ = 𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ p ◁ (ν1.hom ▷ (l ≫ r)) ⊗≫ 𝟙 (p ≫ (l ≫ r)) := by
        have key := congrArg (fun θ =>
            𝟙 (p ≫ ((q ≫ q') ≫ (l ≫ r))) ⊗≫ p ◁ (ν1.hom ▷ (l ≫ r)) ⊗≫ θ ⊗≫ 𝟙 (p ≫ (l ≫ r))) (hB8)
        beta_reduce at key
        refine Eq.trans ?_ (key.trans ?_) <;> bicategory

end Cattrace.UnitSyllepsisProductBridgeAbstract
