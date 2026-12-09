import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqRunit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatUnit
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.UnitIdentityLambdaRhoNaturality
import Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonKellyLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares

/-!
# The centrality of the right scalar box at `L•_A` is the naturality of `L•` at the box — the proof of `ScalarBoxSqLunitInv A s`

Two theorems, three lemmas and three formal lemmas, proved, no `sorry` (proved by SHEAF G4 hand RF3, 2026-12-02):

`TwoDualizableData.scalarBoxSqLunitInv (A : B) (s : I ⟶ I) : ScalarBoxSqLunitInv A s`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares`,
where it is numbered (Q1)): with `[s]_A` the right scalar box, `sbn` its centrality and `STL` its reading under `U ⊗ −`
(`Cattrace.ScalarBox.scalarBox`, `Cattrace.ScalarBox.scalarBoxNat`, `Cattrace.ScalarBox.scalarBoxTensorLeft`, `Cattrace.Bicategory.Monoidal.ScalarBox`), and `L•_A` the
adjoint inverse of the left unitor `L_A : I ⊗ A ⟶ A`,

`sbn(L•_A)` is the pseudonaturality cell of `L•` at `[s]_A` (`lunitInvNaturality [s]_A`), then `L•_A ◁ STL(I, A)`.

## The proof, in two steps

1. **The square at `L_A`**, `MonoidalBicategory.scalarBoxSqLunit A s`: `STL(I, A) ▷ L_A ≫ sbn(L_A)` is the pseudonaturality cell of
   `L` at the box (`lunitNat [s]_A`). Whiskering on the left by the equivalences `U_I ⊗ R_A` and `a_{I,A,I}` is injective on 2-cells
   (the landed `whiskerLeft_injective_of_counit`, `Cattrace.Bicategory.VerticalMate`); the whiskered equation is the formal lemma
   `scalarBoxSqLunitInv_abs` (any bicategory) at:
   * the mate square `evalWindow_inv_boxOfRunit I A s` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer`), the
     window `evalWindow_inv I A s` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift`) and the unit square
     `boxOfRunit_scalarBoxNat (lunit A) s` of the box at the 1-cell `L_A` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`);
   * the landed unit identity `unit_identity_lambda_rho_naturality A`
     (`Cattrace.Bicategory.Monoidal.UnitIdentityLambdaRhoNaturality`);
   * `MonoidalBicategory.leftTwoUnitor_blockInterchange_lunit A s` — the modification axiom of the left 2-unitor `λ`
     (`leftTwoUnitor`) at `(U_A, s)` in letters: the interchange of `L_A` and `s` between `λ_{A,I}⁻¹` and `λ_{A,I}` is the
     pseudonaturality cell of `a` at `(U_I, U_A, s)` backwards (`k16Gen I A s`) and the pseudonaturality cell of `L` at `U_A ⊗ s`.
     It comes from the axiom `leftTwoUnitor_naturality (𝟙 A) s` of the class (`Cattrace.Bicategory.Monoidal.Weak.Basic`), the unit
     axiom of `L` under `− ⊗ s` (`MonoidalBicategory.whiskerNatRight_lunitNat_id_weak`, below) and the formal lemma
     `twoUnitor_modification_id_left_abs` of `Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqRunit`;
   * `MonoidalBicategory.lunitNat_window_boxOfRunit A s` — the pseudonaturality of `L` at the 2-cell `boxOfRunit A s`: the box
     behind `U_I ⊗ R_A` (`boxOfRunitL I A s`, `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc`) against the box behind `R_A`;
     the formal lemma `unitNat_window_abs` at the landed `lunitNat_comp_hom`
     (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp`), twice, and the naturality of the pseudonaturality cells of
     `L` in the 1-cell (Mathlib's `naturality_naturality` of the strong transformation `(lunitEquiv B).hom`).
2. **The mate.** The centrality `sbn` is multiplicative and natural in the 1-cell it passes (`Cattrace.ScalarBox.scalarBoxNat_comp`,
   `Cattrace.ScalarBox.scalarBoxNat_natural₂`, `Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit`) and is the two unitors at an
   identity (`scalarBoxNatUnit`, `Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatUnit`); the counit of `L ⊣ L•` is a
   modification (the landed `lunitCounit_isModif`, `Cattrace.Bicategory.Monoidal.ModificationAxioms`). So the cell at `L•_A` is
   determined by the cell at `L_A` (the formal lemma `natFamily_adjointInverse_mate_abs`), and whiskering on the right by the equivalence `L_A` is injective
   (the landed `eq_of_whiskerRight_eq_g4`, `Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonKellyLift`, at the unit of
   `L ⊣ L•`).

`MonoidalBicategory.whiskerNatRight_lunitNat_id_weak X G` — the unit axiom of `L` at `U_X` under `− ⊗ G` — is the weak-class form of
the landed `Cattrace.MonoidalBicategory.whiskerNatRight_lunitNat_id`
(`Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperTriangle`), which is bound to the quasistrict class; here it is proved from the
landed `lunitNat_id` (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`), `whiskerNatRight_unitSwapIso` and `map₂Iso_prod_refl`
(`Cattrace.Bicategory.Monoidal.WhiskerNatLean`).

## The class

The head theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which the statement module types the proposition; the
square at `L_A` and the three lemmas bind `MonoidalBicategoryWeak`; the three formal lemmas hold in any bicategory. No braiding and
no syllepsis occur.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### Formal lemmas (any bicategory) -/

/-- The window of a multiplicative, natural family of squares `ln(g) : gX ≫ c ≅ c ≫ g` (the far side is the 1-cell itself) at a
2-cell `m` between two composites. -/
theorem unitNat_window_abs {C : Type u} [Bicategory.{w, v} C] {x0 x1 x1' x2 y0 y1 y1' y2 : C}
    {g1X : x0 ⟶ x1} {g2X : x1 ⟶ x2} {h1X : x0 ⟶ x1'} {h2X : x1' ⟶ x2} {gX hX : x0 ⟶ x2}
    {g1 : y0 ⟶ y1} {g2 : y1 ⟶ y2} {h1 : y0 ⟶ y1'} {h2 : y1' ⟶ y2}
    {c0 : x0 ⟶ y0} {c1 : x1 ⟶ y1} {c1' : x1' ⟶ y1'} {c2 : x2 ⟶ y2}
    {tXg : g1X ≫ g2X ≅ gX} {tXh : h1X ≫ h2X ≅ hX}
    {mX : gX ⟶ hX} {m : g1 ≫ g2 ⟶ h1 ≫ h2}
    {ln1 : g1X ≫ c1 ≅ c0 ≫ g1} {ln2 : g2X ≫ c2 ≅ c1 ≫ g2}
    {lnh1 : h1X ≫ c1' ≅ c0 ≫ h1} {lnh2 : h2X ≫ c2 ≅ c1' ≫ h2}
    {lnG : gX ≫ c2 ≅ c0 ≫ (g1 ≫ g2)} {lnH : hX ≫ c2 ≅ c0 ≫ (h1 ≫ h2)}
    (hcg : lnG.hom = tXg.inv ▷ c2 ≫ (α_ _ _ _).hom ≫ g1X ◁ ln2.hom ≫ (α_ _ _ _).inv ≫ ln1.hom ▷ g2 ≫ (α_ _ _ _).hom)
    (hch : lnH.hom = tXh.inv ▷ c2 ≫ (α_ _ _ _).hom ≫ h1X ◁ lnh2.hom ≫ (α_ _ _ _).inv ≫ lnh1.hom ▷ h2 ≫ (α_ _ _ _).hom)
    (hnat : mX ▷ c2 ≫ lnH.hom = lnG.hom ≫ c0 ◁ m) :
    (α_ g1X g2X c2).hom ≫ g1X ◁ ln2.hom ≫ (α_ _ _ _).inv ≫ ln1.hom ▷ g2 ≫ (α_ _ _ _).hom ≫ c0 ◁ m =
      (tXg.hom ≫ mX ≫ tXh.inv) ▷ c2 ≫ (α_ _ _ _).hom ≫ h1X ◁ lnh2.hom ≫ (α_ _ _ _).inv ≫ lnh1.hom ▷ h2 ≫
        (α_ _ _ _).hom := by
  have hg : (α_ g1X g2X c2).hom ≫ g1X ◁ ln2.hom ≫ (α_ _ _ _).inv ≫ ln1.hom ▷ g2 ≫ (α_ _ _ _).hom =
      tXg.hom ▷ c2 ≫ lnG.hom := by
    rw [hcg]; simp
  have hh : (α_ h1X h2X c2).hom ≫ h1X ◁ lnh2.hom ≫ (α_ _ _ _).inv ≫ lnh1.hom ▷ h2 ≫ (α_ _ _ _).hom =
      tXh.hom ▷ c2 ≫ lnH.hom := by
    rw [hch]; simp
  calc _ = ((α_ g1X g2X c2).hom ≫ g1X ◁ ln2.hom ≫ (α_ _ _ _).inv ≫ ln1.hom ▷ g2 ≫ (α_ _ _ _).hom) ≫ c0 ◁ m := by
        simp only [Category.assoc]
    _ = tXg.hom ▷ c2 ≫ mX ▷ c2 ≫ (tXh.inv ▷ c2 ≫ tXh.hom ▷ c2) ≫ lnH.hom := by
        rw [hg, Category.assoc, ← hnat]; simp
    _ = (tXg.hom ≫ mX ≫ tXh.inv) ▷ c2 ≫ (tXh.hom ▷ c2 ≫ lnH.hom) := by simp
    _ = _ := by rw [← hh]

/-- The cell `S'` of a multiplicative, natural family at the adjoint inverse `e'` of an equivalence `e` is determined by its cell `S`
at `e` (`hF1`, `hN`, `hId`), the modification axiom of the counit (`hC`) and the square at `e` (`hQ1L`). -/
theorem natFamily_adjointInverse_mate_abs {C : Type u} [Bicategory.{w, v} C] {P Q : C} {e : P ⟶ Q} {e' : Q ⟶ P} {bP cP : P ⟶ P} {cQ : Q ⟶ Q}
    {stl : bP ⟶ cP} {S : cP ≫ e ≅ e ≫ cQ} {S' : cQ ≫ e' ⟶ e' ≫ cP} {ln : bP ≫ e ≅ e ≫ cQ} {lin : cQ ≫ e' ≅ e' ≫ bP}
    {ε : e' ≫ e ≅ 𝟙 Q} {Sid : cQ ≫ 𝟙 Q ⟶ 𝟙 Q ≫ cQ} {Scomp : cQ ≫ (e' ≫ e) ⟶ (e' ≫ e) ≫ cQ}
    (hQ1L : stl ▷ e ≫ S.hom = ln.hom)
    (hF1 : Scomp = (α_ cQ e' e).inv ≫ S' ▷ e ≫ (α_ e' cP e).hom ≫ e' ◁ S.hom ≫ (α_ e' e cQ).inv)
    (hN : cQ ◁ ε.hom ≫ Sid = Scomp ≫ ε.hom ▷ cQ)
    (hId : Sid = (ρ_ cQ).hom ≫ (λ_ cQ).inv)
    (hC : cQ ◁ ε.hom ≫ ((ρ_ cQ).hom ≫ (λ_ cQ).inv) =
      ((α_ cQ e' e).inv ≫ lin.hom ▷ e ≫ (α_ e' bP e).hom ≫ e' ◁ ln.hom ≫ (α_ e' e cQ).inv) ≫ ε.hom ▷ cQ) :
    S' ▷ e = (lin.hom ≫ e' ◁ stl) ▷ e := by
  have h1 : Scomp = (α_ cQ e' e).inv ≫ lin.hom ▷ e ≫ (α_ e' bP e).hom ≫ e' ◁ ln.hom ≫ (α_ e' e cQ).inv := by
    rw [← cancel_mono (ε.hom ▷ cQ), ← hN, hId, hC]
  rw [hF1, ← hQ1L] at h1
  have h2 : S' ▷ e ≫ (α_ e' cP e).hom ≫ e' ◁ S.hom = lin.hom ▷ e ≫ (α_ e' bP e).hom ≫ e' ◁ (stl ▷ e ≫ S.hom) := by
    rw [← cancel_mono (α_ e' e cQ).inv]
    simpa using h1
  have h3 : S' ▷ e ≫ (α_ e' cP e).hom = lin.hom ▷ e ≫ (α_ e' bP e).hom ≫ e' ◁ (stl ▷ e) := by
    rw [← cancel_mono (e' ◁ S.hom)]
    simpa using h2
  rw [← cancel_mono (α_ e' cP e).hom, h3]
  simp

/-- The square at `ℓ = L_A`, formally: `hMX` the mate square at the source pair, `hU1` the unit square of the box at `ℓ`, `hWX` the
window, `hloop` the unit identity `λ/ρ`, `hlam` the modification axiom of `λ` in letters, `hWL` the window of the pseudonaturality
of `L` at the box behind the unitor. -/
theorem scalarBoxSqLunitInv_abs {C : Type u} [Bicategory.{w, v} C] {p q pI qI mx : C}
    {ℓ : p ⟶ q} {ℓI : pI ⟶ qI} {rP : pI ⟶ p} {rP' : p ⟶ pI} {rQ : qI ⟶ q} {rQ' : q ⟶ qI}
    {tP : pI ⟶ pI} {tQ : qI ⟶ qI} {aX : pI ⟶ mx} {uX : mx ⟶ p} {vX : mx ⟶ mx} {bX : p ⟶ p} {ℓ2 : mx ⟶ qI}
    {borP : tP ≫ rP ⟶ rP ≫ (rP' ≫ (tP ≫ rP))} {borQ : tQ ≫ rQ ⟶ rQ ≫ (rQ' ≫ (tQ ≫ rQ))}
    {bLX : vX ≫ uX ≅ uX ≫ bX} {WX : tP ≫ rP ≅ aX ≫ (vX ≫ uX)} {ρX : rP ≅ aX ≫ uX}
    {stlX : bX ⟶ rP' ≫ (tP ≫ rP)} {sbn : (rP' ≫ (tP ≫ rP)) ≫ ℓ ⟶ ℓ ≫ (rQ' ≫ (tQ ≫ rQ))}
    {rn : ℓI ≫ rQ ≅ rP ≫ ℓ} {bi : tP ≫ ℓI ≅ ℓI ≫ tQ} {kX : aX ≫ vX ≅ tP ≫ aX}
    {lam : ℓI ≅ aX ≫ ℓ2} {lnR : uX ≫ ℓ ≅ ℓ2 ≫ rQ} {lnT : vX ≫ ℓ2 ≅ ℓ2 ≫ tQ}
    {lnB : bX ≫ ℓ ≅ ℓ ≫ (rQ' ≫ (tQ ≫ rQ))}
    (hMX : WX.inv ≫ borP = 𝟙 _ ⊗≫ aX ◁ bLX.hom ⊗≫ (aX ≫ uX) ◁ stlX ⊗≫ ρX.inv ▷ (rP' ≫ (tP ≫ rP)) ⊗≫ 𝟙 _)
    (hU1 : borP ▷ ℓ ≫ (α_ _ _ _).hom ≫ rP ◁ sbn = (α_ _ _ _).hom ≫ tP ◁ rn.inv ≫ (α_ _ _ _).inv ≫ bi.hom ▷ rQ ≫
      (α_ _ _ _).hom ≫ ℓI ◁ borQ ≫ (α_ _ _ _).inv ≫ rn.hom ▷ (rQ' ≫ (tQ ≫ rQ)) ≫ (α_ _ _ _).hom)
    (hWX : WX.inv = (α_ _ _ _).inv ≫ kX.hom ▷ uX ≫ (α_ _ _ _).hom ≫ tP ◁ ρX.inv)
    (hloop : lam.hom ▷ rQ ≫ (α_ aX ℓ2 rQ).hom ≫ aX ◁ lnR.inv ≫ (α_ aX uX ℓ).inv ≫ ρX.inv ▷ ℓ = rn.hom)
    (hlam : tP ◁ lam.inv ≫ bi.hom ≫ lam.hom ▷ tQ =
      (α_ _ _ _).inv ≫ kX.inv ▷ ℓ2 ≫ (α_ _ _ _).hom ≫ aX ◁ lnT.hom ≫ (α_ _ _ _).inv)
    (hWL : (α_ vX uX ℓ).hom ≫ vX ◁ lnR.hom ≫ (α_ _ _ _).inv ≫ lnT.hom ▷ rQ ≫ (α_ _ _ _).hom ≫ ℓ2 ◁ borQ =
      bLX.hom ▷ ℓ ≫ (α_ _ _ _).hom ≫ uX ◁ lnB.hom ≫ (α_ _ _ _).inv ≫ lnR.hom ▷ (rQ' ≫ (tQ ≫ rQ)) ≫ (α_ _ _ _).hom) :
    aX ◁ (uX ◁ (stlX ▷ ℓ ≫ sbn)) = aX ◁ (uX ◁ lnB.hom) := by
  have hc : ρX.inv ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) ≫ ρX.hom ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) = 𝟙 _ := by
    rw [inv_hom_whiskerRight]
  have e : rn = (whiskerRightIso lam rQ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso aX lnR.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ρX.symm ℓ) := Iso.ext (by simpa using hloop.symm)
  have hT1 : rn.hom ≫ ρX.hom ▷ ℓ = lam.hom ▷ rQ ≫ (α_ _ _ _).hom ≫ aX ◁ lnR.inv ≫ (α_ _ _ _).inv := by
    rw [e]; simp
  have hT1' : ρX.inv ▷ ℓ ≫ rn.inv = (α_ _ _ _).hom ≫ aX ◁ lnR.hom ≫ (α_ _ _ _).inv ≫ lam.inv ▷ rQ := by
    rw [e]; simp
  have hexl : ℓI ◁ borQ ≫ lam.hom ▷ (rQ ≫ (rQ' ≫ (tQ ≫ rQ))) = lam.hom ▷ (tQ ≫ rQ) ≫ (aX ≫ ℓ2) ◁ borQ := by
    rw [whisker_exchange]
  have hexk : kX.hom ▷ (uX ≫ ℓ) ≫ (tP ≫ aX) ◁ lnR.hom = (aX ≫ vX) ◁ lnR.hom ≫ kX.hom ▷ (ℓ2 ≫ rQ) := by
    rw [whisker_exchange]
  have hck : kX.hom ▷ (ℓ2 ≫ rQ) ≫ kX.inv ▷ (ℓ2 ≫ rQ) = 𝟙 _ := by rw [hom_inv_whiskerRight]
  have hcl : aX ◁ lnR.hom ▷ (rQ' ≫ (tQ ≫ rQ)) ≫ aX ◁ lnR.inv ▷ (rQ' ≫ (tQ ≫ rQ)) = 𝟙 _ := by
    rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
  have key : (𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ (aX ≫ uX) ◁ (stlX ▷ ℓ ≫ sbn) :
        aX ≫ ((vX ≫ uX) ≫ ℓ) ⟶ (aX ≫ uX) ≫ (ℓ ≫ (rQ' ≫ (tQ ≫ rQ)))) =
      𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ (aX ≫ uX) ◁ lnB.hom := by
    calc _ = 𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ ((aX ≫ uX) ◁ stlX) ▷ ℓ ⊗≫
            (ρX.inv ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) ≫ ρX.hom ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ)) ⊗≫ (aX ≫ uX) ◁ sbn ⊗≫ 𝟙 _ := by
          rw [hc]; bicategory
      _ = 𝟙 _ ⊗≫ (WX.inv ≫ borP) ▷ ℓ ⊗≫
            (ρX.hom ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) ≫ (aX ≫ uX) ◁ sbn) ⊗≫ 𝟙 _ := by
          rw [hMX]; bicategory
      _ = 𝟙 _ ⊗≫ (WX.inv ≫ borP) ▷ ℓ ⊗≫
            (rP ◁ sbn ≫ ρX.hom ▷ (ℓ ≫ (rQ' ≫ (tQ ≫ rQ)))) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ WX.inv ▷ ℓ ⊗≫ (borP ▷ ℓ ≫ (α_ _ _ _).hom ≫ rP ◁ sbn) ⊗≫ ρX.hom ▷ (ℓ ≫ (rQ' ≫ (tQ ≫ rQ))) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ kX.hom ▷ (uX ≫ ℓ) ⊗≫ tP ◁ (ρX.inv ▷ ℓ ≫ rn.inv) ⊗≫ bi.hom ▷ rQ ⊗≫ ℓI ◁ borQ ⊗≫
            (rn.hom ≫ ρX.hom ▷ ℓ) ▷ (rQ' ≫ (tQ ≫ rQ)) ⊗≫ 𝟙 _ := by
          rw [hU1, hWX]; bicategory
      _ = 𝟙 _ ⊗≫ kX.hom ▷ (uX ≫ ℓ) ⊗≫ (tP ≫ aX) ◁ lnR.hom ⊗≫ tP ◁ lam.inv ▷ rQ ⊗≫ bi.hom ▷ rQ ⊗≫
            (ℓI ◁ borQ ≫ lam.hom ▷ (rQ ≫ (rQ' ≫ (tQ ≫ rQ)))) ⊗≫ aX ◁ lnR.inv ▷ (rQ' ≫ (tQ ≫ rQ)) ⊗≫ 𝟙 _ := by
          rw [hT1', hT1]; bicategory
      _ = 𝟙 _ ⊗≫ kX.hom ▷ (uX ≫ ℓ) ⊗≫ (tP ≫ aX) ◁ lnR.hom ⊗≫ (tP ◁ lam.inv ≫ bi.hom ≫ lam.hom ▷ tQ) ▷ rQ ⊗≫
            (aX ≫ ℓ2) ◁ borQ ⊗≫ aX ◁ lnR.inv ▷ (rQ' ≫ (tQ ≫ rQ)) ⊗≫ 𝟙 _ := by
          rw [hexl]; bicategory
      _ = 𝟙 _ ⊗≫ (kX.hom ▷ (uX ≫ ℓ) ≫ (tP ≫ aX) ◁ lnR.hom) ⊗≫ kX.inv ▷ (ℓ2 ≫ rQ) ⊗≫ aX ◁ lnT.hom ▷ rQ ⊗≫
            (aX ≫ ℓ2) ◁ borQ ⊗≫ aX ◁ lnR.inv ▷ (rQ' ≫ (tQ ≫ rQ)) ⊗≫ 𝟙 _ := by
          rw [hlam]; bicategory
      _ = 𝟙 _ ⊗≫ (aX ≫ vX) ◁ lnR.hom ⊗≫ (kX.hom ▷ (ℓ2 ≫ rQ) ≫ kX.inv ▷ (ℓ2 ≫ rQ)) ⊗≫ aX ◁ lnT.hom ▷ rQ ⊗≫
            (aX ≫ ℓ2) ◁ borQ ⊗≫ aX ◁ lnR.inv ▷ (rQ' ≫ (tQ ≫ rQ)) ⊗≫ 𝟙 _ := by
          rw [hexk]; bicategory
      _ = 𝟙 _ ⊗≫ aX ◁ ((α_ vX uX ℓ).hom ≫ vX ◁ lnR.hom ≫ (α_ _ _ _).inv ≫ lnT.hom ▷ rQ ≫ (α_ _ _ _).hom ≫ ℓ2 ◁ borQ) ⊗≫
            aX ◁ lnR.inv ▷ (rQ' ≫ (tQ ≫ rQ)) ⊗≫ 𝟙 _ := by
          rw [hck]; bicategory
      _ = 𝟙 _ ⊗≫ aX ◁ (bLX.hom ▷ ℓ) ⊗≫ aX ◁ uX ◁ lnB.hom ⊗≫
            (aX ◁ lnR.hom ▷ (rQ' ≫ (tQ ≫ rQ)) ≫ aX ◁ lnR.inv ▷ (rQ' ≫ (tQ ≫ rQ))) ⊗≫ 𝟙 _ := by
          rw [hWL]; bicategory
      _ = _ := by
          rw [hcl]; bicategory
  have hi : aX ◁ bLX.inv ▷ ℓ ≫ aX ◁ bLX.hom ▷ ℓ = 𝟙 _ := by
    rw [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
  calc _ = 𝟙 _ ⊗≫ (aX ◁ bLX.inv ▷ ℓ ≫ aX ◁ bLX.hom ▷ ℓ) ⊗≫ (aX ≫ uX) ◁ (stlX ▷ ℓ ≫ sbn) ⊗≫ 𝟙 _ := by
        rw [hi]; bicategory
    _ = 𝟙 _ ⊗≫ aX ◁ bLX.inv ▷ ℓ ⊗≫ (𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ (aX ≫ uX) ◁ (stlX ▷ ℓ ≫ sbn) :
        aX ≫ ((vX ≫ uX) ≫ ℓ) ⟶ (aX ≫ uX) ≫ (ℓ ≫ (rQ' ≫ (tQ ≫ rQ)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (aX ◁ bLX.inv ▷ ℓ ≫ aX ◁ bLX.hom ▷ ℓ) ⊗≫ (aX ≫ uX) ◁ lnB.hom ⊗≫ 𝟙 _ := by
        rw [key]; bicategory
    _ = _ := by
        rw [hi]; bicategory

namespace MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The unit axiom of `L` at `U_X` under `− ⊗ G`: `whiskerNatRight (lunitNat (𝟙 X)) G` is `blockInterchange (lunit X) G` read from the
split box `(U_I ⊗ U_X) ⊗ G` (the mirror of `whiskerNatRight_runitNat_id` of `Cattrace.Bicategory.Monoidal.WhiskerNatLean`).
Class twin of `Cattrace.MonoidalBicategory.whiskerNatRight_lunitNat_id`
(`Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperTriangle`), removed by the in-place record `weak_class_twins_inplace`. -/
theorem whiskerNatRight_lunitNat_id_weak (X : B) {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (lunitNat (𝟙 X)) G =
      whiskerRightIso (tensorIdLeft (unitObj B) X G) (lunit X ⊗ₘ 𝟙 R') ≪≫ blockInterchange (lunit X) G := by
  rw [lunitNat_id, whiskerNatRight_unitSwapIso, Iso.refl_symm, map₂Iso_prod_refl]
  ext
  simp [tensorIdLeft]

/-- The modification axiom of `λ` at `(U_A, s)` in letters: the interchange of `L_A` and `s` between `λ_{A,I}⁻¹` and `λ_{A,I}` is the
naturality of `a` at `(U_I, U_A, s)` backwards and the pseudonaturality of `L` at `U_A ⊗ s`. -/
theorem leftTwoUnitor_blockInterchange_lunit (A : B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 (unitObj B ⊗ A) ⊗ₘ s) ◁ (leftTwoUnitor A (unitObj B)).inv ≫ (blockInterchange (lunit A) s).hom ≫
        (leftTwoUnitor A (unitObj B)).hom ▷ (𝟙 A ⊗ₘ s) =
      (α_ _ _ _).inv ≫ (k16Gen (unitObj B) A s).inv ▷ lunit (A ⊗ unitObj B) ≫ (α_ _ _ _).hom ≫
        assoc (unitObj B) A (unitObj B) ◁ (lunitNat (𝟙 A ⊗ₘ s)).hom ≫ (α_ _ _ _).inv := by
  have h := leftTwoUnitor_naturality (𝟙 A) s
  have hS : (leftTwoUnitorSrcNat (𝟙 A) s).hom =
      (tensorIdLeft (unitObj B) A s).hom ▷ (lunit A ⊗ₘ 𝟙 (unitObj B)) ≫ (blockInterchange (lunit A) s).hom := by
    show (whiskerNatRight (lunitNat (𝟙 A)) s).hom = _
    rw [whiskerNatRight_lunitNat_id_weak]
    rfl
  have hT : (leftTwoUnitorTgtNat (𝟙 A) s).hom =
      (α_ _ _ _).inv ≫ (assocNat (𝟙 (unitObj B)) (𝟙 A) s).hom ▷ lunit (A ⊗ unitObj B) ≫ (α_ _ _ _).hom ≫
        assoc (unitObj B) A (unitObj B) ◁ (lunitNat (𝟙 A ⊗ₘ s)).hom ≫ (α_ _ _ _).inv := by
    simp only [leftTwoUnitorTgtNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [hS, hT] at h
  exact twoUnitor_modification_id_left_abs (tid := tensorIdLeft (unitObj B) A s) (an := assocNat (𝟙 (unitObj B)) (𝟙 A) s)
    (k := k16Gen (unitObj B) A s) h (by simp [k16Gen])

/-- The pseudonaturality of `L` at the 2-cell `boxOfRunit A s`: the window of the box behind `U_I ⊗ R_A` against the box behind
`R_A`. -/
theorem lunitNat_window_boxOfRunit (A : B) (s : unitObj B ⟶ unitObj B) :
    (α_ _ _ _).hom ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 A ⊗ₘ s)) ◁ (lunitNat (runit A)).hom ≫ (α_ _ _ _).inv ≫
        (lunitNat (𝟙 A ⊗ₘ s)).hom ▷ runit A ≫ (α_ _ _ _).hom ≫ lunit (A ⊗ unitObj B) ◁ (boxOfRunit A s).hom =
      (boxOfRunitL (unitObj B) A s).hom ▷ lunit A ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ runit A) ◁ (lunitNat (scalarBox (X := A) s)).hom ≫ (α_ _ _ _).inv ≫
        (lunitNat (runit A)).hom ▷ scalarBox (X := A) s ≫ (α_ _ _ _).hom :=
  unitNat_window_abs (tXg := tensorLeftComp (unitObj B) (𝟙 A ⊗ₘ s) (runit A))
    (tXh := tensorLeftComp (unitObj B) (runit A) (scalarBox (X := A) s))
    (lnG := lunitNat ((𝟙 A ⊗ₘ s) ≫ runit A)) (lnH := lunitNat (runit A ≫ scalarBox (X := A) s))
    (lunitNat_comp_hom (𝟙 A ⊗ₘ s) (runit A)) (lunitNat_comp_hom (runit A) (scalarBox (X := A) s))
    ((lunitEquiv B).hom.naturality_naturality (boxOfRunit A s).hom)

/-- **The square at `L_A`** (the twin of the square at `R_A`, `ScalarBoxSqRunit`): the centrality of the scalar box at `L_A`,
after the reading `scalarBoxTensorLeft I A s`, is the pseudonaturality of `L` at the box. -/
theorem scalarBoxSqLunit (A : B) (s : unitObj B ⟶ unitObj B) :
    (scalarBoxTensorLeft (unitObj B) A s).hom ▷ lunit A ≫ (scalarBoxNat (lunit A) s).hom =
      (lunitNat (scalarBox (X := A) s)).hom := by
  apply whiskerLeft_injective_of_counit (whiskerLeftEquivCounit (unitObj B) (rCounit A))
  apply whiskerLeft_injective_of_counit (assocCounit (unitObj B) A (unitObj B))
  exact scalarBoxSqLunitInv_abs (lam := leftTwoUnitor A (unitObj B)) (kX := k16Gen (unitObj B) A s) (lnR := lunitNat (runit A))
    (lnT := lunitNat (𝟙 A ⊗ₘ s)) (lnB := lunitNat (scalarBox (X := A) s))
    (evalWindow_inv_boxOfRunit (unitObj B) A s) (boxOfRunit_scalarBoxNat (lunit A) s) (evalWindow_inv (unitObj B) A s)
    (unit_identity_lambda_rho_naturality A) (leftTwoUnitor_blockInterchange_lunit A s) (lunitNat_window_boxOfRunit A s)

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Q1)** `ScalarBoxSqLunitInv A s`: the centrality of the scalar box at `L•_A` is the pseudonaturality of `L•` at the box followed
by the reading `scalarBoxTensorLeft I A s`. -/
theorem scalarBoxSqLunitInv (A : B) (s : unitObj B ⟶ unitObj B) : ScalarBoxSqLunitInv A s := by
  have hId := scalarBoxNatUnit A s
  unfold ScalarBoxNatUnit at hId
  have hC := lunitCounit_isModif (scalarBox (X := A) s)
  unfold IsModif at hC
  rw [idNat_hom] at hC
  unfold ScalarBoxSqLunitInv
  apply eq_of_whiskerRight_eq_g4 (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) A)
  exact natFamily_adjointInverse_mate_abs (S := scalarBoxNat (lunit A) s) (ln := lunitNat (scalarBox (X := A) s))
    (lin := lunitInvNaturality (scalarBox (X := A) s)) (ε := Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) A)
    (scalarBoxSqLunit A s) (scalarBoxNat_comp (lunitInv A) (lunit A) s)
    (scalarBoxNat_natural₂ (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) A).hom s) hId hC

end TwoDualizableData

end Cattrace
