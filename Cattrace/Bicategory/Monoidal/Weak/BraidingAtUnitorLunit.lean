import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct

/-!
# The pseudonaturality of the braiding at the LEFT unitor, in either slot, over a WEAK braided monoidal bicategory — STATEMENTS ONLY

Two named PROPOSITIONS and the two split chains they speak of; this module holds no theorem and no `sorry`, and nothing is used from
the propositions here. It is the sibling of `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor` (`BraidNatRunitWeak`,
`BraidUnitUTensorWeak`), same namespace, same naming (typed by SHEAF G4 hand UE, 2026-12-02). `BraidNatLunitFirstWeak` is the
statement of the node `lem_braiding_naturality_lunit_first_weak`, owner group G3: the first output of G3's bridge from
`shuffle_3_1`. `BraidNatLunitWeak`, the `⊗`-mirror of `BraidNatRunitWeak`, has NO theorem on the direct route for the weak big
square: by G3's fit note it is formal from `BraidNatLunitFirstWeak` in the sylleptic class (`syllepsis_naturality` at the left
unitor, `syllepsis_hexR` at a unit slot and the unit syllepsis in both slots).

**The class.** The propositions are typed over `BraidedMonoidalBicategoryHexStructWeak` (the braiding with its two hexagon
modifications and their modification axioms, no further axiom) so that customers in every weak class can take them as hypotheses.
They are NOT theorems of that class: rescaling the hexagon modifications alone by natural scalars keeps the structure valid and
moves the split chains (G3 hand KT, 2026-12-02; a kernel-checked counter-model of all four unit leaves under this binder is kept in
G4's model sandbox). The theorems bind `BraidedMonoidalBicategoryWeak`, the class with the shuffle axioms.

**The statements.** Their QUASISTRICT twins are theorems of the library, proved by casts (so they give no hint for a weak proof);
the twins' statements are the templates:

* `Cattrace.BraidedMonoidalBicategory.braidNat_lunit (Z T) : braidNat (𝟙 Z) (lunit T) = braidNatLunitSplit Z T`
  (`Cattrace/Bicategory/Monoidal/BraidingNatLunit.lean`, node `lem_braiding_naturality_lunit`);
* `Cattrace.BraidedMonoidalBicategory.braidNat_lunitFirst (Z W) : braidNat (lunit Z) (𝟙 W) = braidNatLunitFirstSplit Z W`
  (`Cattrace/Bicategory/Monoidal/BraidingNatLunitFirst.lean`, node `lem_braiding_naturality_lunit_first`).

The two split chains are the quasistrict ones LETTER FOR LETTER under the weak binder (names with the suffix `W`, so that they do not
clash with the quasistrict definitions). Every cell of the chains exists in the weak class: `assocCounit`, `middleTwoUnitor`,
`leftTwoUnitor` (`Weak/Basic.lean`), `trComp₁₂` (`NecklaceMoves.lean`), `braidUnitZetaIso` (`BraidingLeftUnitor.lean`),
`braidUnitUIso` (`BraidingUnit.lean`), `lunitNat`, `leftTwoUnitorAssocInv` (`ShadowRearrangementUpper.lean`), `hexRVar₁`, `hexSVar₁`
(`Weak/Braided.lean`).

Source of the statements: no document states them for Stay's definition; they hold by the coherence theorem for braided monoidal
bicategories (Gurski, *Loop spaces, and coherence for monoidal and braided monoidal bicategories*, Corollary 26 — NOT cited as a
proof: the blocked class). Their proofs, directly from Stay's axioms, belong to the modules of G3's nodes, not to this one.
No datum; no triangle 2-cell; no syllepsis.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

noncomputable section

/-- The quasistrict `braidNatLunitSplit` under the weak binder, letter for letter: `b_{(U_Z, L_T)}` written through the unit — the
counit of `a_{Z,I,T}` inserted; `μ_{Z,T}⁻¹` turns `a ⊙ (U_Z ⊗ L_T)` into `R_Z ⊗ U_T`; `ζ_Z⁻¹ ⊗ U_T` splits `R_Z` into `b_{Z,I} ⊙ L_Z`;
`λ_{Z,T}` turns `L_Z ⊗ U_T` into `a ⊙ L_{Z⊗T}`; `L_{b_{Z,T}}⁻¹` moves `L` past the crossing; `λ'_{T,Z}⁻¹` splits `L_{T⊗Z}` into
`a• ⊙ (L_T ⊗ U_Z)`; `R̂(Z,I,T)⁻¹` merges the five letters into `b_{Z,I⊗T}`. -/
def braidNatLunitSplitW (Z T : B) :
    (𝟙 Z ⊗ₘ lunit T) ≫ braid Z T ≅ braid Z (unitObj B ⊗ T) ≫ (lunit T ⊗ₘ 𝟙 Z) :=
  whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (assocCounit Z (unitObj B) T).symm (𝟙 Z ⊗ₘ lunit T) ≪≫ α_ _ _ _)
      (braid Z T) ≪⊗≫
    whiskerLeftIso (assocInv Z (unitObj B) T) (whiskerRightIso (middleTwoUnitor Z T).symm (braid Z T)) ≪⊗≫
    whiskerLeftIso (assocInv Z (unitObj B) T)
      (whiskerRightIso (trComp₁₂ (braidUnitZetaIso Z).symm T) (braid Z T)) ≪⊗≫
    whiskerLeftIso (assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T))
      (whiskerRightIso (leftTwoUnitor Z T) (braid Z T)) ≪⊗≫
    whiskerLeftIso (assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T)
      (lunitNat (braid Z T)).symm ≪⊗≫
    whiskerLeftIso (assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫
        (𝟙 (unitObj B) ⊗ₘ braid Z T))
      (leftTwoUnitorAssocInv T Z).symm ≪⊗≫
    whiskerRightIso (hexRVar₁ Z (unitObj B) T).symm (lunit T ⊗ₘ 𝟙 Z)

/-- **(Ξ₃), the pseudonaturality of the braiding at the left unitor of its second variable, weak** (a proposition; NOT proved; the
weak twin of `braidNat_lunit`): `b_{(U_Z, L_T)} = braidNatLunitSplitW Z T`, 2-cells
`(U_Z ⊗ L_T) ⊙ b_{Z,T} ⟹ b_{Z,I⊗T} ⊙ (L_T ⊗ U_Z)` — the unit cell `ζ_Z` through the hexagon `R̂(Z,I,T)` at the unit in the MIDDLE.
No datum; no triangle 2-cell; no syllepsis (a statement of the braided structure). -/
def BraidNatLunitWeak (Z T : B) : Prop :=
  braidNat (𝟙 Z) (lunit T) = braidNatLunitSplitW Z T

/-- The quasistrict `braidNatLunitFirstSplit` under the weak binder, letter for letter: `b_{(L_Z, U_W)}` written through `u_W` and the
hexagon `Ŝ(I,Z,W)` — `λ_{Z,W}`, `L_{b_{Z,W}}⁻¹`, `λ'_{W,Z}⁻¹`, `u_W⁻¹ ⊗ U_Z`, `μ_{W,Z}`, `Ŝ(I,Z,W)⁻¹` (the mirror of `braidNatRunitSplitW`). -/
def braidNatLunitFirstSplitW (Z W : B) :
    (lunit Z ⊗ₘ 𝟙 W) ≫ braid Z W ≅ braid (unitObj B ⊗ Z) W ≫ (𝟙 W ⊗ₘ lunit Z) :=
  whiskerRightIso (leftTwoUnitor Z W) (braid Z W) ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Z W) (lunitNat (braid Z W)).symm ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Z W ≫ (𝟙 (unitObj B) ⊗ₘ braid Z W)) (leftTwoUnitorAssocInv W Z).symm ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Z W ≫ (𝟙 (unitObj B) ⊗ₘ braid Z W) ≫ assocInv (unitObj B) W Z)
      (trComp₁₂ (braidUnitUIso W).symm Z) ≪⊗≫
    whiskerLeftIso (assoc (unitObj B) Z W ≫ (𝟙 (unitObj B) ⊗ₘ braid Z W) ≫ assocInv (unitObj B) W Z ≫
        (braid (unitObj B) W ⊗ₘ 𝟙 Z))
      (middleTwoUnitor W Z) ≪⊗≫
    whiskerRightIso (hexSVar₁ (unitObj B) Z W).symm (𝟙 W ⊗ₘ lunit Z)

/-- **(Ξ₄), the pseudonaturality of the braiding at the left unitor of its first variable, weak** (a proposition; NOT proved; the
weak twin of `braidNat_lunitFirst`): `b_{(L_Z, U_W)} = braidNatLunitFirstSplitW Z W`, 2-cells
`(L_Z ⊗ U_W) ⊙ b_{Z,W} ⟹ b_{I⊗Z,W} ⊙ (U_W ⊗ L_Z)` — the unit cell `u_W` through the hexagon `Ŝ(I,Z,W)` at the unit FIRST.
No datum; no triangle 2-cell; no syllepsis. -/
def BraidNatLunitFirstWeak (Z W : B) : Prop :=
  braidNat (lunit Z) (𝟙 W) = braidNatLunitFirstSplitW Z W

end

end Cattrace.BraidedMonoidalBicategory
