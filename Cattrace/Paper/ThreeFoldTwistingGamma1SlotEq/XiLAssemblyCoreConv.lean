import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyBoxLadder
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_LadderB1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_Cores
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-! # `XiLAssemblyCoreConv`: the insertion-form conversions of the left Ξ core (v2 of `xla_core`), part 3

DEFINITIONS MODULE (G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreConv`;
prefix `xlc_`; 0 sorry). The ladders carry `E*_8`'s source as `xL_srcIns d = srcTop A d.evDual : A ⟶ A ⊗ (A* ⊗ A)` on the hole (the pair
APPENDED to `ccA`, `Obj.hom`: identities on the other strands, the bundle `Zb` as one block), and the box `P` as `xla_boxIns d P : Zb ⟶ Zb`;
G4's words carry `E*_8` as `srcIns R d.evDual = lunitInv R ≫ (evDual ⊗ₘ 𝟙 R) ≫ assoc` (the pair PREPENDED to the rest `R`, ten strands right-nested)
and `P` as `𝟙 A ⊗ₘ (𝟙 A* ⊗ₘ (P ⊗ₘ 𝟙 R))` on strand 3 (target) resp. 7 (source). The four conversions below identify the two forms, re-nested by the
bracketing words `xL_rIn`/`xL_rOut` of `XiCoreL_Cores` (`(xL_rOut …).eval = srcNest A A* A R₇`, `(xL_rIn …).eval` = `srcNestInv` under four strands):
* generic cores `xlc_nestSrc W S R : (srcTop W S ⊗ₘ 𝟙 R) ≫ srcNest W z₁ z₂ R ≅ 𝟙 W ⊗ₘ srcIns R S` and `xlc_unnestSrc` (its `srcNestInv` twin) — the
  tensorator (`tensorRightComp`, `tensorLeftComp₃`), the naturality of `a`/`a•` at `(𝟙, S, 𝟙)`, the unit triangles `lunitInvTensorIso`/`runitInvTensorIso`
  and `assocUnit`;
* `xlc_srcConvT` (E8 at the target of the braid block, strand 1 of 8), `xlc_srcConvS` (at the source, strand 5), `xlc_boxConvT`, `xlc_boxConvS` (P likewise;
  `assocNat`/`assocInvNat` at `(𝟙, 𝟙 ⊗ P, 𝟙)` and `(𝟙, P, 𝟙)`), with `Obj.homIdIso` for the hole-free rests.
Used by `xlc_carryT` (XiLAssemblyCoreCarry): the carry of E8 and P in transport form, generic in the hole word. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **Nesting a source** (generic): the pair `S` appended to the strand `W` and re-nested with the rest `R` is `S` prepended to `R` under `W`. -/
def xlc_nestSrc (W : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (R : B) :
    (srcTop W S ⊗ₘ 𝟙 R) ≫ srcNest W z₁ z₂ R ≅ 𝟙 W ⊗ₘ srcIns R S :=
  whiskerRightIso (tensorRightComp (runitInv W) (𝟙 W ⊗ₘ S) R).symm (srcNest W z₁ z₂ R) ≪⊗≫
    whiskerLeftIso (runitInv W ⊗ₘ 𝟙 R) (whiskerRightIso (assocNat (𝟙 W) S (𝟙 R)) (𝟙 W ⊗ₘ assoc z₁ z₂ R)) ≪⊗≫
    whiskerRightIso (lunitInvTensorIso W R).symm ((𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 R)) ≫ (𝟙 W ⊗ₘ assoc z₁ z₂ R)) ≪⊗≫
    tensorLeftComp₃ W (lunitInv R) (S ⊗ₘ 𝟙 R) (assoc z₁ z₂ R)

/-- **Un-nesting a source** (generic): `S` prepended to the rest `R` under `W`, then `srcNestInv`, is `S` appended to `W`. -/
def xlc_unnestSrc (W : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (R : B) :
    (𝟙 W ⊗ₘ srcIns R S) ≫ srcNestInv W z₁ z₂ R ≅ srcTop W S ⊗ₘ 𝟙 R :=
  whiskerRightIso (tlComp₁₃ W (Iso.refl (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R))) (srcNestInv W z₁ z₂ R) ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 R))
      (whiskerRightIso (tlComp₂₁ W (assocUnit z₁ z₂ R).symm ≪≫ (tensorFun B).mapId (W, (z₁ ⊗ z₂) ⊗ R)) (assocInv W (z₁ ⊗ z₂) R))) ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ lunitInv R) (assocInvNat (𝟙 W) S (𝟙 R)) ≪⊗≫
    whiskerRightIso (runitInvTensorIso W R).symm ((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 R) ≪⊗≫
    tensorRightComp (runitInv W) (𝟙 W ⊗ₘ S) R

/-! ## The slot's hole words' common endpoints and the hole-free rests -/

/-- The hole source of the slot's hole words `xL_A1W0`, `xL_B1W0`: `A A* A A* [ccA] A* A* A`. -/
abbrev xlc_sw (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom none).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))

/-- The hole target of the slot's hole words: `[ccA] A* A A* A A* A A*`. -/
abbrev xlc_tw (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom none).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))

/-- The hole-free rest after `ccA` at the target (seven strands), as a hole word. -/
abbrev xlc_R7w (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))

/-- The hole-free rest after `ccA` at the source (three strands: `ccA* ebA* ebA`), as a hole word. -/
abbrev xlc_R3w (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))

/-- The seven-strand rest as a 0-cell. -/
abbrev xlc_R7 (d : TwoDualizableData A) : B := d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))

/-- The three-strand rest as a 0-cell. -/
abbrev xlc_R3 (d : TwoDualizableData A) : B := d.dual ⊗ (d.dual ⊗ A)

/-- `Obj.hom` of the hole-free rest (a tensor of identities, the same for every carried 1-cell) is the identity. -/
def xlc_idR7 (d : TwoDualizableData A) : (xlc_R7w d).hom (xL_srcIns d) ≅ 𝟙 (xlc_R7 d) := Obj.homIdIso A (xlc_R7w d)

def xlc_idR3 (d : TwoDualizableData A) : (xlc_R3w d).hom (xL_srcIns d) ≅ 𝟙 (xlc_R3 d) := Obj.homIdIso A (xlc_R3w d)

def xlc_idR7box (d : TwoDualizableData A) (P : A ⟶ A) : (xlc_R7w d).hom (xla_boxIns d P) ≅ 𝟙 (xlc_R7 d) :=
  Obj.homIdIso (A ⊗ (d.dual ⊗ A)) (xlc_R7w d)

def xlc_idR3box (d : TwoDualizableData A) (P : A ⟶ A) : (xlc_R3w d).hom (xla_boxIns d P) ≅ 𝟙 (xlc_R3 d) :=
  Obj.homIdIso (A ⊗ (d.dual ⊗ A)) (xlc_R3w d)

/-! ## The four conversions -/

/-- **(CT)** `E*_8` at the target of the braid block: the hole form re-nested by `xL_rOut` is G4's form `𝟙 A ⊗ₘ srcIns R₇ evDual`. -/
def xlc_srcConvT (d : TwoDualizableData A) :
    Obj.hom (xL_srcIns d) (xlc_tw d) ≫ (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval ≅ 𝟙 A ⊗ₘ srcIns (xlc_R7 d) d.evDual :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (xL_srcIns d)) (xlc_idR7 d))) (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval ≪≫
    xlc_nestSrc A d.evDual (xlc_R7 d)

/-- **(CS)** `E*_8` at the source of the braid block (strand 5 of 8): G4's form `𝟙⁴ ⊗ₘ (𝟙 A ⊗ₘ srcIns R₃ evDual)` followed by `xL_rIn` is the hole form. -/
def xlc_srcConvS (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcIns (xlc_R3 d) d.evDual))))) ≫ (xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval ≅
      Obj.hom (xL_srcIns d) (xlc_sw d) :=
  tlComp₃₁ A (tlComp₃₁ d.dual (tlComp₃₁ A (tlComp₃₁ d.dual
    (xlc_unnestSrc A d.evDual (xlc_R3 d) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (xL_srcIns d)) (xlc_idR3 d).symm)))))

/-- The core of (BT): `P` on the bundle through `srcNest` is `srcNest` then `P` on strand 3 (the naturality of `a` at `(𝟙, 𝟙 ⊗ P, 𝟙)` and `(𝟙, P, 𝟙)`). -/
def xlc_boxCoreT (d : TwoDualizableData A) (P : A ⟶ A) :
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ 𝟙 (xlc_R7 d)) ≫ srcNest A d.dual A (xlc_R7 d) ≅
      srcNest A d.dual A (xlc_R7 d) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (xlc_R7 d)))) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 A) (𝟙 d.dual ⊗ₘ P) (𝟙 (xlc_R7 d))) (𝟙 A ⊗ₘ assoc d.dual A (xlc_R7 d)) ≪⊗≫
    whiskerLeftIso (assoc A (d.dual ⊗ A) (xlc_R7 d)) (tlComp₂₂ A (assocNat (𝟙 d.dual) P (𝟙 (xlc_R7 d)))) ≪⊗≫
    Iso.refl _

/-- **(BT)** the box `P` at the target of the braid block: the hole form (on the bundle) re-nested by `xL_rOut` is `xL_rOut` then G4's `P` on strand 3. -/
def xlc_boxConvT (d : TwoDualizableData A) (P : A ⟶ A) :
    Obj.hom (xla_boxIns d P) (xlc_tw d) ≫ (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval ≅
      (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (xlc_R7 d)))) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (xla_boxIns d P)) (xlc_idR7box d P))) (xL_rOut (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval ≪≫
    xlc_boxCoreT d P

/-- The depth-4 core of (BS): `P` on strand 3 of the six strands `ccA e8A* e8A ccA* ebA* ebA` through `srcNestInv` is `P` on the bundle. -/
def xlc_boxCoreS (d : TwoDualizableData A) (P : A ⟶ A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (xlc_R3 d)))) ≫ (𝟙 A ⊗ₘ assocInv d.dual A (xlc_R3 d)) ≫ assocInv A (d.dual ⊗ A) (xlc_R3 d) ≅
      (𝟙 A ⊗ₘ assocInv d.dual A (xlc_R3 d)) ≫ assocInv A (d.dual ⊗ A) (xlc_R3 d) ≫ (xla_boxIns d P ⊗ₘ (xlc_R3w d).hom (xla_boxIns d P)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tlComp₂₂ A (assocInvNat (𝟙 d.dual) P (𝟙 (xlc_R3 d)))) (assocInv A (d.dual ⊗ A) (xlc_R3 d)) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ assocInv d.dual A (xlc_R3 d)) (assocInvNat (𝟙 A) (𝟙 d.dual ⊗ₘ P) (𝟙 (xlc_R3 d))) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ assocInv d.dual A (xlc_R3 d)) (whiskerLeftIso (assocInv A (d.dual ⊗ A) (xlc_R3 d))
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (xla_boxIns d P)) (xlc_idR3box d P).symm)))

/-- **(BS)** the box `P` at the source of the braid block (strand 7 of 10): G4's form followed by `xL_rIn` is `xL_rIn` then the hole form. -/
def xlc_boxConvS (d : TwoDualizableData A) (P : A ⟶ A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (xlc_R3 d)))))))) ≫ (xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval ≅
      (xL_rIn (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)).eval ≫ Obj.hom (xla_boxIns d P) (xlc_sw d) :=
  tlComp₃₃ A (tlComp₃₃ d.dual (tlComp₃₃ A (tlComp₃₃ d.dual (xlc_boxCoreS d P)))) ≪≫ (α_ _ _ _).symm

end

end TwoDualizableData

end Cattrace
