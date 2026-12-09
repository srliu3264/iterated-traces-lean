import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyFrame

/-! # XiRAssemblyChain — the γ₁ chain of the right Ξ in the frame: the eight station isos of `gamma1Xi`

G3 worker a0426, 2026-10-27 (split out of XiRAssembly v1). `xra_gE3 … xra_gA` are the parts E3⁻¹ … A⁻¹ of `tenStrandBraidCompatInv.symm` as
isos `xiRWordA tenWordJ ≅ xiRWordA tenWordAfterE2 ≅ … ≅ xiRWordA tenWordAfterA ≅ xiRWordA tenWordC2` (through `xra_frameIso`), their composite
`xra_gammaChain`, and `xra_gammaChain_eq : xra_gammaChain = xra_frameIso tenStrandBraidCompat`. Axioms: standard + the bookkeeping node inherited
from `tenStrandBraidCompat`. -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ## The γ₁ chain in the frame: the eight station isos of `gamma1Xi` -/

/-- Station iso E3⁻¹: `tenWordJ → tenWordAfterE2` (beta2's 8-part split, the C5 jumps' partner in C4). -/
def xra_gE3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordAfterE2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (tenStrandBraidCompatE3 A d.dual A d.dual A d.dual A d.dual d.dual A).symm

/-- Station iso E2⁻¹: `tenWordAfterE2 → tenWordAfterE1` (beta4, jEb's crossings). -/
def xra_gE2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterE2 A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordAfterE1 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (tenStrandBraidCompatE2 A d.dual A d.dual A d.dual A d.dual d.dual A).symm

/-- Station iso E1⁻¹: `tenWordAfterE1 → tenWordAfterD2` (beta1's hexagon splits against G2a, G2b). -/
def xra_gE1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterE1 A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordAfterD2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (tenStrandBraidCompatE1 A d.dual A d.dual A d.dual A d.dual d.dual A).symm

/-- Station iso D2⁻¹: `tenWordAfterD2 → tenWordAfterD1` (D7: ν⁻¹_{8,9} creates G1 ⊙ ⟦9▷8⟧; K3). -/
def xra_gD2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterD2 A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordAfterD1 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (tenStrandBraidCompatD2 A d.dual A d.dual A d.dual A d.dual d.dual A).symm

/-- Station iso D1⁻¹: `tenWordAfterD1 → tenWordAfterC` (the merges into s5, s8; K2, K3). -/
def xra_gD1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterD1 A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordAfterC A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (tenStrandBraidCompatD1 A d.dual A d.dual A d.dual A d.dual d.dual A).symm

/-- Station iso C⁻¹: `tenWordAfterC → tenWordAfterB` (C4: ν⁻¹_{7,9} and the merges into s4, s6; the K5b∪K4' union). -/
def xra_gC (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterC A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordAfterB A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (tenStrandBraidCompatC A d.dual A d.dual A d.dual A d.dual d.dual A).symm

/-- Station iso B⁻¹: `tenWordAfterB → tenWordAfterA` (B2: ν⁻¹_{7,3} and the merges into s2, s3; K4). -/
def xra_gB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterB A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordAfterA A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (tenStrandBraidCompatB A d.dual A d.dual A d.dual A d.dual d.dual A).symm

/-- Station iso A⁻¹: `tenWordAfterA → tenWordC2` (A5⁻¹: ν⁻¹_{3,4} and the (3 4)–(5 6 7) hexagons; K5a, the rebr tail). -/
def xra_gA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterA A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (tenStrandBraidCompatA A d.dual A d.dual A d.dual A d.dual d.dual A).symm

/-- The γ₁ chain in the frame: the eight station isos composed, `xiRWordA tenWordJ ≅ xiRWordA tenWordC2`. -/
def xra_gammaChain (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_gE3 d M N P ≪≫ xra_gE2 d M N P ≪≫ xra_gE1 d M N P ≪≫ xra_gD2 d M N P ≪≫ xra_gD1 d M N P ≪≫ xra_gC d M N P ≪≫
    xra_gB d M N P ≪≫ xra_gA d M N P

/-- The chain of the eight station isos is `tenStrandBraidCompat` in the frame. -/
theorem xra_gammaChain_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xra_gammaChain d M N P = xra_frameIso d M N P (tenStrandBraidCompat A d.dual A d.dual A d.dual A d.dual d.dual A) := by
  simp only [xra_gammaChain, xra_gE3, xra_gE2, xra_gE1, xra_gD2, xra_gD1, xra_gC, xra_gB, xra_gA, xra_frameIso_trans,
    tenStrandBraidCompat, tenStrandBraidCompatInv, Iso.trans_symm, Iso.trans_assoc]

end

end TwoDualizableData

end Cattrace
