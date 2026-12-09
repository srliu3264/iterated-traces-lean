import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSink
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# `ZigScalarBoxSink c e s` from the five squares of the right scalar box

One theorem and one formal lemma, proved, no `sorry` (proved by SHEAF G4 hand RF2, 2026-12-02):

`TwoDualizableData.zigScalarBoxSink_of_squares c e s : ScalarBoxSqLunitInv A s → ScalarBoxSqBlock c A s → ScalarBoxSqAssoc A A' A s →
   ScalarBoxSqTensorLeft A e s → ScalarBoxSqRunit A s → ZigScalarBoxSink c e s`

for 1-cells `c : I ⟶ A ⊗ A'`, `e : A' ⊗ A ⟶ I` and a scalar `s : I ⟶ I`. The six propositions are those of their statement modules,
unchanged: `ZigScalarBoxSink` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigScalarBoxSink`: the right scalar box carried
out of the sink of the lower zigzag `Z(c, e) = L• ⊙ (c ⊗ U) ⊙ a ⊙ (U ⊗ e) ⊙ R` and through the zigzag is the sink 2-cell
`bigSqSinkScalar e s` followed by `Cattrace.ScalarBox.zigScalar c e s`; "(F2)" in the declaration docstrings) and the five squares of
`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares` (the centrality of the box at each of the five factors of the
zigzag is the structural naturality cell of that factor at the box, between two readings `Cattrace.ScalarBox.scalarBoxTensorLeft`).

## The proof

* The centrality of the box at `Z(c, e) = L• ⊙ ((c ⊗ U) ⊙ (a ⊙ ((U ⊗ e) ⊙ R)))` is the pasting of the centrality cells at the five
  factors: `Cattrace.ScalarBox.scalarBoxNat_comp`, four times (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit`).
* The cells of the statement are unfolded to their texts: `Cattrace.ZigzagBraided.passLoSnk`, `Cattrace.ZigzagBraided.passLoHead`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`), `Cattrace.ScalarBox.zigScalar`
  (`Cattrace.Bicategory.Monoidal.ScalarBox`), `boxOfRunit` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`) and
  `bigSqSinkScalar` (`Cattrace.Paper.UmbraSquareBWeak.ScalarBoxSquareTrade`).
* The sink 2-cell `bigSqSinkScalar e s` under `U_A ⊗ −` is written through the tensorators by the landed `map₂_id_mkHom_comp`
  (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`) and the naturality of the tensorator `tensorLeftComp` in its two 1-cells:
  `DualPair.tensorLeftComp_natural_left` (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`), `tensorLeftComp_inv_natural_right`
  (`Cattrace.Bicategory.Monoidal.TensoratorUnitCells`).
* The formal lemma `zigScalarBoxSink_assembly_abs` (any bicategory, one letter per cell) rewrites each square once, in the order of the
  zigzag.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which the six propositions are typed; the formal lemma holds
in any bicategory. No braiding cell and no syllepsis occur.

## The consumer

`TwoDualizableData.zigScalarBoxSink` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSinkTargetClosed`) applies it to the
five squares, each a theorem.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- The assembly of `ZigScalarBoxSink` (any bicategory): the centrality `SZ` of a box at a five-fold composite is the pasting of the
centrality cells at the factors (`hC1`–`hC4`); each of them is a structural cell between two readings of the box (`hQ1`–`hQ5`); the middle
structural cell is the sink 2-cell `kk` between two tensorators (`hK`);
`pls`, `Zk`, `zs` are the texts of the three cells of `ZigScalarBoxSink`. -/
theorem zigScalarBoxSink_assembly_abs {B' : Type u} [Bicategory.{w, v} B'] {A0 IA AAA AAA' AI : B'}
    {Li : A0 ⟶ IA} {cA : IA ⟶ AAA} {a : AAA ⟶ AAA'} {ue ueb ues : AAA' ⟶ AI} {R : AI ⟶ A0}
    {sb0 : A0 ⟶ A0} {sb1 u1 : IA ⟶ IA} {sb2 u2 : AAA ⟶ AAA} {sb3 u3 u3' : AAA' ⟶ AAA'} {sb4 u4 us : AI ⟶ AI}
    {S0 : sb0 ≫ Li ⟶ Li ≫ sb1} {S1 : sb1 ≫ cA ⟶ cA ≫ sb2} {S2 : sb2 ≫ a ⟶ a ≫ sb3} {S3 : sb3 ≫ ue ⟶ ue ≫ sb4}
    {S4 : sb4 ≫ R ⟶ R ≫ sb0}
    {SW3 : sb3 ≫ (ue ≫ R) ⟶ (ue ≫ R) ≫ sb0} {SW2 : sb2 ≫ (a ≫ (ue ≫ R)) ⟶ (a ≫ (ue ≫ R)) ≫ sb0}
    {SW1 : sb1 ≫ (cA ≫ (a ≫ (ue ≫ R))) ⟶ (cA ≫ (a ≫ (ue ≫ R))) ≫ sb0}
    {SZ : sb0 ≫ (Li ≫ (cA ≫ (a ≫ (ue ≫ R)))) ⟶ (Li ≫ (cA ≫ (a ≫ (ue ≫ R)))) ≫ sb0}
    {t1 : u1 ⟶ sb1} {t2 : u2 ⟶ sb2} {t3 : u3' ⟶ sb3} {t3i : u3 ⟶ u3'} {t4 : u4 ⟶ sb4}
    {lin : sb0 ≫ Li ⟶ Li ≫ u1} {bi : u1 ≫ cA ⟶ cA ≫ u2} {zp : u2 ≫ a ⟶ a ≫ u3} {K : u3' ≫ ue ⟶ ue ≫ u4}
    {un : u4 ⟶ us} {bx : us ≫ R ⟶ R ≫ sb0}
    (tlcb : u3 ≫ ue ≅ ueb) (tlcs : ue ≫ us ≅ ues) {kk : ueb ⟶ ues}
    (pls : sb0 ≫ (Li ≫ (cA ≫ (a ≫ (ue ≫ R)))) ≅ Li ≫ (cA ≫ (a ≫ (ueb ≫ R))))
    {Zk : Li ≫ (cA ≫ (a ≫ (ueb ≫ R))) ⟶ Li ≫ (cA ≫ (a ≫ (ues ≫ R)))}
    {zs : Li ≫ (cA ≫ (a ≫ (ues ≫ R))) ⟶ (Li ≫ (cA ≫ (a ≫ (ue ≫ R)))) ≫ sb0}
    (hC1 : SZ = (α_ sb0 Li (cA ≫ (a ≫ (ue ≫ R)))).inv ≫ S0 ▷ (cA ≫ (a ≫ (ue ≫ R))) ≫
      (α_ Li sb1 (cA ≫ (a ≫ (ue ≫ R)))).hom ≫ Li ◁ SW1 ≫ (α_ Li (cA ≫ (a ≫ (ue ≫ R))) sb0).inv)
    (hC2 : SW1 = (α_ sb1 cA (a ≫ (ue ≫ R))).inv ≫ S1 ▷ (a ≫ (ue ≫ R)) ≫ (α_ cA sb2 (a ≫ (ue ≫ R))).hom ≫
      cA ◁ SW2 ≫ (α_ cA (a ≫ (ue ≫ R)) sb0).inv)
    (hC3 : SW2 = (α_ sb2 a (ue ≫ R)).inv ≫ S2 ▷ (ue ≫ R) ≫ (α_ a sb3 (ue ≫ R)).hom ≫ a ◁ SW3 ≫
      (α_ a (ue ≫ R) sb0).inv)
    (hC4 : SW3 = (α_ sb3 ue R).inv ≫ S3 ▷ R ≫ (α_ ue sb4 R).hom ≫ ue ◁ S4 ≫ (α_ ue R sb0).inv)
    (hQ1 : S0 = lin ≫ Li ◁ t1)
    (hQ2 : t1 ▷ cA ≫ S1 = bi ≫ cA ◁ t2)
    (hQ3 : t2 ▷ a ≫ S2 = zp ≫ a ◁ (t3i ≫ t3))
    (hQ4 : t3 ▷ ue ≫ S3 = K ≫ ue ◁ t4)
    (hQ5 : t4 ▷ R ≫ S4 = un ▷ R ≫ bx)
    (hK : tlcb.hom ≫ kk ≫ tlcs.inv = t3i ▷ ue ≫ K ≫ ue ◁ un)
    (hpls : pls.hom = 𝟙 _ ⊗≫ lin ▷ (cA ≫ (a ≫ (ue ≫ R))) ⊗≫ Li ◁ (bi ▷ (a ≫ (ue ≫ R))) ⊗≫
      Li ◁ (cA ◁ (zp ▷ (ue ≫ R))) ⊗≫ Li ◁ (cA ◁ (a ◁ (tlcb.hom ▷ R))) ⊗≫ 𝟙 _)
    (hZk : Zk = Li ◁ (cA ◁ (a ◁ (kk ▷ R))))
    (hzs : zs = 𝟙 _ ⊗≫ Li ◁ (cA ◁ (a ◁ (tlcs.inv ▷ R))) ⊗≫ Li ◁ (cA ◁ (a ◁ (ue ◁ bx))) ⊗≫ 𝟙 _) :
    pls.inv ≫ SZ = Zk ≫ zs := by
  rw [Iso.inv_comp_eq]
  subst hC1 hC2 hC3 hC4 hZk hzs
  rw [hpls]
  calc _ = 𝟙 _ ⊗≫ S0 ▷ (cA ≫ (a ≫ (ue ≫ R))) ⊗≫ Li ◁ (S1 ▷ (a ≫ (ue ≫ R))) ⊗≫ Li ◁ (cA ◁ (S2 ▷ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ (a ◁ (S3 ▷ R))) ⊗≫ Li ◁ (cA ◁ (a ◁ (ue ◁ S4))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ lin ▷ (cA ≫ (a ≫ (ue ≫ R))) ⊗≫ Li ◁ ((t1 ▷ cA ≫ S1) ▷ (a ≫ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ (S2 ▷ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ (a ◁ (S3 ▷ R))) ⊗≫ Li ◁ (cA ◁ (a ◁ (ue ◁ S4))) ⊗≫ 𝟙 _ := by
        rw [hQ1]; bicategory
    _ = 𝟙 _ ⊗≫ lin ▷ (cA ≫ (a ≫ (ue ≫ R))) ⊗≫ Li ◁ (bi ▷ (a ≫ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ ((t2 ▷ a ≫ S2) ▷ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ (a ◁ (S3 ▷ R))) ⊗≫ Li ◁ (cA ◁ (a ◁ (ue ◁ S4))) ⊗≫ 𝟙 _ := by
        rw [hQ2]; bicategory
    _ = 𝟙 _ ⊗≫ lin ▷ (cA ≫ (a ≫ (ue ≫ R))) ⊗≫ Li ◁ (bi ▷ (a ≫ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ (zp ▷ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ (a ◁ ((t3i ▷ ue ≫ (t3 ▷ ue ≫ S3)) ▷ R))) ⊗≫ Li ◁ (cA ◁ (a ◁ (ue ◁ S4))) ⊗≫ 𝟙 _ := by
        rw [hQ3]; bicategory
    _ = 𝟙 _ ⊗≫ lin ▷ (cA ≫ (a ≫ (ue ≫ R))) ⊗≫ Li ◁ (bi ▷ (a ≫ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ (zp ▷ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ (a ◁ ((t3i ▷ ue ≫ K) ▷ R))) ⊗≫ Li ◁ (cA ◁ (a ◁ (ue ◁ (t4 ▷ R ≫ S4)))) ⊗≫ 𝟙 _ := by
        rw [hQ4]; bicategory
    _ = 𝟙 _ ⊗≫ lin ▷ (cA ≫ (a ≫ (ue ≫ R))) ⊗≫ Li ◁ (bi ▷ (a ≫ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ (zp ▷ (ue ≫ R))) ⊗≫
          Li ◁ (cA ◁ (a ◁ ((t3i ▷ ue ≫ K ≫ ue ◁ un) ▷ R))) ⊗≫ Li ◁ (cA ◁ (a ◁ (ue ◁ bx))) ⊗≫ 𝟙 _ := by
        rw [hQ5]; bicategory
    _ = _ := by
        rw [← hK]; bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(F2) from its five squares**: `ZigScalarBoxSink c e s` from the centrality squares of the scalar box at `L•_A`, `c ⊗ U_A`,
`a_{A,A',A}`, `U_A ⊗ e`, `R_A`. Steps: `Cattrace.ScalarBox.scalarBoxNat_comp` (four times), the texts of `Cattrace.ZigzagBraided.passLoSnk`, `Cattrace.ZigzagBraided.passLoHead`,
`Cattrace.ScalarBox.zigScalar`, `boxOfRunit`, `bigSqSinkScalar`; `map₂_id_mkHom_comp`, `DualPair.tensorLeftComp_natural_left`,
`tensorLeftComp_inv_natural_right`; `zigScalarBoxSink_assembly_abs`. -/
theorem zigScalarBoxSink_of_squares {A A' : B} (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B)
    (s : unitObj B ⟶ unitObj B)
    (h1 : ScalarBoxSqLunitInv A s) (h2 : ScalarBoxSqBlock c A s) (h3 : ScalarBoxSqAssoc A A' A s)
    (h4 : ScalarBoxSqTensorLeft A e s) (h5 : ScalarBoxSqRunit A s) :
    ZigScalarBoxSink c e s := by
  unfold ScalarBoxSqLunitInv at h1
  unfold ScalarBoxSqBlock at h2
  unfold ScalarBoxSqAssoc at h3
  unfold ScalarBoxSqTensorLeft at h4
  unfold ScalarBoxSqRunit at h5
  simp only [← Category.assoc] at h4
  unfold ZigScalarBoxSink
  refine zigScalarBoxSink_assembly_abs (tensorLeftComp A (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) e) (tensorLeftComp A e s)
    (Cattrace.ZigzagBraided.passLoSnk (Cattrace.ScalarBox.scalarBox (X := A) s) c e)
    (Cattrace.ScalarBox.scalarBoxNat_comp (lunitInv A) _ s) (Cattrace.ScalarBox.scalarBoxNat_comp (c ⊗ₘ 𝟙 A) _ s)
    (Cattrace.ScalarBox.scalarBoxNat_comp (assoc A A' A) _ s) (Cattrace.ScalarBox.scalarBoxNat_comp (𝟙 A ⊗ₘ e) (runit A) s)
    h1 h2 h3 h4 h5 ?hK ?hpls rfl ?hzs
  case hK =>
    have hL := MonoidalBicategory.DualPair.tensorLeftComp_natural_left A (Cattrace.ScalarBox.scalarBoxTensorLeft A' A s).hom e
    have hR := Cattrace.MonoidalBicategory.tensorLeftComp_inv_natural_right A e (Cattrace.ScalarBox.scalarBoxUnit s).hom
    simp only [bigSqSinkScalar, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    rw [← map₂_id_mkHom_comp, ← map₂_id_mkHom_comp]
    simp only [Category.assoc]
    rw [← reassoc_of% hL, hR]
  case hpls =>
    simp only [Cattrace.ZigzagBraided.passLoSnk, Cattrace.ZigzagBraided.passLoHead, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  case hzs =>
    simp only [Cattrace.ScalarBox.zigScalar, boxOfRunit, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory

end TwoDualizableData

end Cattrace
