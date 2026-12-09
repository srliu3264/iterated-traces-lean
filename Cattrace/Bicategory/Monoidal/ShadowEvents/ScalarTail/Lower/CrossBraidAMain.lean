import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAGlue
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxInterchange
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic

/-!
# The right scalar box across the braiding, first half: from the square of the braiding at the right unitor

One auxiliary theorem, one helper cell and one theorem with ONE hypothesis, proved, no `sorry` (proved by SHEAF G4 hand S1W,
2026-12-02). Generic at two 0-cells `A`, `A'` and a scalar `s : I ⟶ I`: no datum, no syllepsis cell, no triangle 2-cell of a duality.
The declaration docstrings call the theorem (A-w) — part (A) of the proof of the proposition `ScalarBoxCrossBraid`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid`, there called (Ξ)), whiskered — and its hypothesis (Ξ₁).

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `R_W` the right
unitor, `u_W : b_{I,W} ⊙ R_W ≅ L_W` the unit cell `braidUnitUIso W`. The right scalar box is `[s]_R^W = R•_W ⊙ (U_W ⊗ s) ⊙ R_W`
(`Cattrace.ScalarBox.scalarBox s`), central by `Cattrace.ScalarBox.scalarBoxNat g s` and read to the right of two strands by `Cattrace.ScalarBox.scalarBoxTensorLeft X Y s`
(`Cattrace.Bicategory.Monoidal.ScalarBox`); a bare block `U_W ⊗ s` next to `R_W` is a box behind it by `boxOfRunit W s`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`), and under `− ⊗ U_{A'}` by `boxOfRunitR A' A s`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxInterchange`).

* `whiskerNatRight_braidNat_id_id_iso_weak X Y G` — the pseudonaturality square of the braiding at two identities, tensored with a 1-cell
  `G : R ⟶ R'`, is the block interchange of `b_{X,Y}` and `G` between the two unit constraints of `⊗`:
  `whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) G = tensorIdLeft X Y G ▷ (b_{X,Y} ⊗ U_{R'}) ; blockInterchange (braid X Y) G ;
  (b_{X,Y} ⊗ U_R) ◁ (tensorIdLeft Y X G)⁻¹`, an equation of 2-isomorphisms.
* `crossKR A A' s : (R_A ⊗ U_{A'}) ⊙ ([s]_R^A ⊗ U_{A'}) ≅ (R_A ⊗ U_{A'}) ⊙ [s]_R^{A⊗A'}` — THE HELPER CELL: the box under `− ⊗ U_{A'}` behind
  `R_A ⊗ U_{A'}` is the box of the tensor object behind it. It is `crossKRw` of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAGlue` at: `boxOfRunitR A' A s`; `boxOfRunit (A ⊗ A') s`; the block
  `K_{A,A'} : R_A ⊗ U_{A'} ≅ a_{A,I,A'} ⊙ (U_A ⊗ b_{I,A'}) ⊙ a•_{A,A',I} ⊙ R_{A⊗A'}` (`middleTwoUnitor A A'`, `U_A ⊗ u_{A'}⁻¹`, the 2-unitor of `R` solved
  along the associator, inverted); the bare block carried through `a_{A,I,A'} ⊙ (U_A ⊗ b_{I,A'}) ⊙ a•_{A,A',I}` (`assocNat (𝟙 A) s (𝟙 A')`,
  `U_A ⊗ −` applied to `braidNat s (𝟙 A')`, `assocInvNat (𝟙 A) (𝟙 A') s`, `tensorIdLeft A A' s`).
* `crossBraidA A A' s : BraidNatRunitWeak A A' → …` — the box riding on `A` across the braiding (`braidNat [s]_R^A (𝟙 A')`), then read to
  the right of both strands (`Cattrace.ScalarBox.scalarBoxTensorLeft A' A s`), is `crossKR A A' s ▷ b_{A,A'}` followed by the centrality of the box
  at the braiding (`Cattrace.ScalarBox.scalarBoxNat (braid A A') s`); both sides whiskered on the left by `R_A ⊗ U_{A'}`, associators explicit:
  2-cells `(R_A ⊗ U_{A'}) ⊙ (([s]_R^A ⊗ U_{A'}) ⊙ b_{A,A'}) ⟹ (R_A ⊗ U_{A'}) ⊙ (b_{A,A'} ⊙ [s]_R^{A'⊗A})`.

**The class.** Typed over and binds `BraidedMonoidalBicategoryHexStructWeak`. The hypothesis of `crossBraidA` is the proposition
`BraidNatRunitWeak A A'` of `Cattrace.Bicategory.Monoidal.Weak.BraidingAtUnitor` (the pseudonaturality square of the braiding at the
right unitor of its first variable is its split chain); it is not proved here.

**Proof.** `crossBraidA` is one application of `crossA_applied`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAGlue`) with: the hypothesis unfolded (`braidNatRunitSplitW`);
`braidNat_natural` at the 2-cell `boxOfRunit A s` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`); `braidNat_tensorRightComp_hom`
twice (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`) with `squarePaste_hom`
(`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`); `braidNat_tensor_fst_left s A A'`
(`Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`: the modification axiom of the hexagon variation `Ŝ` at the scalar);
`whiskerNatRight_braidNat_id_id_iso_weak A A' s`; the unit square of the right box at the braiding, `boxOfRunit_scalarBoxNat (braid A A') s`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`); the mate square of the right box, `k16Rho_boxOfRunit`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc`). `whiskerNatRight_braidNat_id_id_iso_weak` is `braidNat_id_id_hom`
(`Cattrace.Bicategory.Monoidal.BraidingNaturality`) with `unitSwapIso_hom` (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`) and
`whiskerNatRight_unitSwapIso` (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`).

**Source.** No document states them; they are formal consequences of the hypothesis, of the pseudonaturality of the braiding and of
the modification axiom of the hexagon.

**The consumer.** `scalarBoxCrossBraid_of_runit` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBridge`) takes
`crossBraidA`, and `crossBraidB` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBMain`) is about the same helper cell
`crossKR`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The far move of the trivial crossing: `b_{(U_X,U_Y)} ⊗ G` is the block interchange of `b_{X,Y}` and `G` between the two unit
constraints of `⊗` (`braidNat_id_id_hom`, `whiskerNatRight_unitSwapIso`). -/
theorem whiskerNatRight_braidNat_id_id_iso_weak (X Y : B) {R R' : B} (G : R ⟶ R') :
    whiskerNatRight (braidNat (𝟙 X) (𝟙 Y)) G =
      whiskerRightIso (tensorIdLeft X Y G) (braid X Y ⊗ₘ 𝟙 R') ≪≫ blockInterchange (braid X Y) G ≪≫
        whiskerLeftIso (braid X Y ⊗ₘ 𝟙 R) (tensorIdLeft Y X G).symm := by
  have e : braidNat (𝟙 X) (𝟙 Y) =
      unitSwapIso ((tensorFun B).mapId (X, Y)) ((tensorFun B).mapId (Y, X)) (braid X Y) := by
    ext
    rw [braidNat_id_id_hom, unitSwapIso_hom]
  refine (congrArg (fun n => whiskerNatRight n G) e).trans ((whiskerNatRight_unitSwapIso _ _ _ _).trans ?_)
  ext
  simp [tensorIdLeft]

noncomputable section

/-- The helper cell `KRw` of part (A) of the bridge: the box `[s]_R^A ⊗ U_{A'}` behind `R_A ⊗ U_{A'}` is the box `[s]_R^{A⊗A'}` behind
it — `boxOfRunitR A' A s`⁻¹, the block `K` of the unit leaf's chain (`μ_{A,A'}`, `U_A ⊗ u_{A'}⁻¹`, `ρ_{A,A'}⁻¹` solved along `a`), the bare
block through `σ = a ⊙ (U_A ⊗ b_{I,A'}) ⊙ a•`, `boxOfRunit (A ⊗ A') s`, `K⁻¹`. -/
def crossKR (A A' : B) (s : unitObj B ⟶ unitObj B) :
    (runit A ⊗ₘ 𝟙 A') ≫ (scalarBox (X := A) s ⊗ₘ 𝟙 A') ≅ (runit A ⊗ₘ 𝟙 A') ≫ scalarBox (X := A ⊗ A') s :=
  crossKRw (boxOfRunitR A' A s) (boxOfRunit (A ⊗ A') s)
    (crossK (middleTwoUnitor A A') (tlComp₁₂ A (braidUnitUIso A').symm) (rightTwoUnitorAssocInv A A').symm)
    (crossSigmaS (assocNat (𝟙 A) s (𝟙 A')) (whiskerNatLeft (𝟙 A) (braidNat s (𝟙 A'))) (assocInvNat (𝟙 A) (𝟙 A') s)
      (tensorIdLeft A A' s))

/-- **(A-w)**: part (A) of the bridge of (Ξ), whiskered by `R_A ⊗ U_{A'}`, from the unit leaf (Ξ₁) at `(A, A')`. -/
theorem crossBraidA (A A' : B) (s : unitObj B ⟶ unitObj B) (h : BraidNatRunitWeak A A') :
    (runit A ⊗ₘ 𝟙 A') ◁ (braidNat (scalarBox (X := A) s) (𝟙 A')).hom ≫ (α_ _ _ _).inv ≫
        ((runit A ⊗ₘ 𝟙 A') ≫ braid A A') ◁ (scalarBoxTensorLeft A' A s).hom ≫ (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ (crossKR A A' s).hom ▷ braid A A' ≫ (α_ _ _ _).hom ≫
        (runit A ⊗ₘ 𝟙 A') ◁ (scalarBoxNat (braid A A') s).hom := by
  unfold BraidNatRunitWeak braidNatRunitSplitW at h
  have hnat := braidNat_natural (boxOfRunit A s).hom (𝟙 (𝟙 A'))
  have hN₁ := braidNat_tensorRightComp_hom (X := A') (𝟙 A ⊗ₘ s) (runit A)
  have hN₂ := braidNat_tensorRightComp_hom (X := A') (runit A) (scalarBox (X := A) s)
  have hS := braidNat_tensor_fst_left s A A'
  have hbI := whiskerNatRight_braidNat_id_id_iso_weak A A' s
  have hcR := boxOfRunit_scalarBoxNat (braid A A') s
  have hTL : k16Rho A' A s ≫ (boxOfRunit (A' ⊗ A) s).hom =
      (α_ _ _ _).hom ≫ assoc A' A (unitObj B) ◁ (boxOfRunitL A' A s).hom ≫ (α_ _ _ _).inv ≫
        (assoc A' A (unitObj B) ≫ (𝟙 A' ⊗ₘ runit A)) ◁ (scalarBoxTensorLeft A' A s).hom ≫
        (rightTwoUnitor A' A).inv ▷ scalarBox (X := A' ⊗ A) s := by
    rw [k16Rho_boxOfRunit]
    bicategory
  exact crossA_applied _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hnat hN₁ (squarePaste_hom _ _) hN₂ (squarePaste_hom _ _) rfl rfl h hS hbI rfl hcR rfl hTL

end

end BraidedMonoidalBicategory

end Cattrace
