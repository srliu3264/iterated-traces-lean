import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSrc
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHubAbstract
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (CURL-HUB) proved: the corner cell `curl` of the saddle exchange through the event-free cell `Ω`

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand SXD, successor of hand SXB, 2026-12-02). The third is
`sxCurlHub d P M : SXCurlHub d P M`. (CURL-HUB) is the proposition `SXCurlHub d P M` of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHub`, unchanged: the cell `sxCurlFr d P M`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame`; the corner cell `curl` between the half-frame forms) is `t` behind
`𝖯`, then `Ω = sxOmega d P M` between `ev₂ = sxCoHd d` and `tl₂ = sxCoTl d`, then `t′⁻¹` before `𝖯*`, with the associators written out.
With (CURL-BOX) — `sxCurlBox`, `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlBox` — it gives the corner (CURL)
`SXCurl d P M` of the frame of the saddle exchange (SX) by `sxCurl_of_hub`; (SX) is the proposition `SaddleExchange d M P` of the
statement module (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements`).

## The cells

`A` is a 0-cell with 2-dualizable data `d`, `A* = d.dual`, `C = d.coev`, `C* = d.coevDual`, and `P`, `M : A ⟶ A` are the two boxes;
`X = A* ⊗ A`; `b` is the braiding, `b′ = b_{A*,A}`, `U` an identity 1-cell, `ν` the syllepsis; `F_P = genSink d P`, `G_M = genSource d M`,
`K′ = sxK' d M`, `X_M = M ⊗ U_{A*}`. `t = sxT d P M`, `t′ = sxT' d P M`, `sxSinkSplit d P` and `K′` are cells of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`; `bigSqSinkPass d P` and `bigSqSrcNu d M` are cells of
`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`.

## The theorems

* `sxSinkPass_tensorLeft d P`: `bigSqSinkPass d P` under `U_A ⊗ −`, followed by the tensorators at `(U_{A*} ⊗ P, b′ ⊙ C*)` and at
  `(b′, C*)` inverted and by `whiskerNatLeft (𝟙 A) (braidNat (𝟙 A*) P)`, is the sink split `sxSinkSplit d P` followed by the tensorator
  `tensorLeftComp A (braid A* A) (P ⊗ₘ 𝟙 A*)` inverted. Proof: `SXHubAbstract.pseudo_snk_pass`
  (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlHubAbstract`) at the pseudofunctor `tensorLeft A`, with
  `tensorLeft_mapComp_eq` (`Cattrace.Bicategory.Monoidal.TensorWith`) and `whiskerNatLeft_id_hom`
  (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`).
* `sxSrcNu_tensorRight d M`: the tensorator at `(C, X_M)`, `bigSqSrcNu d M` under `− ⊗ U_A` and the tensorator at `(G_M, b′)` inverted
  are: `Cattrace.ZigzagBraided.zbSyllepsisRight A A* A` inverted (`ν_{A,A*}⁻¹ ⊗ U_A` inserted) behind `X_M ⊗ U_A`, the tensorator
  `tensorRightComp (M ⊗ₘ 𝟙 A*) (braid A A*) A`, and the tensorator `tensorRightComp C K′ A`. Proof: `SXHubAbstract.pseudo_src_nu` at the
  pseudofunctor `tensorRight A`, with `tensorRight_mapComp_eq` (`Cattrace.Bicategory.Monoidal.TensorWith`) and the definition of
  `Cattrace.ZigzagBraided.zbSyllepsisRight` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`).
* **(CURL-HUB)** `sxCurlHub d P M`: ONE application of `SXHubAbstract.curlhub_main` (any bicategory, one letter for every defined
  cell) at the cells of the two sides — each of its fourteen text hypotheses holds by `rfl` — and at six facts:
  the interchange cell is natural in the sink, at `bigSqSinkPass d P`: `blockInterchange_natural_right`
  (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`);
  the interchange cell at the composite sink `(U_{A*} ⊗ P) ⊙ (b′ ⊙ C*)`: `blockInterchange_comp_right`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp`);
  `sxSinkPass_tensorLeft d P`; `sxSrcNu_tensorRight d M`;
  N8, (PASS-src) at the box `P` and the source `G_M`: `sxPassSrc P (genSource d M)`
  (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSrc`; the proposition `SXPassSrc` of
  `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas`);
  the interchange cell at the composite `G_M = C ⊙ K′` in its first argument: `blockInterchange_comp_hom`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst`).

**The class.** The three theorems bind `SymmetricMonoidalBicategoryWeak`, with `d : TwoDualizableData A`. Landed cells: `tensorLeft`,
`tensorRight` (`Cattrace.Bicategory.Monoidal.TensorWith`); `tensorLeftComp`, `tensorRightComp`, `whiskerNatLeft`
(`Cattrace.Bicategory.Monoidal.Struct`).

**Source.** No document states it; (CURL-HUB) is a proposition of the proof of (SX), and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-- The cell `bigSqSinkPass` under `U_A ⊗ −`: `U_A ⊗ bigSqSinkPass`, the tensorators at `(U ⊗ P, b′ C*)` and `(b′, C*)` inverted
and `whiskerNatLeft U_A (braidNat U_{A*} P)` are the sink split `sxSinkSplit` and the tensorator at `(b′, X_P)` inverted.
The pseudofunctor `tensorLeft A` on a pasting (`SXHubAbstract.pseudo_snk_pass`). -/
theorem sxSinkPass_tensorLeft :
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (bigSqSinkPass d P))).hom ≫
        (tensorLeftComp A (𝟙 d.dual ⊗ₘ P) (braid d.dual A ≫ d.coevDual)).inv ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ◁ (tensorLeftComp A (braid d.dual A) d.coevDual).inv ≫
        (α_ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (𝟙 A ⊗ₘ braid d.dual A) (𝟙 A ⊗ₘ d.coevDual)).inv ≫
        (whiskerNatLeft (𝟙 A) (braidNat (𝟙 d.dual) P)).hom ▷ (𝟙 A ⊗ₘ d.coevDual) =
      (sxSinkSplit d P).hom ≫ (tensorLeftComp A (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).inv ▷ (𝟙 A ⊗ₘ d.coevDual) := by
  have h := SXHubAbstract.pseudo_snk_pass (tensorLeft A) (c := d.coevDual) (braidNat (𝟙 d.dual) P)
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at h
  have hn : (whiskerNatLeft (𝟙 A) (braidNat (𝟙 d.dual) P)).hom =
      (tensorLeftComp A (𝟙 d.dual ⊗ₘ P) (braid d.dual A)).hom ≫ (tensorLeft A).map₂ (braidNat (𝟙 d.dual) P).hom ≫
        (tensorLeftComp A (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).inv :=
    whiskerNatLeft_id_hom A (braidNat (𝟙 d.dual) P)
  rw [hn]
  exact h

/-- The cell `bigSqSrcNu` under `− ⊗ U_A`: the tensorator at `(C, X_M)`, `bigSqSrcNu ⊗ U_A`, the tensorator at `(G_M, b′)`
inverted — equal to "`ν_{A,A*}⁻¹ ⊗ U_A` inserted behind `X_M ⊗ U` (`Cattrace.ZigzagBraided.zbSyllepsisRight` inverted), the tensorators at
`(X_M, b)` and `(C, K′)`". The pseudofunctor `tensorRight A` on a pasting (`SXHubAbstract.pseudo_src_nu`). -/
theorem sxSrcNu_tensorRight :
    (tensorRightComp d.coev (M ⊗ₘ 𝟙 d.dual) A).hom ≫
        ((tensorFun B).map₂Iso (Iso.prod (bigSqSrcNu d M) (Iso.refl (𝟙 A)))).hom ≫
        (tensorRightComp (genSource d M) (braid d.dual A) A).inv =
      (d.coev ⊗ₘ 𝟙 A) ◁ ((ρ_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A)).inv ≫
          ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) ◁ (Cattrace.ZigzagBraided.zbSyllepsisRight A d.dual A).inv ≫
          (α_ ((M ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 A) (braid A d.dual ⊗ₘ 𝟙 A) (braid d.dual A ⊗ₘ 𝟙 A)).inv ≫
          (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) A).hom ▷ (braid d.dual A ⊗ₘ 𝟙 A)) ≫
        (α_ (d.coev ⊗ₘ 𝟙 A) (sxK' d M ⊗ₘ 𝟙 A) (braid d.dual A ⊗ₘ 𝟙 A)).inv ≫
        (tensorRightComp d.coev (sxK' d M) A).hom ▷ (braid d.dual A ⊗ₘ 𝟙 A) := by
  have h := SXHubAbstract.pseudo_src_nu (tensorRight A) (c := d.coev) (xm := M ⊗ₘ 𝟙 d.dual) (syllepsis A d.dual).inv
  simp only [tensorRight_mapComp_eq, tensorRight_mapId, Iso.symm_hom, Iso.symm_inv] at h
  have hν : (Cattrace.ZigzagBraided.zbSyllepsisRight A d.dual A).inv =
      ((tensorFun B).mapId (A ⊗ d.dual, A)).inv ≫ (tensorRight A).map₂ (syllepsis A d.dual).inv ≫
        (tensorRightComp (braid A d.dual) (braid d.dual A) A).inv := by
    simp only [Cattrace.ZigzagBraided.zbSyllepsisRight, Iso.trans_inv, Category.assoc]
    rfl
  rw [hν]
  exact h

/-- **(CURL-HUB)**: the cell `curl` between the half-frame forms (`sxCurlFr`) is the tail conversion `t` behind `𝖯`,
the event-free cell `Ω` between the stripped events, the head conversion `t′` inverted in front of `𝖯*`:
`SXHubAbstract.curlhub_main` at the landed lemmas (module docstring). -/
theorem sxCurlHub : SXCurlHub d P M :=
  SXHubAbstract.curlhub_main (fR := 𝟙 A ⊗ₘ genSink d P)
    (fR2 := 𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ P) ≫ (braid d.dual A ≫ d.coevDual)))
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (bigSqSinkPass d P)))
    (tensorLeftComp A (𝟙 d.dual ⊗ₘ P) (braid d.dual A ≫ d.coevDual)) (Cattrace.ZigzagBraided.zpAssocIdLeft A d.dual P)
    (blockInterchange d.coev P) (lunitInvNaturality P) (runitNat M)
    (blockInterchange M (braid d.dual A ≫ d.coevDual)) (Cattrace.ZigzagBraided.zpAssocIdRight M d.dual A)
    (tensorRightComp d.coev (M ⊗ₘ 𝟙 d.dual) A) ((tensorFun B).map₂Iso (Iso.prod (bigSqSrcNu d M) (Iso.refl (𝟙 A))))
    (tensorRightComp (genSource d M) (braid d.dual A) A) (tensorLeftComp A (braid d.dual A) d.coevDual)
    (Cattrace.ZigzagBraided.zbSnk d.coevDual) (Cattrace.ZigzagBraided.zbTheta d.dual A A) (Cattrace.ZigzagBraided.zbSrc (genSource d M))
    (blockInterchange M (genSink d P)) (blockInterchange M ((𝟙 d.dual ⊗ₘ P) ≫ (braid d.dual A ≫ d.coevDual)))
    (blockInterchange M (𝟙 d.dual ⊗ₘ P)) (sxSinkSplit d P) (tensorLeftComp A (braid d.dual A) (P ⊗ₘ 𝟙 d.dual))
    (whiskerNatLeft (𝟙 A) (braidNat (𝟙 d.dual) P)) (assocUnit A d.dual A) (Cattrace.ZigzagBraided.zbSyllepsisRight A d.dual A)
    (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) A) (blockInterchange (sxK' d M) P)
    (braidNat (𝟙 (d.dual ⊗ A)) P) (tensorRightComp d.coev (sxK' d M) A) (blockInterchange (genSource d M) P)
    (sxBoxHeadUp P (genSource d M))
    (bigSqZigSplit d (genSink d P)) (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqSinkPass d P)) (Cattrace.ZigzagBraided.passLoHead P d.coev)
    (Cattrace.ZigzagBraided.passLoSnk P d.coev (braid d.dual A ≫ d.coevDual)) (Cattrace.ZigzagBraided.passLoTail (braid d.dual A ≫ d.coevDual) M)
    (Cattrace.ZigzagBraided.passLoSrc d.coev (braid d.dual A ≫ d.coevDual) M)
    (Cattrace.ZigzagBraided.zbLoMapSrcIso (bigSqSrcNu d M) (braid d.dual A ≫ d.coevDual)) (Cattrace.ZigzagBraided.zbMid d.coevDual)
    (Cattrace.ZigzagBraided.zigzagBraided (genSource d M) d.coevDual) (bigSqZigUpSplit d (genSource d M))
    (sxBoxTail (genSink d P) M) (sxT d P M) (sxOmega d P M) (sxT' d P M)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (MonoidalBicategory.blockInterchange_natural_right M (bigSqSinkPass d P).hom)
    (MonoidalBicategory.blockInterchange_comp_right M (𝟙 d.dual ⊗ₘ P) (braid d.dual A ≫ d.coevDual))
    (sxSinkPass_tensorLeft d P) (sxSrcNu_tensorRight d M) (sxPassSrc P (genSource d M))
    (MonoidalBicategory.blockInterchange_comp_hom d.coev (sxK' d M) P)

end TwoDualizableData

end Cattrace
