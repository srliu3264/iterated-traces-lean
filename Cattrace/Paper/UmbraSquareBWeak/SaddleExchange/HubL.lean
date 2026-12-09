import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSnk
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubAbstract
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts

/-!
# (HUB-L): the cell `curl′` of the saddle exchange through the hub words

Two theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXD, 2026-12-02). (HUB-L) is the proposition
`Cattrace.TwoDualizableData.SXHubL d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub` (the statement module
of the hub form of the corner identity `SXCurl'`), for a 2-dualizable datum `d` on `A` and two boxes `P`, `M : A ⟶ A`. `sxHubL d P M` proves it.

## The cells

`A* = d.dual`, `X = A* ⊗ A`, `I = unitObj B`, `U_Y = 𝟙 Y`, `b_{Y,Z} = braid Y Z`, `b = b_{A,A*}`, `b′ = b_{A*,A}`, `E = d.ev : X ⟶ I`,
`E* = d.evDual : I ⟶ X`, `X_M = M ⊗ U_{A*}`, `L_A = lunit A`, `L•_A = lunitInv A`, `ν_{Y,Z} = syllepsis Y Z`; `𝖰 = d.splitQ`,
`𝖰* = d.splitQStar` are two half-frames. The cells of the statement module:

* the stripped events `ev = sxEvHd d = L•_A ⊙ (E* ⊗ U_A)` and `tl = sxEvTl d = (E ⊗ U_A) ⊙ L_A`, the hub words `T₀ = sxHubT d P M`,
  `S₀ = sxHubS d P M`;
* `open = sxOpenSrc d P M : hd ≅ ev ⊙ T₀` and `close = sxCloseSnk d P M : S₀ ⊙ tl ≅ tl′`;
* the event passes `srcE = sxSrcE d : 𝖰* ≅ ev ⊙ b_{X,A}` and `snkE = sxSnkE d : b_{A,X} ⊙ tl ≅ 𝖰`;
* the event-free route `ψ_L = sxPsiL d P M : T₀ ⊙ b_{A,X} ≅ b_{X,A} ⊙ S₀`.

The head `hd = sxHeadLo d P M`, the tail `tl′ = sxTailUp d P M` and the cell `curl′` between the half-frame forms,
`sxCurlFr' d P M : hd ⊙ 𝖰 ≅ 𝖰* ⊙ tl′`, are those of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame`.

## The theorems

* `sxHubL d P M : SXHubL d P M` — `sxCurlFr' d P M` is the composite of `open ▷ 𝖰`, `(ev ⊙ T₀) ◁ snkE⁻¹`, `ev ◁ (ψ_L ▷ tl)`,
  `srcE⁻¹ ▷ (S₀ ⊙ tl)` and `𝖰* ◁ close`, with the associators between them.
* `sxSnkNu_tensorLeft d M` — the cell `bigSqSnkNu d M : (U_{A*} ⊗ M) ⊙ E ≅ b′ ⊙ (X_M ⊙ (b ⊙ E))`
  (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) under `U_A ⊗ −`, between the tensorators of `U_A ⊗ −` — at `(U_{A*} ⊗ M, E)` in
  front, at `(b′, X_M ⊙ (b ⊙ E))`, `(X_M, b ⊙ E)`, `(b, E)` inverted behind — equals: `U_A ⊗ ν_{A*,A}⁻¹` inserted in front of `U_A ⊗ E`
  (`sxSyllepsisLeft A A* A` inverted, `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`), then `M` through `U_A ⊗ b′`
  (`whiskerNatLeft (𝟙 A) (braidNat (𝟙 A*) M)`), with the unitor and the associators.

**The class.** Both theorems are typed over and bind `SymmetricMonoidalBicategoryWeak`, with `d : TwoDualizableData A`.

**Proof.** `sxSnkNu_tensorLeft`: the abstract lemma `pseudo_snk_nu`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubAbstract`) at the pseudofunctor `tensorLeft A`, the 2-cell `ν_{A*,A}⁻¹`
and the square `braidNat (𝟙 A*) M`; `tensorLeft_mapComp_eq`, `tensorLeft_mapId` (`Cattrace.Bicategory.Monoidal.TensorWith`) read the
constraints of `tensorLeft A` as the tensorators, and `whiskerNatLeft_id_hom` (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`) reads the
carried square as `whiskerNatLeft`. `sxHubL`: one application of the abstract theorem `hubl_main'` of the same module, whose fifteen
hypotheses on the texts of the defined cells are closed by `rfl`, with its six other hypotheses supplied as follows:

* `hA` — the associativity of the tensorator of `− ⊗ U_A` at `(E*, b′, P ⊗ U_{A*})`: the landed `tensorRightComp_comp_assoc`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotForms`);
* `hI` — the interchange cell at the composite `E* ⊙ b′` in its first argument: the landed `blockInterchange_comp_hom`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeCompFirst`);
* `hP` — (PASS-snk) at the sink `E` and the box `P`: `sxPassSnk d.ev P`
  (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSnk`);
* `hZ1`, `hZ2` — the sink pass `Cattrace.ZigzagBraided.zbSnk` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) at the composite sink
  `X_M ⊙ (b ⊙ E)`, then at `b ⊙ E`, down to `sxSnkPass E`: the abstract lemma `snk_comp`, twice, at the landed
  `braidNat_tensorLeftComp_hom` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`: the square of the braiding at
  `(U_A, −)` at a composite);
* `hTL` — `sxSnkNu_tensorLeft d M`.

**The consumer.** `sxCurl'_of_hub` of the statement module takes `SXHubL d P M` as its hypothesis `hL`.

**Source.** No document states it; (HUB-L) is a proposition of the statement module of the hub form, and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-- The cell `bigSqSnkNu` under `U_A ⊗ −`, between the tensorators of `U_A ⊗ −`: the tensorator at `(U ⊗ M, E)`,
`U_A ⊗ bigSqSnkNu`, the tensorators at `(b′, X_M b E)`, `(X_M, b E)`, `(b, E)` inverted — equal to "`U_A ⊗ ν_{A*,A}⁻¹` inserted
(`sxSyllepsisLeft` inverted), `M` through `U_A ⊗ b′` (`whiskerNatLeft U_A (braidNat U_{A*} M)`)". The pseudofunctor `tensorLeft A` on
a pasting (`SXHubAbstract.pseudo_snk_nu`). -/
theorem sxSnkNu_tensorLeft :
    (tensorLeftComp A (𝟙 d.dual ⊗ₘ M) d.ev).hom ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (bigSqSnkNu d M))).hom ≫
        (tensorLeftComp A (braid d.dual A) (lambdaEshRest d M)).inv ≫
        (𝟙 A ⊗ₘ braid d.dual A) ◁ (tensorLeftComp A (M ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev)).inv ≫
        (𝟙 A ⊗ₘ braid d.dual A) ◁ ((𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (tensorLeftComp A (braid A d.dual) d.ev).inv) =
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ◁ ((λ_ (𝟙 A ⊗ₘ d.ev)).inv ≫ (sxSyllepsisLeft A d.dual A).inv ▷ (𝟙 A ⊗ₘ d.ev) ≫
          (α_ (𝟙 A ⊗ₘ braid d.dual A) (𝟙 A ⊗ₘ braid A d.dual) (𝟙 A ⊗ₘ d.ev)).hom) ≫
        (α_ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ M)) (𝟙 A ⊗ₘ braid d.dual A) ((𝟙 A ⊗ₘ braid A d.dual) ≫ (𝟙 A ⊗ₘ d.ev))).inv ≫
        (whiskerNatLeft (𝟙 A) (braidNat (𝟙 d.dual) M)).hom ▷ ((𝟙 A ⊗ₘ braid A d.dual) ≫ (𝟙 A ⊗ₘ d.ev)) ≫
        (α_ (𝟙 A ⊗ₘ braid d.dual A) (𝟙 A ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ((𝟙 A ⊗ₘ braid A d.dual) ≫ (𝟙 A ⊗ₘ d.ev))).hom := by
  have h := SXHubAbstract.pseudo_snk_nu (tensorLeft A) (e := d.ev) (syllepsis d.dual A).inv (braidNat (𝟙 d.dual) M).hom
  simp only [tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom, Iso.symm_inv] at h
  have hν : (sxSyllepsisLeft A d.dual A).inv =
      ((tensorFun B).mapId (A, d.dual ⊗ A)).inv ≫ (tensorLeft A).map₂ (syllepsis d.dual A).inv ≫
        (tensorLeftComp A (braid d.dual A) (braid A d.dual)).inv := by
    simp only [sxSyllepsisLeft, Iso.trans_inv, Category.assoc]
    rfl
  have hn : (whiskerNatLeft (𝟙 A) (braidNat (𝟙 d.dual) M)).hom =
      (tensorLeftComp A (𝟙 d.dual ⊗ₘ M) (braid d.dual A)).hom ≫ (tensorLeft A).map₂ (braidNat (𝟙 d.dual) M).hom ≫
        (tensorLeftComp A (braid d.dual A) (M ⊗ₘ 𝟙 d.dual)).inv :=
    whiskerNatLeft_id_hom A (braidNat (𝟙 d.dual) M)
  rw [hν, hn]
  exact h

/-- **(HUB-L)**: the cell `curl′` between the half-frame forms (`sxCurlFr'`) is `open ▷ 𝖰`, the sink pass at `E`
inverted, the event-free route `ψ_L` between the stripped events, the source pass at `E*` inverted, `𝖰* ◁ close`:
`SXHubAbstract.hubl_main'` at the landed lemmas (module docstring). -/
theorem sxHubL : SXHubL d P M := by
  have hZ1 := SXHubAbstract.snk_comp (L := lunit A) (R := runit A)
    (braidNat (𝟙 A) (M ⊗ₘ 𝟙 d.dual)) (braidNat (𝟙 A) (braid A d.dual ≫ d.ev))
    (braidNat (𝟙 A) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))
    (tensorLeftComp A (M ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev))
    (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev) A) (braidUnitZetaIso A)
    (Cattrace.ZigzagBraided.zbSnk (lambdaEshRest d M)) (Cattrace.ZigzagBraided.zbSnk (braid A d.dual ≫ d.ev)) rfl rfl
    (braidNat_tensorLeftComp_hom (X := A) (M ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev))
  have hZ2 := SXHubAbstract.snk_comp (L := lunit A) (R := runit A)
    (braidNat (𝟙 A) (braid A d.dual)) (braidNat (𝟙 A) d.ev) (braidNat (𝟙 A) (braid A d.dual ≫ d.ev))
    (tensorLeftComp A (braid A d.dual) d.ev) (tensorRightComp (braid A d.dual) d.ev A) (braidUnitZetaIso A)
    (Cattrace.ZigzagBraided.zbSnk (braid A d.dual ≫ d.ev)) (sxSnkPass (A := A) d.ev) rfl rfl
    (braidNat_tensorLeftComp_hom (X := A) (braid A d.dual) d.ev)
  exact SXHubAbstract.hubl_main' (gS := bigSqSrcLo d P ⊗ₘ 𝟙 A)
    (gS' := ((d.evDual ≫ braid d.dual A) ≫ (P ⊗ₘ 𝟙 d.dual)) ⊗ₘ 𝟙 A)
    ((tensorFun B).map₂Iso (Iso.prod (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).symm (Iso.refl (𝟙 A))))
    (tensorRightComp (d.evDual ≫ braid d.dual A) (P ⊗ₘ 𝟙 d.dual) A) (tensorRightComp d.evDual (braid d.dual A) A)
    (tensorRightComp d.evDual (sxK d P) A) (tensorRightComp (braid d.dual A) (P ⊗ₘ 𝟙 d.dual) A)
    (runitNat P) (blockInterchange P d.ev) (Cattrace.ZigzagBraided.zpAssocIdRight P d.dual A)
    (lunitInvNaturality M) (blockInterchange (d.evDual ≫ braid d.dual A) M) (blockInterchange d.evDual M)
    (blockInterchange (braid d.dual A) M) (Cattrace.ZigzagBraided.zpAssocIdLeft A d.dual M)
    (tensorLeftComp A (𝟙 d.dual ⊗ₘ M) d.ev) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (bigSqSnkNu d M)))
    (tensorLeftComp A (braid d.dual A) (lambdaEshRest d M))
    (Cattrace.ZigzagBraided.zbSrc d.evDual) (Cattrace.ZigzagBraided.zbTheta d.dual A A)
    (Cattrace.ZigzagBraided.zbSnk (lambdaEshRest d M)) (Cattrace.ZigzagBraided.zbSnk (braid A d.dual ≫ d.ev)) (sxSnkPass (A := A) d.ev)
    (braidNat P (𝟙 (d.dual ⊗ A))) (sxSyllepsisLeft A d.dual A) (whiskerNatLeft (𝟙 A) (braidNat (𝟙 d.dual) M))
    (braidNat (𝟙 A) (braid A d.dual)) (braidNat (𝟙 A) (M ⊗ₘ 𝟙 d.dual)) (blockInterchange d.ev P) (lunitNat P)
    (tensorRightComp (braid A d.dual) d.ev A) (tensorRightComp (M ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev) A)
    (tensorLeftComp A (M ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev)) (tensorLeftComp A (braid A d.dual) d.ev)
    (sxBoxTail d.ev P) (bigSqZigHeadQ d (bigSqSrcLo d P))
    (Cattrace.ZigzagBraided.zbLoMapSrcIso (α_ d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual)).symm d.ev)
    (Cattrace.ZigzagBraided.passLoTail d.ev P) (Cattrace.ZigzagBraided.passLoSrc (d.evDual ≫ braid d.dual A) d.ev P)
    (Cattrace.ZigzagBraided.passLoHead M (d.evDual ≫ braid d.dual A)) (Cattrace.ZigzagBraided.passLoSnk M (d.evDual ≫ braid d.dual A) d.ev)
    (Cattrace.ZigzagBraided.zbLoMapSnkIso (d.evDual ≫ braid d.dual A) (bigSqSnkNu d M))
    (Cattrace.ZigzagBraided.zbMid (lambdaEshRest d M)) (Cattrace.ZigzagBraided.zigzagBraided d.evDual (lambdaEshRest d M)) (bigSqQStarTail d (lambdaEshRest d M))
    (sxOpenSrc d P M) (sxPsiL d P M) (sxSrcE d) (sxCloseSnk d P M)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (MonoidalBicategory.tensorRightComp_comp_assoc (W := A) d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual))
    (MonoidalBicategory.blockInterchange_comp_hom d.evDual (braid d.dual A) M)
    (sxPassSnk d.ev P) hZ1 hZ2 (sxSnkNu_tensorLeft d M)

end TwoDualizableData

end Cattrace
