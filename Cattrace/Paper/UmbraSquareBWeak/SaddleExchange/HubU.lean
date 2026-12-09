import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSrc
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubUAbstract
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (HUB-U): the head conversion `u` of the saddle exchange through the hub word

One theorem, proved, no `sorry` (typed and proved by SHEAF G4 hand SXD, 2026-12-02). (HUB-U) is the proposition
`Cattrace.TwoDualizableData.SXHubU d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CurlPrimeHub` (the statement module
of the hub form of the corner identity `SXCurl'`), for a 2-dualizable datum `d` on `A` and two boxes `P`, `M : A ⟶ A`.
`sxHubU d P M` proves it. The module is the source-side twin of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubUPrime`.

## The cells

`A* = d.dual`, `X = A* ⊗ A`, `U_Y = 𝟙 Y`, `b_{Y,Z} = braid Y Z`, `b′ = b_{A*,A}`, `E* = d.evDual : I ⟶ X`, `K = sxK d P = b′ ⊙ (P ⊗ U_{A*})`,
`L•_A = lunitInv A`, `ν_{Y,Z} = syllepsis Y Z`; `𝖰* = d.splitQStar` is a half-frame, and `hd = sxHeadLo d P M` is the head of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame`.

* `u = sxU d P M : 𝖰* ⊙ Y_L ≅ hd`, with `Y_L = sxFrameL d P M` (both of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`)
  — the head conversion: the box `M` out through `𝖰*` (`sxBoxHeadUp M E*` inverted), the tensorator of `U_A ⊗ −` at `(E*, K)`, the
  strand past the source `E* ⊙ K` (`sxSrcPass (E* ⊙ K)`), the syllepsis `ν_{A⊗A*,A}`.
* The cells of the statement module: the stripped source event `ev = sxEvHd d = L•_A ⊙ (E* ⊗ U_A)`, the source pass
  `srcE = sxSrcE d : 𝖰* ≅ ev ⊙ b_{X,A}`, `open = sxOpenSrc d P M : hd ≅ ev ⊙ T₀` and `regU = sxRegU d P M : T₀ ≅ b_{X,A} ⊙ Y_L`
  (`T₀ = sxHubT d P M`).

## The theorem

* `sxHubU d P M : SXHubU d P M` — `u` inverted is the composite of `open`, `ev ◁ regU`, the associator inverted and `srcE⁻¹ ▷ Y_L`.

**The class.** `sxHubU` is typed over and binds `SymmetricMonoidalBicategoryWeak`, with `d : TwoDualizableData A`.

**Proof.** One application of the abstract theorem `hubu_main`
(`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.HubUAbstract`), whose four hypotheses on the texts of the defined cells
are closed by `rfl`, with its three other hypotheses supplied as follows:

* `hG` — the source pass `sxSrcPass` at the composite source `E* ⊙ K`, down to `sxSrcPass E*`: the abstract lemma `src_comp` of the
  same module at the landed `braidNat_tensorRightComp_hom` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`: the
  square of the braiding at `(−, U_A)` at a composite), at `(E*, K)`;
* `hK` — the square of the braiding at the composite `K = b′ ⊙ (P ⊗ U_{A*})`: the landed `braidNat_tensorRightComp_hom` again, at
  `(b′, P ⊗ U_{A*})`;
* `hPS` — (PASS-src) at the box `M` and the source `E*`: `sxPassSrc M d.evDual`
  (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSrc`).

**The consumer.** `sxCurl'_of_hub` of the statement module takes `SXHubU d P M` as its hypothesis `hU`.

**Source.** No document states it; (HUB-U) is a proposition of the statement module of the hub form, and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-- **(HUB-U)**: the head conversion `u = sxU` at the corner `(𝖰*, 𝖰)`, inverted, is `open`, then `regU` behind the stripped
source event, then the source pass at `E*` inverted in front of `Y_L`: `SXHubAbstract.hubu_main` at the source pass at the composite
source `E* ⊙ b′ ⊙ X_P` (`src_comp`, `braidNat_tensorRightComp_hom` twice) and (PASS-src) for the box `M` (`sxPassSrc M d.evDual`). -/
theorem sxHubU : SXHubU d P M := by
  have hG := SXHubAbstract.src_comp (Ri := runitInv A) (Li := lunitInv A)
    (braidNat d.evDual (𝟙 A)) (braidNat (sxK d P) (𝟙 A)) (braidNat (d.evDual ≫ sxK d P) (𝟙 A))
    (tensorRightComp d.evDual (sxK d P) A) (tensorLeftComp A d.evDual (sxK d P))
    (runitInv_iso_lunitInv_braidUnit A)
    (sxSrcPass (A := A) (d.evDual ≫ sxK d P)) (sxSrcPass (A := A) d.evDual) rfl rfl
    (braidNat_tensorRightComp_hom (X := A) d.evDual (sxK d P))
  exact SXHubAbstract.hubu_main (a := assoc A d.dual A)
    (syllepsis (A ⊗ d.dual) A) (sxSrcPass (A := A) (d.evDual ≫ sxK d P)) (sxSrcPass (A := A) d.evDual)
    (braidNat (sxK d P) (𝟙 A)) (tensorLeftComp A d.evDual (sxK d P)) (tensorRightComp d.evDual (sxK d P) A)
    (tensorRightComp (braid d.dual A) (P ⊗ₘ 𝟙 d.dual) A)
    (lunitInvNaturality M) (blockInterchange d.evDual M)
    (braidNat (P ⊗ₘ 𝟙 d.dual) (𝟙 A)) (braidNat (braid d.dual A) (𝟙 A)) (braidNat (𝟙 (d.dual ⊗ A)) M)
    (tensorLeftComp A (braid d.dual A) (P ⊗ₘ 𝟙 d.dual))
    (sxBoxHeadUp M d.evDual) (sxU d P M) (sxOpenSrc d P M) (sxRegU d P M) (sxSrcE d)
    rfl rfl rfl rfl hG
    (braidNat_tensorRightComp_hom (X := A) (braid d.dual A) (P ⊗ₘ 𝟙 d.dual))
    (sxPassSrc M d.evDual)

end TwoDualizableData

end Cattrace
