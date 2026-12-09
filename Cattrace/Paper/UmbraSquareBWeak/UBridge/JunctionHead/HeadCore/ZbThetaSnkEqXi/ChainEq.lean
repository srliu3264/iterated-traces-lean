import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction2
import Cattrace.Bicategory.HeadAction
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightChain
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction1

/-!
# `zbThetaSnkEqXi`, part i: the right chain against its inverse; the two chains are equal

Part module of the proof of `zbThetaSnkEqXi (Y A' X : B) : ZbThetaSnkEqXi Y A' X`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi`, whose docstring describes the whole proof): for three 0-cells, the
2-isomorphism `Cattrace.ZigzagBraided.zbThetaSnk Y A' X` (the LEFT side; `Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`) equals the composite of five cells
around the inverse three-block cell `(threeBlockXiIso X Y A')⁻¹` that the proposition `ZbThetaSnkEqXi Y A' X` writes out (the RIGHT side;
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`). Both sides are 2-isomorphisms
`a•_{Y,A',X} ⊙ b_{Y⊗A',X} ≅ b_{Y,A'⊗X} ⊙ (b_{A',X} ⊗ U_Y) ⊙ a_{X,A',Y} ⊙ (U_X ⊗ b_{A',Y})`. Proved by SHEAF G3 hand BN for G4, 2026-12-02; no `sorry`.

Notation: `a`, `a•` are the associator and its adjoint inverse (`assoc`, `assocInv`), with unit `η = assocUnit : 𝟙 ≅ a ⊙ a•` and counit
`ε = assocCounit : a• ⊙ a ≅ 𝟙`; `b` is the braiding and `b_{(f,g)} = braidNat f g` its pseudonaturality cell; `R = hexR` and `S = hexS` are the two
hexagons; `ν` is the syllepsis; `U_X` is the identity 1-cell of `X`; `⊙` is composition in diagrammatic order.

**This module:**

* `zbThetaSnkEqXiGC1 Y A' X` — the 36 steps: the right chain of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightChain`
  followed by the inverted right chain of `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction1`; `zbThetaSnkEqXiGC2 Y A' X`
  — the identity of `a•_{Y,A',X} ⊙ b_{Y⊗A',X} ⊙ 𝟙`.
* eighteen INVERSE PAIRS `zbThetaSnkEqXiGM1 Y A' X`, …, `zbThetaSnkEqXiGM18 Y A' X`: the k-th says that step 19 − k of the right chain followed
  by step k of the inverted right chain is the identity (`headAct02_cancel`, `headAct02_cancel'`, `headAct20_cancel`, `headAct20_cancel'`,
  `headAct22_cancel'`, `headAct33_cancel`, `headAct33_cancel'`, under `headAct_wl_pair_refl`).
* `zbThetaSnkEqXiGE19 Y A' X`, restated as `zbThetaSnkEqXi_inverse_chain Y A' X : zbThetaSnkEqXiGC1 Y A' X = zbThetaSnkEqXiGC2 Y A' X` —
  the eighteen cancellations from the middle outwards (`headAct_trans_pair_refl`): the right chain followed by its inverse is the identity.
* `zbThetaSnkEqXi_chain_eq Y A' X : zbThetaSnkEqXiLC1 Y A' X = zbThetaSnkEqXiRC1 Y A' X` — THE TWO CHAINS ARE EQUAL.
  `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi` rewrites with it.

**Proof of the last theorem.** Write `I` for the inverted right chain `zbThetaSnkEqXiI Y A' X`. By `zbThetaSnkEqXi_final_chain`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.Reduction2`) the composite `zbThetaSnkEqXiLC1 Y A' X ≪≫ I` is an identity, and
by `zbThetaSnkEqXi_inverse_chain` so is `zbThetaSnkEqXiRC1 Y A' X ≪≫ I`; the two identities agree by `rfl`, and the regrouping of the 36 steps
is `Iso.trans_assoc`, `Iso.refl_trans`. Composing with `I⁻¹` on the right gives the equation (`Iso.self_symm_id`, `Iso.trans_refl`). The reflexive
handles `zbThetaSnkEqXi_path_chain` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.LeftChain`) and
`zbThetaSnkEqXi_route_chain` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi.RightChain`) are rewritten with on the way.

**Facts used.** The lemmas of `Cattrace.Bicategory.HeadAction` named above (stated for any bicategory); nothing of the classes.

**The class.** Every declaration binds `SymmetricMonoidalBicategoryWeak B`, the binder of the statement module and of the cells `Cattrace.ZigzagBraided.…`. The primitive
cells are typed over less: the associator equivalence over `MonoidalBicategoryStruct`, the braiding and its pseudonaturality cell over
`BraidedMonoidalBicategoryStructWeak`, the hexagons over `BraidedMonoidalBicategoryHexStructWeak`, the syllepsis over
`SyllepticMonoidalBicategoryStructWeak`.

**Source.** No document states the statements of this module; they are auxiliary, the steps of the proof that the docstring of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi` describes.

The text is generated, by the scripts `lean/.sandbox/G3/g4_itemF_BN/eng/z3.py`, `eng/xi_full.py` and `eng/z3_cut.py` (the chain engine of G3 hand
TT).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

def zbThetaSnkEqXiGC1 (Y A' X : B) :=
  zbThetaSnkEqXiRS1 Y A' X ≪≫ zbThetaSnkEqXiRS2 Y A' X ≪≫ zbThetaSnkEqXiRS3 Y A' X ≪≫ zbThetaSnkEqXiRS4 Y A' X ≪≫ zbThetaSnkEqXiRS5 Y A' X ≪≫ zbThetaSnkEqXiRS6 Y A' X ≪≫ zbThetaSnkEqXiRS7 Y A' X ≪≫ zbThetaSnkEqXiRS8 Y A' X ≪≫ zbThetaSnkEqXiRS9 Y A' X ≪≫ zbThetaSnkEqXiRS10 Y A' X ≪≫ zbThetaSnkEqXiRS11 Y A' X ≪≫ zbThetaSnkEqXiRS12 Y A' X ≪≫ zbThetaSnkEqXiRS13 Y A' X ≪≫ zbThetaSnkEqXiRS14 Y A' X ≪≫ zbThetaSnkEqXiRS15 Y A' X ≪≫ zbThetaSnkEqXiRS16 Y A' X ≪≫ zbThetaSnkEqXiRS17 Y A' X ≪≫ zbThetaSnkEqXiRS18 Y A' X ≪≫ zbThetaSnkEqXiFS1 Y A' X ≪≫ zbThetaSnkEqXiFS2 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X ≪≫ zbThetaSnkEqXiFS9 Y A' X ≪≫ zbThetaSnkEqXiFS10 Y A' X ≪≫ zbThetaSnkEqXiFS11 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X ≪≫ Iso.refl _

theorem zbThetaSnkEqXiGM1 (Y A' X : B) : zbThetaSnkEqXiRS18 Y A' X ≪≫ zbThetaSnkEqXiFS1 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel _ _))))

theorem zbThetaSnkEqXiGM2 (Y A' X : B) : zbThetaSnkEqXiRS17 Y A' X ≪≫ zbThetaSnkEqXiFS2 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct02_cancel' _ _)

theorem zbThetaSnkEqXiGM3 (Y A' X : B) : zbThetaSnkEqXiRS16 Y A' X ≪≫ zbThetaSnkEqXiFS3 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct33_cancel _ _)))

theorem zbThetaSnkEqXiGM4 (Y A' X : B) : zbThetaSnkEqXiRS15 Y A' X ≪≫ zbThetaSnkEqXiFS4 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel' _ _))

theorem zbThetaSnkEqXiGM5 (Y A' X : B) : zbThetaSnkEqXiRS14 Y A' X ≪≫ zbThetaSnkEqXiFS5 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel _ _)))

theorem zbThetaSnkEqXiGM6 (Y A' X : B) : zbThetaSnkEqXiRS13 Y A' X ≪≫ zbThetaSnkEqXiFS6 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct02_cancel' _ _)

theorem zbThetaSnkEqXiGM7 (Y A' X : B) : zbThetaSnkEqXiRS12 Y A' X ≪≫ zbThetaSnkEqXiFS7 Y A' X = Iso.refl _ :=
  headAct20_cancel _ _

theorem zbThetaSnkEqXiGM8 (Y A' X : B) : zbThetaSnkEqXiRS11 Y A' X ≪≫ zbThetaSnkEqXiFS8 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct33_cancel' _ _)

theorem zbThetaSnkEqXiGM9 (Y A' X : B) : zbThetaSnkEqXiRS10 Y A' X ≪≫ zbThetaSnkEqXiFS9 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel' _ _))))

theorem zbThetaSnkEqXiGM10 (Y A' X : B) : zbThetaSnkEqXiRS9 Y A' X ≪≫ zbThetaSnkEqXiFS10 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel' _ _)))))

theorem zbThetaSnkEqXiGM11 (Y A' X : B) : zbThetaSnkEqXiRS8 Y A' X ≪≫ zbThetaSnkEqXiFS11 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel _ _))))

theorem zbThetaSnkEqXiGM12 (Y A' X : B) : zbThetaSnkEqXiRS7 Y A' X ≪≫ zbThetaSnkEqXiFS12 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct33_cancel' _ _)))))

theorem zbThetaSnkEqXiGM13 (Y A' X : B) : zbThetaSnkEqXiRS6 Y A' X ≪≫ zbThetaSnkEqXiFS13 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct33_cancel _ _)))

theorem zbThetaSnkEqXiGM14 (Y A' X : B) : zbThetaSnkEqXiRS5 Y A' X ≪≫ zbThetaSnkEqXiFS14 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct02_cancel _ _))

theorem zbThetaSnkEqXiGM15 (Y A' X : B) : zbThetaSnkEqXiRS4 Y A' X ≪≫ zbThetaSnkEqXiFS15 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel' _ _)))

theorem zbThetaSnkEqXiGM16 (Y A' X : B) : zbThetaSnkEqXiRS3 Y A' X ≪≫ zbThetaSnkEqXiFS16 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct22_cancel' _ _)

theorem zbThetaSnkEqXiGM17 (Y A' X : B) : zbThetaSnkEqXiRS2 Y A' X ≪≫ zbThetaSnkEqXiFS17 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel' _ _))

theorem zbThetaSnkEqXiGM18 (Y A' X : B) : zbThetaSnkEqXiRS1 Y A' X ≪≫ zbThetaSnkEqXiFS18 Y A' X = Iso.refl _ :=
  headAct_wl_pair_refl _ (headAct_wl_pair_refl _ (headAct20_cancel' _ _))

def zbThetaSnkEqXiGC2 (Y A' X : B) :=
  Iso.refl (assocInv Y A' X ≫ braid (Y ⊗ A') X ≫ 𝟙 (X ⊗ (Y ⊗ A')))

theorem zbThetaSnkEqXiGE19 (Y A' X : B) : zbThetaSnkEqXiGC1 Y A' X = zbThetaSnkEqXiGC2 Y A' X := by
  unfold zbThetaSnkEqXiGC1
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM1 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM2 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM3 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM4 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM5 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM6 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM7 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM8 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM9 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM10 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM11 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM12 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM13 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM14 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM15 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM16 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM17 Y A' X)]
  rw [headAct_trans_pair_refl (zbThetaSnkEqXiGM18 Y A' X)]
  rfl

theorem zbThetaSnkEqXi_inverse_chain (Y A' X : B) : zbThetaSnkEqXiGC1 Y A' X = zbThetaSnkEqXiGC2 Y A' X := by
  rw [zbThetaSnkEqXiGE19 Y A' X]

theorem zbThetaSnkEqXi_chain_eq (Y A' X : B) : zbThetaSnkEqXiLC1 Y A' X = zbThetaSnkEqXiRC1 Y A' X := by
  have h3 := zbThetaSnkEqXi_final_chain Y A' X
  have h4 := zbThetaSnkEqXi_inverse_chain Y A' X
  have e3 : zbThetaSnkEqXiFC1 Y A' X = zbThetaSnkEqXiLC1 Y A' X ≪≫ zbThetaSnkEqXiI Y A' X := by
    unfold zbThetaSnkEqXiFC1 zbThetaSnkEqXiLC1 zbThetaSnkEqXiI
    simp only [Iso.trans_assoc, Iso.refl_trans]
  have e4 : zbThetaSnkEqXiGC1 Y A' X = zbThetaSnkEqXiRC1 Y A' X ≪≫ zbThetaSnkEqXiI Y A' X := by
    unfold zbThetaSnkEqXiGC1 zbThetaSnkEqXiRC1 zbThetaSnkEqXiI
    simp only [Iso.trans_assoc, Iso.refl_trans]
  rw [e3] at h3
  rw [e4] at h4
  have h := h3.trans ((show zbThetaSnkEqXiFC19 Y A' X = zbThetaSnkEqXiGC2 Y A' X from rfl).trans h4.symm)
  have h' := congrArg (fun t => t ≪≫ (zbThetaSnkEqXiI Y A' X).symm) h
  rw [zbThetaSnkEqXi_path_chain Y A' X, zbThetaSnkEqXi_route_chain Y A' X]
  simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h'

end BraidedMonoidalBicategory

end Cattrace
