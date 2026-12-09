import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-!
# The shuffle axioms in the transport vocabulary (XiShuffles)

`shuffle31_rebrConj X Y Z W`: axiom (3,1) (`shuffle_3_1`, shuffling one object `W` past `X, Y, Z`) read in the `rebrConj`
calculus of `MergeAssoc`, as `shuffle_rebrConj` reads axiom (1,3). The left side is the hexagon `S_{X⊗Y,Z,W}` in its
context; the right side is `S_{X,Y⊗Z,W}`, then `U_X ⊗ S_{Y,Z,W}`, then `(S_{X,Y,W} ⊗ U_Z)⁻¹`, each in its context; all the
bookkeeping of `shuffle_3_1` (the reversed pentagonators `pentRev`, `braidNat` at an associator, the unit constraints
with `assocInvNat`, the tensorators) is `rebr`, through the formal cells `c31L₀ … c31R₃` (`pentRevCell` of `Hex25Unit`
for `pentRev`). The pair-shaped forms for the critical pair `hsCP_hexS3` follow in the same file (`hexS3_rebrConj`,
`hexS3_pair`), as `hexR3_rebrConj`/`hexR3_pair` of `XiNormalForm` do for axiom (1,3).

**v2: axiom (2,2) and the symmetry step.** `pentVar₁Cell … pentVar₄Cell` with `pentVarᵢCell_eval`: Stay's `π_1 … π_4` (`pentVar₁ … pentVar₄`
of `Basic`) as formal cells (the pentagon with the units/counits of the whiskered associators in the order of the variations);
`braidInterchange_eq_icW`: the interchange square of two braidings is the atom `icW`; `shuffle22_rebrConj X Y Z W`: axiom (2,2)
(`shuffle_2_2`) read in the `rebrConj` calculus — `(hexR (X⊗Y) Z W)⁻¹ · hexS X Y (Z⊗W)` equals `hexS X Y Z ⊗ U_W`, `U_Z ⊗ hexS X Y W`,
`icW b_{X,Z} b_{Y,W}`, `(U_X ⊗ hexR Y Z W)⁻¹`, `(hexR X Z W ⊗ U_Y)⁻¹`, each in its context (words `w22*`, cells `c22L0 … c22R5`, generated
by gen_shuffle22.py); `nu_symm_rebrConj X Y pre post` (stations free): the symmetry axiom `syllepsis_symmetry` in the `rebrConj`
calculus, `ν_{X,Y}` before a crossing `b_{X,Y}` is the crossing before `ν_{Y,X}` (for the `sym` bricks).

**v3: the critical pair `shuffle22`.** `shuffle22_rebrConj'`: axiom (2,2) with its two inverse hexagons exchanged into the pair's
order (`rebrConj_exchange` on the segments `X ⊗ R_{Y,Z,W}` / `R_{X,Z,W} ⊗ Y`, `w22Mid` between); `shuffle22_pairform X Y Z W pre post`
(stations `w22W0 … w22tIC`, `braids_w22_*`): `S_{X,Y,Z⊗W} · (X ⊗ R_{Y,Z,W}) · (R_{X,Z,W} ⊗ Y) = R_{X⊗Y,Z,W} · (S_{X,Y,Z} ⊗ W) · (Z ⊗ S_{X,Y,W}) · IC`
in an outer context, stations free (the three inverse hexagons moved across at the hom level); `shuffle22_pair X Y Z W pre post`
on the framed atoms `hexSVar₁W`, `hexRVar₁W`, `icW` with the pair words `s22*` and stations `p22*` — the critical pair `hsCP_shuffle22`.

**Sorries.** None here; through `rebr`, the statements inherit the two Words coherence nodes `Cell.eval_unique` and
`threeFoldBraid_quasistrictBookkeeping`, as everything built on `rebrConj` does.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Shuffle31

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- `pentRevCell` evaluates to `pentRev` (its definition, read as a formal cell). -/
theorem pentRevCell_eval (s t r q : Obj B) :
    (pentRevCell s t r q).eval = MonoidalBicategory.pentRev s.eval t.eval r.eval q.eval := rfl

variable (X Y Z W : Obj B)

/-! The words of axiom (3,1): `P'`, `Q'` and the stations around the right hexagons `R1`, `R4`, `R6`, named as in the
docstring of `shuffle_3_1`. -/

/-- `P'`, the source word of axiom (3,1). -/
abbrev w31P : Word (X.tensor (Y.tensor (Z.tensor W))) (((W.tensor X).tensor Y).tensor Z) := ((Word.whiskerL X (Word.assocInv Y Z W)).comp ((Word.assocInv X (Y.tensor Z) W).comp ((Word.braid (X.tensor (Y.tensor Z)) W).comp ((Word.assocInv W X (Y.tensor Z)).comp (Word.assocInv (W.tensor X) Y Z)))))
/-- `Q'`, the target word of axiom (3,1). -/
abbrev w31Q : Word (X.tensor (Y.tensor (Z.tensor W))) (((W.tensor X).tensor Y).tensor Z) := ((Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))).comp ((Word.whiskerL X (Word.assocInv Y W Z)).comp ((Word.assocInv X (Y.tensor W) Z).comp ((Word.whiskerR (Word.assocInv X Y W) Z).comp ((Word.whiskerR (Word.braid (X.tensor Y) W) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z))))))
abbrev w31Post₄ := ((Word.assocInv X (W.tensor Y) Z).comp ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)))
abbrev w31Pre₆ := ((Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))).comp ((Word.whiskerL X (Word.assocInv Y W Z)).comp (Word.assocInv X (Y.tensor W) Z)))
/-- The words around the left hexagon `L4 = S_{X⊗Y,Z,W}` and the right hexagons. -/
abbrev w31Lsrc := (Word.assocInv X Y (Z.tensor W)).comp ((wHexSSrc (X.tensor Y) Z W).comp (Word.whiskerR (Word.assocInv W X Y) Z))
abbrev w31Ltgt := (Word.assocInv X Y (Z.tensor W)).comp ((wHexSTgt (X.tensor Y) Z W).comp (Word.whiskerR (Word.assocInv W X Y) Z))
abbrev w31R1s := (Word.whiskerL X (Word.assocInv Y Z W)).comp ((wHexSSrc X (Y.tensor Z) W).comp (Word.assocInv (W.tensor X) Y Z))
abbrev w31M₁ := (Word.whiskerL X (Word.assocInv Y Z W)).comp ((wHexSTgt X (Y.tensor Z) W).comp (Word.assocInv (W.tensor X) Y Z))
abbrev w31R4s := (Word.id (X.tensor (Y.tensor (Z.tensor W)))).comp ((Word.whiskerL X (wHexSSrc Y Z W)).comp (w31Post₄ X Y Z W))
abbrev w31M₂ := (Word.id (X.tensor (Y.tensor (Z.tensor W)))).comp ((Word.whiskerL X (wHexSTgt Y Z W)).comp (w31Post₄ X Y Z W))
abbrev w31R6s := (w31Pre₆ X Y Z W).comp ((Word.whiskerR (wHexSTgt X Y W) Z).comp (Word.id (((W.tensor X).tensor Y).tensor Z)))
abbrev w31R6t := (w31Pre₆ X Y Z W).comp ((Word.whiskerR (wHexSSrc X Y W) Z).comp (Word.id (((W.tensor X).tensor Y).tensor Z)))

/-! The bookkeeping stretches of the two sides as formal cells (generated by gen_shuffle31.py from the flattened words). -/

/-- Left, before `L4`: `L1` (`π•⁻¹_{W,X,Y,Z}`), `L2` (`braidNat⁻¹` at `(a•_{X,Y,Z}, U_W)`), `L3` (`π•_{X,Y,Z,W}`). -/
def c31L₀ : Cell (w31P X Y Z W) (w31Lsrc X Y Z W) :=
  (Cell.trans (Cell.trans (Cell.trans (Cell.compL (Word.whiskerL X (Word.assocInv Y Z W)) (Cell.compL (Word.assocInv X (Y.tensor Z) W) (Cell.compL (Word.braid (X.tensor (Y.tensor Z)) W) (Cell.symm (pentRevCell W X Y Z))))) (Cell.compL (Word.whiskerL X (Word.assocInv Y Z W)) (Cell.compL (Word.assocInv X (Y.tensor Z) W) (Cell.trans (Cell.symm (Cell.compAssoc (Word.braid (X.tensor (Y.tensor Z)) W) (Word.whiskerL W (Word.assocInv X Y Z)) ((Word.assocInv W (X.tensor Y) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z)))) (Cell.trans (Cell.compR (Cell.symm (Cell.braidNatL (Word.assocInv X Y Z) rfl W)) ((Word.assocInv W (X.tensor Y) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z))) (Cell.compAssoc (Word.whiskerR (Word.assocInv X Y Z) W) (Word.braid ((X.tensor Y).tensor Z) W) ((Word.assocInv W (X.tensor Y) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z)))))))) (Cell.trans (Cell.symm (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.assocInv Y Z W)) ((Word.assocInv X (Y.tensor Z) W).comp (Word.whiskerR (Word.assocInv X Y Z) W)) ((Word.braid ((X.tensor Y).tensor Z) W).comp ((Word.assocInv W (X.tensor Y) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z)))) (Cell.compL (Word.whiskerL X (Word.assocInv Y Z W)) (Cell.compAssoc (Word.assocInv X (Y.tensor Z) W) (Word.whiskerR (Word.assocInv X Y Z) W) ((Word.braid ((X.tensor Y).tensor Z) W).comp ((Word.assocInv W (X.tensor Y) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z))))))) (Cell.trans (Cell.compR (pentRevCell X Y Z W) ((Word.braid ((X.tensor Y).tensor Z) W).comp ((Word.assocInv W (X.tensor Y) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z)))) (Cell.compAssoc (Word.assocInv X Y (Z.tensor W)) (Word.assocInv (X.tensor Y) Z W) ((Word.braid ((X.tensor Y).tensor Z) W).comp ((Word.assocInv W (X.tensor Y) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z))))))) (Cell.symm (Cell.compL (Word.assocInv X Y (Z.tensor W)) (Cell.trans (Cell.compAssoc (Word.assocInv (X.tensor Y) Z W) ((Word.braid ((X.tensor Y).tensor Z) W).comp (Word.assocInv W (X.tensor Y) Z)) (Word.whiskerR (Word.assocInv W X Y) Z)) (Cell.compL (Word.assocInv (X.tensor Y) Z W) (Cell.compAssoc (Word.braid ((X.tensor Y).tensor Z) W) (Word.assocInv W (X.tensor Y) Z) (Word.whiskerR (Word.assocInv W X Y) Z)))))))
/-- Left, after `L4`: `L5` (`tensorIdLeft⁻¹`, `assocInvNat⁻¹` at `(U_X, U_Y, b_{Z,W})`), `L6` (`π•⁻¹_{X,Y,W,Z}`). -/
def c31L₁ : Cell (w31Ltgt X Y Z W) (w31Q X Y Z W) :=
  (Cell.trans (Cell.trans (Cell.compL (Word.assocInv X Y (Z.tensor W)) (Cell.trans (Cell.compAssoc (Word.whiskerL (X.tensor Y) (Word.braid Z W)) ((Word.assocInv (X.tensor Y) W Z).comp (Word.whiskerR (Word.braid (X.tensor Y) W) Z)) (Word.whiskerR (Word.assocInv W X Y) Z)) (Cell.compL (Word.whiskerL (X.tensor Y) (Word.braid Z W)) (Cell.compAssoc (Word.assocInv (X.tensor Y) W Z) (Word.whiskerR (Word.braid (X.tensor Y) W) Z) (Word.whiskerR (Word.assocInv W X Y) Z))))) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv X Y (Z.tensor W)) (Word.whiskerL (X.tensor Y) (Word.braid Z W)) ((Word.assocInv (X.tensor Y) W Z).comp ((Word.whiskerR (Word.braid (X.tensor Y) W) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z))))) (Cell.trans (Cell.compR (Cell.symm (Cell.assocInvNatR X Y (Word.braid Z W))) ((Word.assocInv (X.tensor Y) W Z).comp ((Word.whiskerR (Word.braid (X.tensor Y) W) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z)))) (Cell.compAssoc (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) (Word.assocInv X Y (W.tensor Z)) ((Word.assocInv (X.tensor Y) W Z).comp ((Word.whiskerR (Word.braid (X.tensor Y) W) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z))))))) (Cell.compL (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv X Y (W.tensor Z)) (Word.assocInv (X.tensor Y) W Z) ((Word.whiskerR (Word.braid (X.tensor Y) W) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z)))) (Cell.trans (Cell.compR (Cell.symm (pentRevCell X Y W Z)) ((Word.whiskerR (Word.braid (X.tensor Y) W) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z))) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.assocInv Y W Z)) ((Word.assocInv X (Y.tensor W) Z).comp (Word.whiskerR (Word.assocInv X Y W) Z)) ((Word.whiskerR (Word.braid (X.tensor Y) W) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z))) (Cell.compL (Word.whiskerL X (Word.assocInv Y W Z)) (Cell.compAssoc (Word.assocInv X (Y.tensor W) Z) (Word.whiskerR (Word.assocInv X Y W) Z) ((Word.whiskerR (Word.braid (X.tensor Y) W) Z).comp (Word.whiskerR (Word.assocInv W X Y) Z)))))))))
/-- Right, before `R1`: associators only. -/
def c31R₀ : Cell (w31P X Y Z W) (w31R1s X Y Z W) :=
  (Cell.symm (Cell.compL (Word.whiskerL X (Word.assocInv Y Z W)) (Cell.trans (Cell.compAssoc (Word.assocInv X (Y.tensor Z) W) ((Word.braid (X.tensor (Y.tensor Z)) W).comp (Word.assocInv W X (Y.tensor Z))) (Word.assocInv (W.tensor X) Y Z)) (Cell.compL (Word.assocInv X (Y.tensor Z) W) (Cell.compAssoc (Word.braid (X.tensor (Y.tensor Z)) W) (Word.assocInv W X (Y.tensor Z)) (Word.assocInv (W.tensor X) Y Z))))))
/-- Right, between `R1` and `R4`: `R2` (`tensorIdRight⁻¹`, `assocInvNat` at `(b_{X,W}, U_Y, U_Z)`), `R3` (`π•⁻¹_{X,W,Y,Z}`),
the tensorator `tensorLeftComp₃` of `R4`. -/
def c31R₁ : Cell (w31M₁ X Y Z W) (w31R4s X Y Z W) :=
  (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.compL (Word.whiskerL X (Word.assocInv Y Z W)) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.braid (Y.tensor Z) W)) ((Word.assocInv X W (Y.tensor Z)).comp (Word.whiskerR (Word.braid X W) (Y.tensor Z))) (Word.assocInv (W.tensor X) Y Z)) (Cell.compL (Word.whiskerL X (Word.braid (Y.tensor Z) W)) (Cell.compAssoc (Word.assocInv X W (Y.tensor Z)) (Word.whiskerR (Word.braid X W) (Y.tensor Z)) (Word.assocInv (W.tensor X) Y Z))))) (Cell.compL (Word.whiskerL X (Word.assocInv Y Z W)) (Cell.compL (Word.whiskerL X (Word.braid (Y.tensor Z) W)) (Cell.compL (Word.assocInv X W (Y.tensor Z)) (Cell.assocInvNatL (Word.braid X W) Y Z))))) (Cell.compL (Word.whiskerL X (Word.assocInv Y Z W)) (Cell.compL (Word.whiskerL X (Word.braid (Y.tensor Z) W)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv X W (Y.tensor Z)) (Word.assocInv (X.tensor W) Y Z) (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z))) (Cell.trans (Cell.compR (Cell.symm (pentRevCell X W Y Z)) (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.assocInv W Y Z)) ((Word.assocInv X (W.tensor Y) Z).comp (Word.whiskerR (Word.assocInv X W Y) Z)) (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)) (Cell.compL (Word.whiskerL X (Word.assocInv W Y Z)) (Cell.compAssoc (Word.assocInv X (W.tensor Y) Z) (Word.whiskerR (Word.assocInv X W Y) Z) (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z))))))))) (Cell.trans (Cell.symm (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.assocInv Y Z W)) ((Word.whiskerL X (Word.braid (Y.tensor Z) W)).comp (Word.whiskerL X (Word.assocInv W Y Z))) ((Word.assocInv X (W.tensor Y) Z).comp ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)))) (Cell.compL (Word.whiskerL X (Word.assocInv Y Z W)) (Cell.compAssoc (Word.whiskerL X (Word.braid (Y.tensor Z) W)) (Word.whiskerL X (Word.assocInv W Y Z)) ((Word.assocInv X (W.tensor Y) Z).comp ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z))))))) (Cell.compR (Cell.trans (Cell.compL (Word.whiskerL X (Word.assocInv Y Z W)) (Cell.whiskerLComp X (Word.braid (Y.tensor Z) W) (Word.assocInv W Y Z))) (Cell.whiskerLComp X (Word.assocInv Y Z W) ((Word.braid (Y.tensor Z) W).comp (Word.assocInv W Y Z)))) ((Word.assocInv X (W.tensor Y) Z).comp ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)))))) (Cell.symm (Cell.idComp ((Word.whiskerL X (wHexSSrc Y Z W)).comp ((Word.assocInv X (W.tensor Y) Z).comp ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)))))))
/-- Right, between `R4` and `R6`: the tensorator of `R4` back, `R5` (`assocInvNat` at `(U_X, b_{Y,W}, U_Z)`), the tensorator
`tensorRightComp₃` of `R6`. -/
def c31R₂ : Cell (w31M₂ X Y Z W) (w31R6s X Y Z W) :=
  (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.idComp ((Word.whiskerL X (wHexSTgt Y Z W)).comp ((Word.assocInv X (W.tensor Y) Z).comp ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z))))) (Cell.trans (Cell.compR (Cell.symm (Cell.trans (Cell.compL (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) (Cell.whiskerLComp X (Word.assocInv Y W Z) (Word.whiskerR (Word.braid Y W) Z))) (Cell.whiskerLComp X (Word.whiskerL Y (Word.braid Z W)) ((Word.assocInv Y W Z).comp (Word.whiskerR (Word.braid Y W) Z))))) ((Word.assocInv X (W.tensor Y) Z).comp ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)))) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) ((Word.whiskerL X (Word.assocInv Y W Z)).comp (Word.whiskerL X (Word.whiskerR (Word.braid Y W) Z))) ((Word.assocInv X (W.tensor Y) Z).comp ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)))) (Cell.compL (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) (Cell.compAssoc (Word.whiskerL X (Word.assocInv Y W Z)) (Word.whiskerL X (Word.whiskerR (Word.braid Y W) Z)) ((Word.assocInv X (W.tensor Y) Z).comp ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)))))))) (Cell.compL (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) (Cell.compL (Word.whiskerL X (Word.assocInv Y W Z)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL X (Word.whiskerR (Word.braid Y W) Z)) (Word.assocInv X (W.tensor Y) Z) ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)))) (Cell.trans (Cell.compR (Cell.assocInvNatM X (Word.braid Y W) Z) ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z))) (Cell.compAssoc (Word.assocInv X (Y.tensor W) Z) (Word.whiskerR (Word.whiskerL X (Word.braid Y W)) Z) ((Word.whiskerR (Word.assocInv X W Y) Z).comp (Word.whiskerR (Word.whiskerR (Word.braid X W) Y) Z)))))))) (Cell.compL (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) (Cell.compL (Word.whiskerL X (Word.assocInv Y W Z)) (Cell.compL (Word.assocInv X (Y.tensor W) Z) (Cell.trans (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y W)) Z) (Cell.whiskerRComp (Word.assocInv X W Y) (Word.whiskerR (Word.braid X W) Y) Z)) (Cell.whiskerRComp (Word.whiskerL X (Word.braid Y W)) ((Word.assocInv X W Y).comp (Word.whiskerR (Word.braid X W) Y)) Z)))))) (Cell.symm (Cell.trans (Cell.compL ((Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))).comp ((Word.whiskerL X (Word.assocInv Y W Z)).comp (Word.assocInv X (Y.tensor W) Z))) (Cell.compId (Word.whiskerR (wHexSTgt X Y W) Z))) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) ((Word.whiskerL X (Word.assocInv Y W Z)).comp (Word.assocInv X (Y.tensor W) Z)) (Word.whiskerR (wHexSTgt X Y W) Z)) (Cell.compL (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) (Cell.compAssoc (Word.whiskerL X (Word.assocInv Y W Z)) (Word.assocInv X (Y.tensor W) Z) (Word.whiskerR (wHexSTgt X Y W) Z)))))))
/-- Right, after `R6`: the tensorator of `R6` back. -/
def c31R₃ : Cell (w31R6t X Y Z W) (w31Q X Y Z W) :=
  (Cell.trans (Cell.trans (Cell.compL ((Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))).comp ((Word.whiskerL X (Word.assocInv Y W Z)).comp (Word.assocInv X (Y.tensor W) Z))) (Cell.compId (Word.whiskerR (wHexSSrc X Y W) Z))) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) ((Word.whiskerL X (Word.assocInv Y W Z)).comp (Word.assocInv X (Y.tensor W) Z)) (Word.whiskerR (wHexSSrc X Y W) Z)) (Cell.compL (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) (Cell.compAssoc (Word.whiskerL X (Word.assocInv Y W Z)) (Word.assocInv X (Y.tensor W) Z) (Word.whiskerR (wHexSSrc X Y W) Z))))) (Cell.compL (Word.whiskerL X (Word.whiskerL Y (Word.braid Z W))) (Cell.compL (Word.whiskerL X (Word.assocInv Y W Z)) (Cell.compL (Word.assocInv X (Y.tensor W) Z) (Cell.symm (Cell.trans (Cell.compL (Word.whiskerR (Word.assocInv X Y W) Z) (Cell.whiskerRComp (Word.braid (X.tensor Y) W) (Word.assocInv W X Y) Z)) (Cell.whiskerRComp (Word.assocInv X Y W) ((Word.braid (X.tensor Y) W).comp (Word.assocInv W X Y)) Z)))))))

/-- **Axiom (3,1) in the transport vocabulary.** The left side is the hexagon `hexS (X ⊗ Y) Z W` in its context; the right
side is `hexS X (Y ⊗ Z) W`, then `U_X ⊗ hexS Y Z W`, then `(hexS X Y W ⊗ U_Z)⁻¹`, each in its context; all bookkeeping of
`shuffle_3_1` (reversed pentagonators, `braidNat` at an associator, the unit constraints with `assocInvNat`, the
tensorators) is `rebr`. -/
theorem shuffle31_rebrConj :
    rebrConj (w31P X Y Z W) (w31Q X Y Z W)
        (ctxIso (Word.assocInv X Y (Z.tensor W)) (hexSW (X.tensor Y) Z W) (Word.whiskerR (Word.assocInv W X Y) Z))
        (by braids_eq) (by braids_eq) =
      rebrConj (w31P X Y Z W) (w31M₁ X Y Z W)
          (ctxIso (Word.whiskerL X (Word.assocInv Y Z W)) (hexSW X (Y.tensor Z) W) (Word.assocInv (W.tensor X) Y Z))
          (by braids_eq) (by braids_eq) ≪≫
        rebrConj (w31M₁ X Y Z W) (w31M₂ X Y Z W) (ctxIso (Word.id _) (tlW X (hexSW Y Z W)) (w31Post₄ X Y Z W)) (by braids_eq) (by braids_eq) ≪≫
        rebrConj (w31M₂ X Y Z W) (w31Q X Y Z W) (ctxIso (w31Pre₆ X Y Z W) (trW (hexSW X Y W) Z).symm (Word.id _)) (by braids_eq) (by braids_eq) := by
  dsimp only [rebrConj]
  rw [rebr_eq_cell (c31L₀ X Y Z W), rebr_eq_cell (c31L₁ X Y Z W), rebr_eq_cell (c31R₀ X Y Z W), rebr_refl (w31M₁ X Y Z W),
    rebr_eq_cell (c31R₁ X Y Z W), rebr_eq_cell (c31R₂ X Y Z W), rebr_refl (w31M₂ X Y Z W), rebr_eq_cell (c31R₃ X Y Z W)]
  ext
  dsimp only [c31L₀, c31L₁, c31R₀, c31R₁, c31R₂, c31R₃, Cell.eval, ctxIso, hexSW, tlW, trW, tlIso, trIso, tensorIsoL, tensorIsoR,
    Word.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, PrelaxFunctor.map₂Iso, Iso.prod]
  simp only [pentRevCell_eval]
  refine Eq.trans ?_ (Eq.trans (shuffle_3_1 X.eval Y.eval Z.eval W.eval) ?_)
  · dsimp only [tensorIdLeft, tensorIdRight, PrelaxFunctor.map₂Iso, Iso.prod, Iso.refl]
    bicategory
  · dsimp only [tensorRightIso₃₃, tensorLeftIso₃₃, tensorRightComp₃, tensorLeftComp₃, tensorIdLeft, tensorIdRight, whiskerLeftIso,
      whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, PrelaxFunctor.map₂Iso, Iso.prod]
    bicategory

end Shuffle31

section HexS3Words

variable {B : Type u} {a b : Obj B} (X Y Z W : Obj B) (pre : Word a (X.tensor (Y.tensor (Z.tensor W))))
  (post : Word (((W.tensor X).tensor Y).tensor Z) b)

theorem braids_hs3_s1 : ((pre.comp (Word.assocInv X Y (Z.tensor W))).comp ((wHexSSrc (X.tensor Y) Z W).comp ((Word.whiskerR (Word.assocInv W X Y) Z).comp post))).braids = (pre.comp ((w31P X Y Z W).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_hs3_s1' : ((pre.comp (Word.whiskerL X (Word.assocInv Y Z W))).comp ((wHexSSrc X (Y.tensor Z) W).comp ((Word.assocInv (W.tensor X) Y Z).comp post))).braids = (pre.comp ((w31P X Y Z W).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]
theorem braids_hs3_s2 : ((pre.comp (w31Pre₆ X Y Z W)).comp ((Word.whiskerR (wHexSSrc X Y W) Z).comp ((Word.id (((W.tensor X).tensor Y).tensor Z)).comp post))).braids = (pre.comp ((w31Q X Y Z W).comp post)).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end HexS3Words

section HexS3

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] {a b : Obj B} (X Y Z W : Obj B)
  (pre : Word a (X.tensor (Y.tensor (Z.tensor W)))) (post : Word (((W.tensor X).tensor Y).tensor Z) b)

/-- **Hexagon coherence for `S`, pair form** (`hsCP_hexS3`): `S_{X⊗Y,Z,W}` then `S_{X,Y,W} ⊗ Z` equals `S_{X,Y⊗Z,W}` then
`X ⊗ S_{Y,Z,W}`, in the contexts of axiom (3,1) (`shuffle31_rebrConj`) conjugated by `pre ⊙ _ ⊙ post`, stations free. -/
theorem hexS3_rebrConj {A M N C : Word a b}
    (h₁ : A.braids = ((pre.comp (Word.assocInv X Y (Z.tensor W))).comp ((wHexSSrc (X.tensor Y) Z W).comp ((Word.whiskerR (Word.assocInv W X Y) Z).comp post))).braids)
    (k₁ : ((pre.comp (Word.assocInv X Y (Z.tensor W))).comp ((wHexSTgt (X.tensor Y) Z W).comp ((Word.whiskerR (Word.assocInv W X Y) Z).comp post))).braids = M.braids)
    (k₁' : M.braids = ((pre.comp (w31Pre₆ X Y Z W)).comp ((Word.whiskerR (wHexSSrc X Y W) Z).comp ((Word.id (((W.tensor X).tensor Y).tensor Z)).comp post))).braids)
    (h₂ : ((pre.comp (w31Pre₆ X Y Z W)).comp ((Word.whiskerR (wHexSTgt X Y W) Z).comp ((Word.id (((W.tensor X).tensor Y).tensor Z)).comp post))).braids = C.braids)
    (h₁' : A.braids = ((pre.comp (Word.whiskerL X (Word.assocInv Y Z W))).comp ((wHexSSrc X (Y.tensor Z) W).comp ((Word.assocInv (W.tensor X) Y Z).comp post))).braids)
    (l₁ : ((pre.comp (Word.whiskerL X (Word.assocInv Y Z W))).comp ((wHexSTgt X (Y.tensor Z) W).comp ((Word.assocInv (W.tensor X) Y Z).comp post))).braids = N.braids)
    (l₁' : N.braids = ((pre.comp (Word.id (X.tensor (Y.tensor (Z.tensor W))))).comp ((Word.whiskerL X (wHexSSrc Y Z W)).comp ((w31Post₄ X Y Z W).comp post))).braids)
    (h₂' : ((pre.comp (Word.id (X.tensor (Y.tensor (Z.tensor W))))).comp ((Word.whiskerL X (wHexSTgt Y Z W)).comp ((w31Post₄ X Y Z W).comp post))).braids = C.braids) :
    rebrConj A M (ctxIso (pre.comp (Word.assocInv X Y (Z.tensor W))) (hexSW (X.tensor Y) Z W) ((Word.whiskerR (Word.assocInv W X Y) Z).comp post)) h₁ k₁ ≪≫
      rebrConj M C (ctxIso (pre.comp (w31Pre₆ X Y Z W)) (trW (hexSW X Y W) Z) ((Word.id (((W.tensor X).tensor Y).tensor Z)).comp post)) k₁' h₂ =
    rebrConj A N (ctxIso (pre.comp (Word.whiskerL X (Word.assocInv Y Z W))) (hexSW X (Y.tensor Z) W) ((Word.assocInv (W.tensor X) Y Z).comp post)) h₁' l₁ ≪≫
      rebrConj N C (ctxIso (pre.comp (Word.id (X.tensor (Y.tensor (Z.tensor W))))) (tlW X (hexSW Y Z W)) ((w31Post₄ X Y Z W).comp post)) l₁' h₂' := by
  have hB := congrArg (fun t => ctxIso pre t post) (shuffle31_rebrConj X Y Z W)
  rw [ctxIso_trans, ctxIso_trans, ctxIso_rebrConj, ctxIso_rebrConj, ctxIso_rebrConj, ctxIso_rebrConj, rebrConj_ctx_nest,
    rebrConj_ctx_nest, rebrConj_ctx_nest, rebrConj_ctx_nest] at hB
  have key := congrArg Iso.hom hB
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc] at key
  rw [← ctxIso_inv] at key
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]
  rw [← rebr_hom_trans_assoc A (pre.comp ((w31P X Y Z W).comp post)) ((pre.comp (Word.assocInv X Y (Z.tensor W))).comp ((wHexSSrc (X.tensor Y) Z W).comp ((Word.whiskerR (Word.assocInv W X Y) Z).comp post))) (h₁.trans (braids_hs3_s1 X Y Z W pre post)) (braids_hs3_s1 X Y Z W pre post).symm,
    ← rebr_hom_trans_assoc A (pre.comp ((w31P X Y Z W).comp post)) ((pre.comp (Word.whiskerL X (Word.assocInv Y Z W))).comp ((wHexSSrc X (Y.tensor Z) W).comp ((Word.assocInv (W.tensor X) Y Z).comp post))) (h₁.trans (braids_hs3_s1 X Y Z W pre post)) (braids_hs3_s1' X Y Z W pre post).symm]
  rw [cancel_epi]
  rw [← cancel_mono ((rebr C ((pre.comp (w31Pre₆ X Y Z W)).comp ((Word.whiskerR (wHexSTgt X Y W) Z).comp ((Word.id (((W.tensor X).tensor Y).tensor Z)).comp post))) h₂.symm).hom ≫
    (ctxIso (pre.comp (w31Pre₆ X Y Z W)) (trW (hexSW X Y W) Z).symm ((Word.id (((W.tensor X).tensor Y).tensor Z)).comp post)).hom ≫
    (rebr ((pre.comp (w31Pre₆ X Y Z W)).comp ((Word.whiskerR (wHexSSrc X Y W) Z).comp ((Word.id (((W.tensor X).tensor Y).tensor Z)).comp post))) (pre.comp ((w31Q X Y Z W).comp post)) (braids_hs3_s2 X Y Z W pre post)).hom)]
  simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp]
  rw [← ctxIso_inv, Iso.hom_inv_id_assoc, rebr_hom_trans]
  exact key

end HexS3

section HexS3Pair

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] (X Y Z W : Obj B)

/-- Bookkeeping words of the hexS3 critical pair (the generated contexts of `hsCP_hexS3L/R`, read off `Ctx.pre`/`Ctx.post`). -/
abbrev hs3qL1 : Word (X.tensor (Y.tensor (Z.tensor W))) ((X.tensor (Y.tensor Z)).tensor W) :=
  (Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W)
abbrev hs3qL2 : Word (X.tensor (Y.tensor (Z.tensor W))) (X.tensor ((Y.tensor Z).tensor W)) := Word.whiskerL X (Word.assocInv Y Z W)
abbrev hs3pL2 : Word (X.tensor (W.tensor (Y.tensor Z))) (W.tensor (X.tensor (Y.tensor Z))) :=
  (Word.assocInv X W (Y.tensor Z)).comp ((Word.whiskerR (Word.braid X W) (Y.tensor Z)).comp (Word.assoc W X (Y.tensor Z)))
abbrev hs3qR1 : Word (X.tensor (Y.tensor (Z.tensor W))) (((X.tensor Y).tensor Z).tensor W) :=
  (Word.assocInv X Y (Z.tensor W)).comp (Word.assocInv (X.tensor Y) Z W)
abbrev hs3pR1 : Word (W.tensor ((X.tensor Y).tensor Z)) (W.tensor (X.tensor (Y.tensor Z))) := Word.whiskerL W (Word.assoc X Y Z)
abbrev hs3qR2 : Word (X.tensor (Y.tensor (Z.tensor W))) (((X.tensor Y).tensor W).tensor Z) :=
  ((Word.assocInv X Y (Z.tensor W)).comp ((Word.whiskerL (X.tensor Y) (Word.braid Z W)).comp (Word.assoc X Y (W.tensor Z)))).comp
    ((Word.assocInv X Y (W.tensor Z)).comp (Word.assocInv (X.tensor Y) W Z))
abbrev hs3pR2 : Word ((W.tensor (X.tensor Y)).tensor Z) (W.tensor (X.tensor (Y.tensor Z))) :=
  (Word.assoc W (X.tensor Y) Z).comp (Word.whiskerL W (Word.assoc X Y Z))
/-- The braid-free word from axiom (3,1)'s target object to the pair's. -/
abbrev hs3post : Word (((W.tensor X).tensor Y).tensor Z) (W.tensor (X.tensor (Y.tensor Z))) :=
  (Word.assoc (W.tensor X) Y Z).comp (Word.assoc W X (Y.tensor Z))

variable {a b : Obj B} (pre : Word a (X.tensor (Y.tensor (Z.tensor W)))) (post : Word (W.tensor (X.tensor (Y.tensor Z))) b)

/-- Stations of the hexS3 pair: sources and targets of its four framed cells, in a free outer context `pre`/`post`. -/
abbrev hs3sL1 : Word a b := (pre.comp (hs3qL1 X Y Z W)).comp ((Word.braid (X.tensor (Y.tensor Z)) W).comp post)
abbrev hs3tL1 : Word a b := (pre.comp (hs3qL1 X Y Z W)).comp ((wS₁Tgt X (Y.tensor Z) W).comp post)
abbrev hs3sL2 : Word a b :=
  (pre.comp (hs3qL2 X Y Z W)).comp ((Word.whiskerL X (Word.braid (Y.tensor Z) W)).comp ((hs3pL2 X Y Z W).comp post))
abbrev hs3tL2 : Word a b := (pre.comp (hs3qL2 X Y Z W)).comp ((Word.whiskerL X (wS₁Tgt Y Z W)).comp ((hs3pL2 X Y Z W).comp post))
abbrev hs3sR1 : Word a b :=
  (pre.comp (hs3qR1 X Y Z W)).comp ((Word.braid ((X.tensor Y).tensor Z) W).comp ((hs3pR1 X Y Z W).comp post))
abbrev hs3tR1 : Word a b := (pre.comp (hs3qR1 X Y Z W)).comp ((wS₁Tgt (X.tensor Y) Z W).comp ((hs3pR1 X Y Z W).comp post))
abbrev hs3sR2 : Word a b :=
  (pre.comp (hs3qR2 X Y Z W)).comp ((Word.whiskerR (Word.braid (X.tensor Y) W) Z).comp ((hs3pR2 X Y Z W).comp post))
abbrev hs3tR2 : Word a b := (pre.comp (hs3qR2 X Y Z W)).comp ((Word.whiskerR (wS₁Tgt X Y W) Z).comp ((hs3pR2 X Y Z W).comp post))

/-- The hexS3 critical pair in `rebrConj` form, with free stations and plain proof binders (applied by `exact`): the two
framed hexagons `S₁(X,Y⊗Z,W) · (X ⊗ S₁(Y,Z,W))` equal `S₁(X⊗Y,Z,W) · (S₁(X,Y,W) ⊗ Z)` in their generated contexts. Proof: each
framed cell is unframed by `hexSVar₁W_rebrConj` (through `tlW_ctx_eq`/`trW_ctx_eq` under the whiskers), the contexts are
aligned by `rebrConj_ctx`, and the result is `hexS3_rebrConj`, the (3,1) shuffle axiom in a context. -/
theorem hexS3_pair {A M N C : Word a b}
    (h₁ : A.braids = (hs3sL1 X Y Z W pre post).braids) (k₁ : (hs3tL1 X Y Z W pre post).braids = M.braids)
    (k₁' : M.braids = (hs3sL2 X Y Z W pre post).braids) (h₂ : (hs3tL2 X Y Z W pre post).braids = C.braids)
    (h₁' : A.braids = (hs3sR1 X Y Z W pre post).braids) (l₁ : (hs3tR1 X Y Z W pre post).braids = N.braids)
    (l₁' : N.braids = (hs3sR2 X Y Z W pre post).braids) (h₂' : (hs3tR2 X Y Z W pre post).braids = C.braids) :
    rebrConj A M (ctxIso (pre.comp (hs3qL1 X Y Z W)) (hexSVar₁W X (Y.tensor Z) W) post) h₁ k₁ ≪≫
      rebrConj M C (ctxIso (pre.comp (hs3qL2 X Y Z W)) (tlW X (hexSVar₁W Y Z W)) ((hs3pL2 X Y Z W).comp post)) k₁' h₂ =
    rebrConj A N (ctxIso (pre.comp (hs3qR1 X Y Z W)) (hexSVar₁W (X.tensor Y) Z W) ((hs3pR1 X Y Z W).comp post)) h₁' l₁ ≪≫
      rebrConj N C (ctxIso (pre.comp (hs3qR2 X Y Z W)) (trW (hexSVar₁W X Y W) Z) ((hs3pR2 X Y Z W).comp post)) l₁' h₂' := by
  rw [hexSVar₁W_rebrConj X (Y.tensor Z) W, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [hexSVar₁W_rebrConj Y Z W, rebrConj_tlW, ctxIso_rebrConj, rebrConj_conj, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj,
    rebrConj_ctx_nest]
  rw [hexSVar₁W_rebrConj (X.tensor Y) Z W, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [hexSVar₁W_rebrConj X Y W, rebrConj_trW, ctxIso_rebrConj, rebrConj_conj, trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj,
    rebrConj_ctx_nest]
  rw [rebrConj_ctx (hexSW X (Y.tensor Z) W) ((pre.comp (hs3qL1 X Y Z W)).comp (Word.assoc X (Y.tensor Z) W))
      (pre.comp (Word.whiskerL X (Word.assocInv Y Z W))) ((Word.assoc W X (Y.tensor Z)).comp post)
      ((Word.assocInv (W.tensor X) Y Z).comp ((hs3post X Y Z W).comp post))
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]),
    rebrConj_ctx (tlW X (hexSW Y Z W)) ((pre.comp (hs3qL2 X Y Z W)).comp (Word.whiskerL X (Word.assoc Y Z W)))
      (pre.comp (Word.id (X.tensor (Y.tensor (Z.tensor W)))))
      ((Word.whiskerL X (Word.assoc W Y Z)).comp ((hs3pL2 X Y Z W).comp post)) ((w31Post₄ X Y Z W).comp ((hs3post X Y Z W).comp post))
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]),
    rebrConj_ctx (hexSW (X.tensor Y) Z W) ((pre.comp (hs3qR1 X Y Z W)).comp (Word.assoc (X.tensor Y) Z W))
      (pre.comp (Word.assocInv X Y (Z.tensor W))) ((Word.assoc W (X.tensor Y) Z).comp ((hs3pR1 X Y Z W).comp post))
      ((Word.whiskerR (Word.assocInv W X Y) Z).comp ((hs3post X Y Z W).comp post))
      (by simp only [Word.braids, Word.braidsAux, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]),
    rebrConj_ctx (trW (hexSW X Y W) Z) ((pre.comp (hs3qR2 X Y Z W)).comp (Word.whiskerR (Word.assoc X Y W) Z))
      (pre.comp (w31Pre₆ X Y Z W)) ((Word.whiskerR (Word.assoc W X Y) Z).comp ((hs3pR2 X Y Z W).comp post))
      ((Word.id (((W.tensor X).tensor Y).tensor Z)).comp ((hs3post X Y Z W).comp post))
      (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil])
      (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil])]
  exact (hexS3_rebrConj X Y Z W pre ((hs3post X Y Z W).comp post) _ _ _ _ _ _ _ _).symm

end HexS3Pair

section PentVarCells

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The formal cell of `π_1(X,Y,Z,W)` (`pentVar₁`): the unit of `a_{X,Y,Z⊗W}` at the end, the inverse pentagon, the counit of `a_{X,Y,Z} ⊗ U_W` at the front. -/
def pentVar₁Cell (X Y Z W : Obj B) : Cell (((Word.whiskerR (Word.assocInv X Y Z) W).comp (Word.assoc (X.tensor Y) Z W))) (((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp (Word.assocInv X Y (Z.tensor W))))) :=
  (Cell.trans (Cell.trans (Cell.compL (Word.whiskerR (Word.assocInv X Y Z) W) (Cell.trans (Cell.symm (Cell.compId (Word.assoc (X.tensor Y) Z W))) (Cell.compL (Word.assoc (X.tensor Y) Z W) (Cell.symm (Cell.symm (Cell.assocUnit X Y (Z.tensor W))))))) (Cell.compL (Word.whiskerR (Word.assocInv X Y Z) W) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc (X.tensor Y) Z W) (Word.assoc X Y (Z.tensor W)) (Word.assocInv X Y (Z.tensor W)))) (Cell.trans (Cell.compR (Cell.symm (Cell.pentagon X Y Z W)) (Word.assocInv X Y (Z.tensor W))) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.assoc X Y Z) W) ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))) (Word.assocInv X Y (Z.tensor W))) (Cell.compL (Word.whiskerR (Word.assoc X Y Z) W) (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (Word.assoc Y Z W)) (Word.assocInv X Y (Z.tensor W))))))))) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.assocInv X Y Z) W) (Word.whiskerR (Word.assoc X Y Z) W) ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp (Word.assocInv X Y (Z.tensor W)))))) (Cell.trans (Cell.compR (Cell.trans (Cell.whiskerRComp (Word.assocInv X Y Z) (Word.assoc X Y Z) W) (Cell.trans (Cell.whiskerR (Cell.assocCounit X Y Z) W) (Cell.whiskerRId (X.tensor (Y.tensor Z)) W))) ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp (Word.assocInv X Y (Z.tensor W))))) (Cell.idComp ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp (Word.assocInv X Y (Z.tensor W))))))))

/-- `pentVar₁Cell` evaluates to `pentVar₁`. -/
theorem pentVar₁Cell_eval (X Y Z W : Obj B) :
    (pentVar₁Cell X Y Z W).eval = MonoidalBicategory.pentVar₁ X.eval Y.eval Z.eval W.eval := by
  ext
  simp only [pentVar₁Cell, Cell.eval, pentVar₁, varSrcLast, varTgtFirst, whiskerRightEquivCounit, tensorRightComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval, Obj.eval, tlIso, trIso, PrelaxFunctor.map₂Iso, Iso.prod]
  bicategory

/-- The formal cell of `π_2(X,Y,Z,W)` (`pentVar₂`): the counit of `a_{X⊗Y,Z,W}` backwards at the front, the inverse pentagon, the unit of `U_X ⊗ a_{Y,Z,W}` backwards at the end. -/
def pentVar₂Cell (X Y Z W : Obj B) : Cell (((Word.assoc X Y (Z.tensor W)).comp (Word.whiskerL X (Word.assocInv Y Z W)))) (((Word.assocInv (X.tensor Y) Z W).comp ((Word.whiskerR (Word.assoc X Y Z) W).comp (Word.assoc X (Y.tensor Z) W)))) :=
  (Cell.trans (Cell.trans (Cell.symm (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv (X.tensor Y) Z W) (Word.assoc (X.tensor Y) Z W) ((Word.assoc X Y (Z.tensor W)).comp (Word.whiskerL X (Word.assocInv Y Z W))))) (Cell.trans (Cell.compR (Cell.assocCounit (X.tensor Y) Z W) ((Word.assoc X Y (Z.tensor W)).comp (Word.whiskerL X (Word.assocInv Y Z W)))) (Cell.idComp ((Word.assoc X Y (Z.tensor W)).comp (Word.whiskerL X (Word.assocInv Y Z W))))))) (Cell.compL (Word.assocInv (X.tensor Y) Z W) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc (X.tensor Y) Z W) (Word.assoc X Y (Z.tensor W)) (Word.whiskerL X (Word.assocInv Y Z W)))) (Cell.trans (Cell.compR (Cell.symm (Cell.pentagon X Y Z W)) (Word.whiskerL X (Word.assocInv Y Z W))) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.assoc X Y Z) W) ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))) (Word.whiskerL X (Word.assocInv Y Z W))) (Cell.compL (Word.whiskerR (Word.assoc X Y Z) W) (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (Word.assoc Y Z W)) (Word.whiskerL X (Word.assocInv Y Z W))))))))) (Cell.compL (Word.assocInv (X.tensor Y) Z W) (Cell.compL (Word.whiskerR (Word.assoc X Y Z) W) (Cell.trans (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.trans (Cell.whiskerLComp X (Word.assoc Y Z W) (Word.assocInv Y Z W)) (Cell.trans (Cell.whiskerL X (Cell.symm (Cell.assocUnit Y Z W))) (Cell.whiskerLId X ((Y.tensor Z).tensor W))))) (Cell.compId (Word.assoc X (Y.tensor Z) W))))))

/-- `pentVar₂Cell` evaluates to `pentVar₂`. -/
theorem pentVar₂Cell_eval (X Y Z W : Obj B) :
    (pentVar₂Cell X Y Z W).eval = MonoidalBicategory.pentVar₂ X.eval Y.eval Z.eval W.eval := by
  ext
  simp only [pentVar₂Cell, Cell.eval, pentVar₂, varSrcFirst, varTgtLast, whiskerLeftEquivUnit, tensorLeftComp, bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Category.assoc]
  dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval, Obj.eval, tlIso, trIso, PrelaxFunctor.map₂Iso, Iso.prod]
  bicategory

/-- The formal cell of `π_3(X,Y,Z,W)` (`pentVar₃`): the unit of `U_X ⊗ a_{Y,Z,W}` at the end, the counit of `a_{X,Y,Z} ⊗ U_W` backwards at the front, the pentagon. -/
def pentVar₃Cell (X Y Z W : Obj B) : Cell ((Word.assoc X (Y.tensor Z) W)) (((Word.whiskerR (Word.assocInv X Y Z) W).comp ((Word.assoc (X.tensor Y) Z W).comp ((Word.assoc X Y (Z.tensor W)).comp (Word.whiskerL X (Word.assocInv Y Z W)))))) :=
  (Cell.trans (Cell.trans (Cell.trans (Cell.symm (Cell.compId (Word.assoc X (Y.tensor Z) W))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.symm (Cell.trans (Cell.whiskerLComp X (Word.assoc Y Z W) (Word.assocInv Y Z W)) (Cell.trans (Cell.whiskerL X (Cell.symm (Cell.assocUnit Y Z W))) (Cell.whiskerLId X ((Y.tensor Z).tensor W))))))) (Cell.symm (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.assocInv X Y Z) W) (Word.whiskerR (Word.assoc X Y Z) W) ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp (Word.whiskerL X (Word.assocInv Y Z W)))))) (Cell.trans (Cell.compR (Cell.trans (Cell.whiskerRComp (Word.assocInv X Y Z) (Word.assoc X Y Z) W) (Cell.trans (Cell.whiskerR (Cell.assocCounit X Y Z) W) (Cell.whiskerRId (X.tensor (Y.tensor Z)) W))) ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp (Word.whiskerL X (Word.assocInv Y Z W))))) (Cell.idComp ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp (Word.whiskerL X (Word.assocInv Y Z W))))))))) (Cell.compL (Word.whiskerR (Word.assocInv X Y Z) W) (Cell.trans (Cell.symm (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.assoc X Y Z) W) ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))) (Word.whiskerL X (Word.assocInv Y Z W))) (Cell.compL (Word.whiskerR (Word.assoc X Y Z) W) (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (Word.assoc Y Z W)) (Word.whiskerL X (Word.assocInv Y Z W)))))) (Cell.trans (Cell.compR (Cell.pentagon X Y Z W) (Word.whiskerL X (Word.assocInv Y Z W))) (Cell.compAssoc (Word.assoc (X.tensor Y) Z W) (Word.assoc X Y (Z.tensor W)) (Word.whiskerL X (Word.assocInv Y Z W)))))))

/-- `pentVar₃Cell` evaluates to `pentVar₃`. -/
theorem pentVar₃Cell_eval (X Y Z W : Obj B) :
    (pentVar₃Cell X Y Z W).eval = MonoidalBicategory.pentVar₃ X.eval Y.eval Z.eval W.eval := by
  ext
  simp only [pentVar₃Cell, Cell.eval, pentVar₃, varSrcFirst, varSrcLast, whiskerRightEquivCounit, whiskerLeftEquivUnit, tensorRightComp, tensorLeftComp, bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Category.assoc]
  dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval, Obj.eval, tlIso, trIso, PrelaxFunctor.map₂Iso, Iso.prod]
  bicategory

/-- The formal cell of `π_4(X,Y,Z,W)` (`pentVar₄`, the full reversal of `Θ`): the unit of `a_{X,Y⊗Z,W}` at the end, `Θ⁻¹` inside (the unit of `U_X ⊗ a`, the counit of `a ⊗ U_W` backwards, the pentagon), then the composite counit of the source word, cancelled from the middle outwards. -/
def pentVar₄Cell (X Y Z W : Obj B) : Cell (((Word.whiskerL X (Word.assoc Y Z W)).comp ((Word.assocInv X Y (Z.tensor W)).comp ((Word.assocInv (X.tensor Y) Z W).comp (Word.whiskerR (Word.assoc X Y Z) W))))) ((Word.assocInv X (Y.tensor Z) W)) :=
  (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compL (Word.assocInv X Y (Z.tensor W)) (Cell.compL (Word.assocInv (X.tensor Y) Z W) (Cell.trans (Cell.symm (Cell.compId (Word.whiskerR (Word.assoc X Y Z) W))) (Cell.compL (Word.whiskerR (Word.assoc X Y Z) W) (Cell.symm (Cell.symm (Cell.assocUnit X (Y.tensor Z) W)))))))) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compL (Word.assocInv X Y (Z.tensor W)) (Cell.compL (Word.assocInv (X.tensor Y) Z W) (Cell.compL (Word.whiskerR (Word.assoc X Y Z) W) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.symm (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL X (Word.assoc Y Z W)) (Word.whiskerL X (Word.assocInv Y Z W)) (Word.assocInv X (Y.tensor Z) W))) (Cell.trans (Cell.compR (Cell.trans (Cell.whiskerLComp X (Word.assoc Y Z W) (Word.assocInv Y Z W)) (Cell.trans (Cell.whiskerL X (Cell.symm (Cell.assocUnit Y Z W))) (Cell.whiskerLId X ((Y.tensor Z).tensor W)))) (Word.assocInv X (Y.tensor Z) W)) (Cell.idComp (Word.assocInv X (Y.tensor Z) W))))))))))) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compL (Word.assocInv X Y (Z.tensor W)) (Cell.compL (Word.assocInv (X.tensor Y) Z W) (Cell.compL (Word.whiskerR (Word.assoc X Y Z) W) (Cell.symm (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.assocInv X Y Z) W) (Word.whiskerR (Word.assoc X Y Z) W) ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W)))))) (Cell.trans (Cell.compR (Cell.trans (Cell.whiskerRComp (Word.assocInv X Y Z) (Word.assoc X Y Z) W) (Cell.trans (Cell.whiskerR (Cell.assocCounit X Y Z) W) (Cell.whiskerRId (X.tensor (Y.tensor Z)) W))) ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))))) (Cell.idComp ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))))))))))))) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compL (Word.assocInv X Y (Z.tensor W)) (Cell.compL (Word.assocInv (X.tensor Y) Z W) (Cell.compL (Word.whiskerR (Word.assoc X Y Z) W) (Cell.compL (Word.whiskerR (Word.assocInv X Y Z) W) (Cell.trans (Cell.symm (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.assoc X Y Z) W) ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))) ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))) (Cell.compL (Word.whiskerR (Word.assoc X Y Z) W) (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (Word.assoc Y Z W)) ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W)))))) (Cell.trans (Cell.compR (Cell.pentagon X Y Z W) ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))) (Cell.compAssoc (Word.assoc (X.tensor Y) Z W) (Word.assoc X Y (Z.tensor W)) ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))))))))))) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compL (Word.assocInv X Y (Z.tensor W)) (Cell.compL (Word.assocInv (X.tensor Y) Z W) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.assoc X Y Z) W) (Word.whiskerR (Word.assocInv X Y Z) W) ((Word.assoc (X.tensor Y) Z W).comp ((Word.assoc X Y (Z.tensor W)).comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W)))))) (Cell.trans (Cell.compR (Cell.trans (Cell.whiskerRComp (Word.assoc X Y Z) (Word.assocInv X Y Z) W) (Cell.trans (Cell.whiskerR (Cell.symm (Cell.assocUnit X Y Z)) W) (Cell.whiskerRId ((X.tensor Y).tensor Z) W))) ((Word.assoc (X.tensor Y) Z W).comp ((Word.assoc X Y (Z.tensor W)).comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))))) (Cell.idComp ((Word.assoc (X.tensor Y) Z W).comp ((Word.assoc X Y (Z.tensor W)).comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))))))))))) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compL (Word.assocInv X Y (Z.tensor W)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv (X.tensor Y) Z W) (Word.assoc (X.tensor Y) Z W) ((Word.assoc X Y (Z.tensor W)).comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))))) (Cell.trans (Cell.compR (Cell.assocCounit (X.tensor Y) Z W) ((Word.assoc X Y (Z.tensor W)).comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W)))) (Cell.idComp ((Word.assoc X Y (Z.tensor W)).comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))))))))) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv X Y (Z.tensor W)) (Word.assoc X Y (Z.tensor W)) ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W)))) (Cell.trans (Cell.compR (Cell.assocCounit X Y (Z.tensor W)) ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))) (Cell.idComp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))))))) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL X (Word.assoc Y Z W)) (Word.whiskerL X (Word.assocInv Y Z W)) (Word.assocInv X (Y.tensor Z) W))) (Cell.trans (Cell.compR (Cell.trans (Cell.whiskerLComp X (Word.assoc Y Z W) (Word.assocInv Y Z W)) (Cell.trans (Cell.whiskerL X (Cell.symm (Cell.assocUnit Y Z W))) (Cell.whiskerLId X ((Y.tensor Z).tensor W)))) (Word.assocInv X (Y.tensor Z) W)) (Cell.idComp (Word.assocInv X (Y.tensor Z) W)))))

/-- `pentVar₄Cell` evaluates to `pentVar₄`. -/
theorem pentVar₄Cell_eval (X Y Z W : Obj B) :
    (pentVar₄Cell X Y Z W).eval = MonoidalBicategory.pentVar₄ X.eval Y.eval Z.eval W.eval := by
  ext
  simp only [pentVar₄Cell, Cell.eval, pentVar₄, varTgtFirst, varTgtLast, fullMate, compCounit₂, whiskerRightEquivCounit, whiskerRightEquivUnit, whiskerLeftEquivUnit, tensorRightComp, tensorLeftComp, bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Category.assoc]
  dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval, Obj.eval, tlIso, trIso, PrelaxFunctor.map₂Iso, Iso.prod]
  bicategory

/-- The interchange square of the braidings is the atom `IC` on the words `b_('X', 'Z')`, `b_('Y', 'W')`. -/
theorem braidInterchange_eq_icW (X Y Z W : Obj B) :
    braidInterchange X.eval Y.eval Z.eval W.eval = icW (Word.braid X Z) (Word.braid Y W) := by
  ext
  simp only [braidInterchange, icW, blockInterchange, unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Category.assoc, Word.eval]
  rfl

end PentVarCells

section Shuffle22

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] (X Y Z W : Obj B)

/-! The words of axiom (2,2): `P''`, `Q''` and the stations around the hexagons and the interchange, named as in the docstring
of `shuffle_2_2` (`L1` = `R⁻¹_{X⊗Y,Z,W}`, `L4` = `S_{X,Y,Z⊗W}`; `R2` = `S_{X,Y,Z} ⊗ W`, `R3` = `Z ⊗ S_{X,Y,W}`, `R6` = `IC`,
`R13` = `(X ⊗ R_{Y,Z,W})⁻¹`, `R14` = `(R_{X,Z,W} ⊗ Y)⁻¹`). -/

/-- `P''`, the source word of axiom (2,2). -/
abbrev w22P : Word ((X.tensor (Y.tensor Z)).tensor W) (Z.tensor ((W.tensor X).tensor Y)) := ((Word.whiskerR (Word.assocInv X Y Z) W).comp ((Word.whiskerR (Word.braid (X.tensor Y) Z) W).comp ((Word.assoc Z (X.tensor Y) W).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y))))))
/-- `Q''`, the target word of axiom (2,2). -/
abbrev w22Q : Word ((X.tensor (Y.tensor Z)).tensor W) (Z.tensor ((W.tensor X).tensor Y)) := ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp ((Word.whiskerL X (Word.braid Y (Z.tensor W))).comp ((Word.assocInv X (Z.tensor W) Y).comp ((Word.whiskerR (Word.braid X (Z.tensor W)) Y).comp ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)))))))
abbrev w22Post₂ := ((Word.assoc (Z.tensor X) Y W).comp ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.assocInv X Y W)).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y))))))
abbrev w22Pre₃ := ((Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W).comp ((Word.whiskerR (Word.assocInv X Z Y) W).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W).comp ((Word.assoc (Z.tensor X) Y W).comp (Word.assoc Z X (Y.tensor W))))))
abbrev w22Pre₆ := ((Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W).comp ((Word.whiskerR (Word.assocInv X Z Y) W).comp (Word.assoc (X.tensor Z) Y W)))
abbrev w22Post₆ := ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))
abbrev w22Post₁₃ := ((Word.assocInv X Z (W.tensor Y)).comp ((Word.assocInv (X.tensor Z) W Y).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y))))))
abbrev w22Pre₁₄ := ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (Word.assoc Y Z W)).comp ((Word.whiskerL X (Word.braid Y (Z.tensor W))).comp ((Word.whiskerL X (Word.assoc Z W Y)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))))))
abbrev w22L1s := (Word.whiskerR (Word.assocInv X Y Z) W).comp ((wHexRTgt (X.tensor Y) Z W).comp (Word.whiskerL Z (Word.assocInv W X Y)))
abbrev w22M₁ := (Word.whiskerR (Word.assocInv X Y Z) W).comp ((wHexRSrc (X.tensor Y) Z W).comp (Word.whiskerL Z (Word.assocInv W X Y)))
abbrev w22L4s := ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))).comp ((wHexSSrc X Y (Z.tensor W)).comp ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)))
abbrev w22L4t := ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))).comp ((wHexSTgt X Y (Z.tensor W)).comp ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)))
abbrev w22R2s := (Word.id ((X.tensor (Y.tensor Z)).tensor W)).comp ((Word.whiskerR (wHexSSrc X Y Z) W).comp (w22Post₂ X Y Z W))
abbrev w22M₂ := (Word.id ((X.tensor (Y.tensor Z)).tensor W)).comp ((Word.whiskerR (wHexSTgt X Y Z) W).comp (w22Post₂ X Y Z W))
abbrev w22R3s := (w22Pre₃ X Y Z W).comp ((Word.whiskerL Z (wHexSSrc X Y W)).comp (Word.id (Z.tensor ((W.tensor X).tensor Y))))
abbrev w22M₃ := (w22Pre₃ X Y Z W).comp ((Word.whiskerL Z (wHexSTgt X Y W)).comp (Word.id (Z.tensor ((W.tensor X).tensor Y))))
abbrev w22R6s := (w22Pre₆ X Y Z W).comp (((Word.whiskerR (Word.braid X Z) (Y.tensor W)).comp (Word.whiskerL (Z.tensor X) (Word.braid Y W))).comp (w22Post₆ X Y Z W))
abbrev w22M₄ := (w22Pre₆ X Y Z W).comp (((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp (Word.whiskerR (Word.braid X Z) (W.tensor Y))).comp (w22Post₆ X Y Z W))
abbrev w22R13s := (Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRTgt Y Z W)).comp (w22Post₁₃ X Y Z W))
abbrev w22M₅ := (Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRSrc Y Z W)).comp (w22Post₁₃ X Y Z W))
abbrev w22R14s := (w22Pre₁₄ X Y Z W).comp ((Word.whiskerR (wHexRTgt X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))
abbrev w22R14t := (w22Pre₁₄ X Y Z W).comp ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))

/-! The bookkeeping stretches of the two sides as formal cells (generated by gen_shuffle22.py from the flattened words). -/

/-- Left, before `L1`: associators only. -/
def c22L0 : Cell (w22P X Y Z W) (w22L1s X Y Z W) := (Cell.symm (Cell.compL (Word.whiskerR (Word.assocInv X Y Z) W) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid (X.tensor Y) Z) W) ((Word.assoc Z (X.tensor Y) W).comp (Word.whiskerL Z (Word.braid (X.tensor Y) W))) (Word.whiskerL Z (Word.assocInv W X Y))) (Cell.compL (Word.whiskerR (Word.braid (X.tensor Y) Z) W) (Cell.compAssoc (Word.assoc Z (X.tensor Y) W) (Word.whiskerL Z (Word.braid (X.tensor Y) W)) (Word.whiskerL Z (Word.assocInv W X Y)))))))
/-- Left, between `L1` and `L4`: `L2` (`π_1(X,Y,Z,W)`), `L3` (`π_2(Z,W,X,Y)`). -/
def c22L1 : Cell (w22M₁ X Y Z W) (w22L4s X Y Z W) := (Cell.trans (Cell.trans (Cell.trans (Cell.compL (Word.whiskerR (Word.assocInv X Y Z) W) (Cell.trans (Cell.compAssoc (Word.assoc (X.tensor Y) Z W) ((Word.braid (X.tensor Y) (Z.tensor W)).comp (Word.assoc Z W (X.tensor Y))) (Word.whiskerL Z (Word.assocInv W X Y))) (Cell.compL (Word.assoc (X.tensor Y) Z W) (Cell.compAssoc (Word.braid (X.tensor Y) (Z.tensor W)) (Word.assoc Z W (X.tensor Y)) (Word.whiskerL Z (Word.assocInv W X Y)))))) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.assocInv X Y Z) W) (Word.assoc (X.tensor Y) Z W) ((Word.braid (X.tensor Y) (Z.tensor W)).comp ((Word.assoc Z W (X.tensor Y)).comp (Word.whiskerL Z (Word.assocInv W X Y)))))) (Cell.trans (Cell.compR (pentVar₁Cell X Y Z W) ((Word.braid (X.tensor Y) (Z.tensor W)).comp ((Word.assoc Z W (X.tensor Y)).comp (Word.whiskerL Z (Word.assocInv W X Y))))) (Cell.trans (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) ((Word.whiskerL X (Word.assoc Y Z W)).comp (Word.assocInv X Y (Z.tensor W))) ((Word.braid (X.tensor Y) (Z.tensor W)).comp ((Word.assoc Z W (X.tensor Y)).comp (Word.whiskerL Z (Word.assocInv W X Y))))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.compAssoc (Word.whiskerL X (Word.assoc Y Z W)) (Word.assocInv X Y (Z.tensor W)) ((Word.braid (X.tensor Y) (Z.tensor W)).comp ((Word.assoc Z W (X.tensor Y)).comp (Word.whiskerL Z (Word.assocInv W X Y)))))))))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compL (Word.assocInv X Y (Z.tensor W)) (Cell.compL (Word.braid (X.tensor Y) (Z.tensor W)) (pentVar₂Cell Z W X Y)))))) (Cell.symm (Cell.trans (Cell.compL ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))) (Cell.trans (Cell.compAssoc (Word.assocInv X Y (Z.tensor W)) ((Word.braid (X.tensor Y) (Z.tensor W)).comp (Word.assocInv (Z.tensor W) X Y)) ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y))) (Cell.compL (Word.assocInv X Y (Z.tensor W)) (Cell.compAssoc (Word.braid (X.tensor Y) (Z.tensor W)) (Word.assocInv (Z.tensor W) X Y) ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)))))) (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (Word.assoc Y Z W)) ((Word.assocInv X Y (Z.tensor W)).comp ((Word.braid (X.tensor Y) (Z.tensor W)).comp ((Word.assocInv (Z.tensor W) X Y).comp ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)))))))))
/-- Left, after `L4`: associators only. -/
def c22L2 : Cell (w22L4t X Y Z W) (w22Q X Y Z W) := (Cell.trans (Cell.compL ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.braid Y (Z.tensor W))) ((Word.assocInv X (Z.tensor W) Y).comp (Word.whiskerR (Word.braid X (Z.tensor W)) Y)) ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z.tensor W))) (Cell.compAssoc (Word.assocInv X (Z.tensor W) Y) (Word.whiskerR (Word.braid X (Z.tensor W)) Y) ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)))))) (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (Word.assoc Y Z W)) ((Word.whiskerL X (Word.braid Y (Z.tensor W))).comp ((Word.assocInv X (Z.tensor W) Y).comp ((Word.whiskerR (Word.braid X (Z.tensor W)) Y).comp ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)))))))
/-- Right, before `R2`: `R1` (`π_3(Z,X,Y,W)`), the tensorator of `R2`. -/
def c22R0 : Cell (w22P X Y Z W) (w22R2s X Y Z W) := (Cell.trans (Cell.trans (Cell.compL (Word.whiskerR (Word.assocInv X Y Z) W) (Cell.compL (Word.whiskerR (Word.braid (X.tensor Y) Z) W) (Cell.trans (Cell.compR (pentVar₃Cell Z X Y W) ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y)))) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.assocInv Z X Y) W) ((Word.assoc (Z.tensor X) Y W).comp ((Word.assoc Z X (Y.tensor W)).comp (Word.whiskerL Z (Word.assocInv X Y W)))) ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y)))) (Cell.compL (Word.whiskerR (Word.assocInv Z X Y) W) (Cell.trans (Cell.compAssoc (Word.assoc (Z.tensor X) Y W) ((Word.assoc Z X (Y.tensor W)).comp (Word.whiskerL Z (Word.assocInv X Y W))) ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y)))) (Cell.compL (Word.assoc (Z.tensor X) Y W) (Cell.compAssoc (Word.assoc Z X (Y.tensor W)) (Word.whiskerL Z (Word.assocInv X Y W)) ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y))))))))))) (Cell.trans (Cell.symm (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.assocInv X Y Z) W) ((Word.whiskerR (Word.braid (X.tensor Y) Z) W).comp (Word.whiskerR (Word.assocInv Z X Y) W)) ((Word.assoc (Z.tensor X) Y W).comp ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.assocInv X Y W)).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y))))))) (Cell.compL (Word.whiskerR (Word.assocInv X Y Z) W) (Cell.compAssoc (Word.whiskerR (Word.braid (X.tensor Y) Z) W) (Word.whiskerR (Word.assocInv Z X Y) W) ((Word.assoc (Z.tensor X) Y W).comp ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.assocInv X Y W)).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y)))))))))) (Cell.compR (Cell.trans (Cell.compL (Word.whiskerR (Word.assocInv X Y Z) W) (Cell.whiskerRComp (Word.braid (X.tensor Y) Z) (Word.assocInv Z X Y) W)) (Cell.whiskerRComp (Word.assocInv X Y Z) ((Word.braid (X.tensor Y) Z).comp (Word.assocInv Z X Y)) W)) ((Word.assoc (Z.tensor X) Y W).comp ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.assocInv X Y W)).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y))))))))) (Cell.symm (Cell.idComp ((Word.whiskerR (wHexSSrc X Y Z) W).comp ((Word.assoc (Z.tensor X) Y W).comp ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.assocInv X Y W)).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y))))))))))
/-- Right, between `R2` and `R3`: the tensorator of `R2` back, the tensorator of `R3`. -/
def c22R1 : Cell (w22M₂ X Y Z W) (w22R3s X Y Z W) := (Cell.trans (Cell.trans (Cell.trans (Cell.idComp ((Word.whiskerR (wHexSTgt X Y Z) W).comp ((Word.assoc (Z.tensor X) Y W).comp ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.assocInv X Y W)).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y)))))))) (Cell.trans (Cell.compR (Cell.symm (Cell.trans (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.whiskerRComp (Word.assocInv X Z Y) (Word.whiskerR (Word.braid X Z) Y) W)) (Cell.whiskerRComp (Word.whiskerL X (Word.braid Y Z)) ((Word.assocInv X Z Y).comp (Word.whiskerR (Word.braid X Z) Y)) W))) ((Word.assoc (Z.tensor X) Y W).comp ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.assocInv X Y W)).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y))))))) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) ((Word.whiskerR (Word.assocInv X Z Y) W).comp (Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W)) ((Word.assoc (Z.tensor X) Y W).comp ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.assocInv X Y W)).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y))))))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.compAssoc (Word.whiskerR (Word.assocInv X Z Y) W) (Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W) ((Word.assoc (Z.tensor X) Y W).comp ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.assocInv X Y W)).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp (Word.whiskerL Z (Word.assocInv W X Y))))))))))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.compL (Word.whiskerR (Word.assocInv X Z Y) W) (Cell.compL (Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W) (Cell.compL (Word.assoc (Z.tensor X) Y W) (Cell.compL (Word.assoc Z X (Y.tensor W)) (Cell.trans (Cell.compL (Word.whiskerL Z (Word.assocInv X Y W)) (Cell.whiskerLComp Z (Word.braid (X.tensor Y) W) (Word.assocInv W X Y))) (Cell.whiskerLComp Z (Word.assocInv X Y W) ((Word.braid (X.tensor Y) W).comp (Word.assocInv W X Y)))))))))) (Cell.symm (Cell.trans (Cell.compL ((Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W).comp ((Word.whiskerR (Word.assocInv X Z Y) W).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W).comp ((Word.assoc (Z.tensor X) Y W).comp (Word.assoc Z X (Y.tensor W)))))) (Cell.compId (Word.whiskerL Z (wHexSSrc X Y W)))) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) ((Word.whiskerR (Word.assocInv X Z Y) W).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W).comp ((Word.assoc (Z.tensor X) Y W).comp (Word.assoc Z X (Y.tensor W))))) (Word.whiskerL Z (wHexSSrc X Y W))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.assocInv X Z Y) W) ((Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W).comp ((Word.assoc (Z.tensor X) Y W).comp (Word.assoc Z X (Y.tensor W)))) (Word.whiskerL Z (wHexSSrc X Y W))) (Cell.compL (Word.whiskerR (Word.assocInv X Z Y) W) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W) ((Word.assoc (Z.tensor X) Y W).comp (Word.assoc Z X (Y.tensor W))) (Word.whiskerL Z (wHexSSrc X Y W))) (Cell.compL (Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W) (Cell.compAssoc (Word.assoc (Z.tensor X) Y W) (Word.assoc Z X (Y.tensor W)) (Word.whiskerL Z (wHexSSrc X Y W))))))))))))
/-- Right, between `R3` and `R6`: the tensorator of `R3` back, `R4` (`assocNat` at `(b_{X,Z}, U_Y, U_W)` with `tensorIdRight`),
`R5` (`assocNat⁻¹` at `(U_Z, U_X, b_{Y,W})` with `tensorIdLeft`). -/
def c22R2 : Cell (w22M₃ X Y Z W) (w22R6s X Y Z W) := (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.compL ((Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W).comp ((Word.whiskerR (Word.assocInv X Z Y) W).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W).comp ((Word.assoc (Z.tensor X) Y W).comp (Word.assoc Z X (Y.tensor W)))))) (Cell.compId (Word.whiskerL Z (wHexSTgt X Y W)))) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) ((Word.whiskerR (Word.assocInv X Z Y) W).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W).comp ((Word.assoc (Z.tensor X) Y W).comp (Word.assoc Z X (Y.tensor W))))) (Word.whiskerL Z (wHexSTgt X Y W))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.assocInv X Z Y) W) ((Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W).comp ((Word.assoc (Z.tensor X) Y W).comp (Word.assoc Z X (Y.tensor W)))) (Word.whiskerL Z (wHexSTgt X Y W))) (Cell.compL (Word.whiskerR (Word.assocInv X Z Y) W) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W) ((Word.assoc (Z.tensor X) Y W).comp (Word.assoc Z X (Y.tensor W))) (Word.whiskerL Z (wHexSTgt X Y W))) (Cell.compL (Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W) (Cell.compAssoc (Word.assoc (Z.tensor X) Y W) (Word.assoc Z X (Y.tensor W)) (Word.whiskerL Z (wHexSTgt X Y W)))))))))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.compL (Word.whiskerR (Word.assocInv X Z Y) W) (Cell.compL (Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W) (Cell.compL (Word.assoc (Z.tensor X) Y W) (Cell.compL (Word.assoc Z X (Y.tensor W)) (Cell.symm (Cell.trans (Cell.compL (Word.whiskerL Z (Word.whiskerL X (Word.braid Y W))) (Cell.whiskerLComp Z (Word.assocInv X W Y) (Word.whiskerR (Word.braid X W) Y))) (Cell.whiskerLComp Z (Word.whiskerL X (Word.braid Y W)) ((Word.assocInv X W Y).comp (Word.whiskerR (Word.braid X W) Y))))))))))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.compL (Word.whiskerR (Word.assocInv X Z Y) W) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.whiskerR (Word.braid X Z) Y) W) (Word.assoc (Z.tensor X) Y W) ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.whiskerL X (Word.braid Y W))).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))) (Cell.trans (Cell.compR (Cell.assocNatL (Word.braid X Z) Y W) ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.whiskerL X (Word.braid Y W))).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y)))))) (Cell.compAssoc (Word.assoc (X.tensor Z) Y W) (Word.whiskerR (Word.braid X Z) (Y.tensor W)) ((Word.assoc Z X (Y.tensor W)).comp ((Word.whiskerL Z (Word.whiskerL X (Word.braid Y W))).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))))))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.compL (Word.whiskerR (Word.assocInv X Z Y) W) (Cell.compL (Word.assoc (X.tensor Z) Y W) (Cell.compL (Word.whiskerR (Word.braid X Z) (Y.tensor W)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc Z X (Y.tensor W)) (Word.whiskerL Z (Word.whiskerL X (Word.braid Y W))) ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))) (Cell.trans (Cell.compR (Cell.symm (Cell.assocNatR Z X (Word.braid Y W))) ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y)))) (Cell.compAssoc (Word.whiskerL (Z.tensor X) (Word.braid Y W)) (Word.assoc Z X (W.tensor Y)) ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))))))) (Cell.symm (Cell.trans (Cell.compL ((Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W).comp ((Word.whiskerR (Word.assocInv X Z Y) W).comp (Word.assoc (X.tensor Z) Y W))) (Cell.compAssoc (Word.whiskerR (Word.braid X Z) (Y.tensor W)) (Word.whiskerL (Z.tensor X) (Word.braid Y W)) ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y)))))) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) ((Word.whiskerR (Word.assocInv X Z Y) W).comp (Word.assoc (X.tensor Z) Y W)) ((Word.whiskerR (Word.braid X Z) (Y.tensor W)).comp ((Word.whiskerL (Z.tensor X) (Word.braid Y W)).comp ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.compAssoc (Word.whiskerR (Word.assocInv X Z Y) W) (Word.assoc (X.tensor Z) Y W) ((Word.whiskerR (Word.braid X Z) (Y.tensor W)).comp ((Word.whiskerL (Z.tensor X) (Word.braid Y W)).comp ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))))))))
/-- Right, between `R6` and `R13`: `R7` (`π_1(X,Z,Y,W)`), `R8` (`π_2(Z,X,W,Y)`), `R9`, `R10` (`assocNat` at `(U_X, b_{Y,Z}, U_W)`,
`(U_Z, b_{X,W}, U_Y)⁻¹`), `R11`, `R12` (`tensorIdLeft` + `assocInvNat⁻¹`, `tensorIdRight` + `assocInvNat`), the tensorator of `R13`. -/
def c22R3 : Cell (w22M₄ X Y Z W) (w22R13s X Y Z W) := (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.compL ((Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W).comp ((Word.whiskerR (Word.assocInv X Z Y) W).comp (Word.assoc (X.tensor Z) Y W))) (Cell.compAssoc (Word.whiskerL (X.tensor Z) (Word.braid Y W)) (Word.whiskerR (Word.braid X Z) (W.tensor Y)) ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y)))))) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) ((Word.whiskerR (Word.assocInv X Z Y) W).comp (Word.assoc (X.tensor Z) Y W)) ((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.compAssoc (Word.whiskerR (Word.assocInv X Z Y) W) (Word.assoc (X.tensor Z) Y W) ((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y)))))))))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.assocInv X Z Y) W) (Word.assoc (X.tensor Z) Y W) ((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y)))))))) (Cell.trans (Cell.compR (pentVar₁Cell X Z Y W) ((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))) (Cell.trans (Cell.compAssoc (Word.assoc X (Z.tensor Y) W) ((Word.whiskerL X (Word.assoc Z Y W)).comp (Word.assocInv X Z (Y.tensor W))) ((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))) (Cell.compL (Word.assoc X (Z.tensor Y) W) (Cell.compAssoc (Word.whiskerL X (Word.assoc Z Y W)) (Word.assocInv X Z (Y.tensor W)) ((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))))))))) (Cell.compL (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Cell.compL (Word.assoc X (Z.tensor Y) W) (Cell.compL (Word.whiskerL X (Word.assoc Z Y W)) (Cell.compL (Word.assocInv X Z (Y.tensor W)) (Cell.compL (Word.whiskerL (X.tensor Z) (Word.braid Y W)) (Cell.compL (Word.whiskerR (Word.braid X Z) (W.tensor Y)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc Z X (W.tensor Y)) (Word.whiskerL Z (Word.assocInv X W Y)) (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y)))) (Cell.trans (Cell.compR (pentVar₂Cell Z X W Y) (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))) (Cell.trans (Cell.compAssoc (Word.assocInv (Z.tensor X) W Y) ((Word.whiskerR (Word.assoc Z X W) Y).comp (Word.assoc Z (X.tensor W) Y)) (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))) (Cell.compL (Word.assocInv (Z.tensor X) W Y) (Cell.compAssoc (Word.whiskerR (Word.assoc Z X W) Y) (Word.assoc Z (X.tensor W) Y) (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y)))))))))))))) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.whiskerL X (Word.braid Y Z)) W) (Word.assoc X (Z.tensor Y) W) ((Word.whiskerL X (Word.assoc Z Y W)).comp ((Word.assocInv X Z (Y.tensor W)).comp ((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assocInv (Z.tensor X) W Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.assoc Z (X.tensor W) Y).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))))))) (Cell.trans (Cell.compR (Cell.assocNatM X (Word.braid Y Z) W) ((Word.whiskerL X (Word.assoc Z Y W)).comp ((Word.assocInv X Z (Y.tensor W)).comp ((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assocInv (Z.tensor X) W Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.assoc Z (X.tensor W) Y).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y)))))))))) (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (Word.whiskerR (Word.braid Y Z) W)) ((Word.whiskerL X (Word.assoc Z Y W)).comp ((Word.assocInv X Z (Y.tensor W)).comp ((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assocInv (Z.tensor X) W Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.assoc Z (X.tensor W) Y).comp (Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y))))))))))))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.compL (Word.whiskerL X (Word.whiskerR (Word.braid Y Z) W)) (Cell.compL (Word.whiskerL X (Word.assoc Z Y W)) (Cell.compL (Word.assocInv X Z (Y.tensor W)) (Cell.compL (Word.whiskerL (X.tensor Z) (Word.braid Y W)) (Cell.compL (Word.whiskerR (Word.braid X Z) (W.tensor Y)) (Cell.compL (Word.assocInv (Z.tensor X) W Y) (Cell.compL (Word.whiskerR (Word.assoc Z X W) Y) (Cell.symm (Cell.assocNatM Z (Word.braid X W) Y))))))))))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.compL (Word.whiskerL X (Word.whiskerR (Word.braid Y Z) W)) (Cell.compL (Word.whiskerL X (Word.assoc Z Y W)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv X Z (Y.tensor W)) (Word.whiskerL (X.tensor Z) (Word.braid Y W)) ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assocInv (Z.tensor X) W Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y))))))) (Cell.trans (Cell.compR (Cell.symm (Cell.assocInvNatR X Z (Word.braid Y W))) ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assocInv (Z.tensor X) W Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y)))))) (Cell.compAssoc (Word.whiskerL X (Word.whiskerL Z (Word.braid Y W))) (Word.assocInv X Z (W.tensor Y)) ((Word.whiskerR (Word.braid X Z) (W.tensor Y)).comp ((Word.assocInv (Z.tensor X) W Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y)))))))))))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.compL (Word.whiskerL X (Word.whiskerR (Word.braid Y Z) W)) (Cell.compL (Word.whiskerL X (Word.assoc Z Y W)) (Cell.compL (Word.whiskerL X (Word.whiskerL Z (Word.braid Y W))) (Cell.compL (Word.assocInv X Z (W.tensor Y)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.braid X Z) (W.tensor Y)) (Word.assocInv (Z.tensor X) W Y) ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y))))) (Cell.trans (Cell.compR (Cell.assocInvNatL (Word.braid X Z) W Y) ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y)))) (Cell.compAssoc (Word.assocInv (X.tensor Z) W Y) (Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y) ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y)))))))))))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.trans (Cell.symm (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.whiskerR (Word.braid Y Z) W)) ((Word.whiskerL X (Word.assoc Z Y W)).comp (Word.whiskerL X (Word.whiskerL Z (Word.braid Y W)))) ((Word.assocInv X Z (W.tensor Y)).comp ((Word.assocInv (X.tensor Z) W Y).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y))))))) (Cell.compL (Word.whiskerL X (Word.whiskerR (Word.braid Y Z) W)) (Cell.compAssoc (Word.whiskerL X (Word.assoc Z Y W)) (Word.whiskerL X (Word.whiskerL Z (Word.braid Y W))) ((Word.assocInv X Z (W.tensor Y)).comp ((Word.assocInv (X.tensor Z) W Y).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y)))))))))) (Cell.compR (Cell.trans (Cell.compL (Word.whiskerL X (Word.whiskerR (Word.braid Y Z) W)) (Cell.whiskerLComp X (Word.assoc Z Y W) (Word.whiskerL Z (Word.braid Y W)))) (Cell.whiskerLComp X (Word.whiskerR (Word.braid Y Z) W) ((Word.assoc Z Y W).comp (Word.whiskerL Z (Word.braid Y W))))) ((Word.assocInv X Z (W.tensor Y)).comp ((Word.assocInv (X.tensor Z) W Y).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y))))))))))
/-- Right, between `R13` and `R14`: the tensorator of `R13` back, the tensorator of `R14`. -/
def c22R4 : Cell (w22M₅ X Y Z W) (w22R14s X Y Z W) := (Cell.trans (Cell.trans (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.trans (Cell.compR (Cell.symm (Cell.trans (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.whiskerLComp X (Word.braid Y (Z.tensor W)) (Word.assoc Z W Y))) (Cell.whiskerLComp X (Word.assoc Y Z W) ((Word.braid Y (Z.tensor W)).comp (Word.assoc Z W Y))))) ((Word.assocInv X Z (W.tensor Y)).comp ((Word.assocInv (X.tensor Z) W Y).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y))))))) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.assoc Y Z W)) ((Word.whiskerL X (Word.braid Y (Z.tensor W))).comp (Word.whiskerL X (Word.assoc Z W Y))) ((Word.assocInv X Z (W.tensor Y)).comp ((Word.assocInv (X.tensor Z) W Y).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y))))))) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compAssoc (Word.whiskerL X (Word.braid Y (Z.tensor W))) (Word.whiskerL X (Word.assoc Z W Y)) ((Word.assocInv X Z (W.tensor Y)).comp ((Word.assocInv (X.tensor Z) W Y).comp ((Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y).comp ((Word.whiskerR (Word.assoc Z X W) Y).comp ((Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y).comp (Word.assoc Z (W.tensor X) Y))))))))))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compL (Word.whiskerL X (Word.braid Y (Z.tensor W))) (Cell.compL (Word.whiskerL X (Word.assoc Z W Y)) (Cell.compL (Word.assocInv X Z (W.tensor Y)) (Cell.compL (Word.assocInv (X.tensor Z) W Y) (Cell.trans (Cell.symm (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y) ((Word.whiskerR (Word.assoc Z X W) Y).comp (Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y)) (Word.assoc Z (W.tensor X) Y)) (Cell.compL (Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y) (Cell.compAssoc (Word.whiskerR (Word.assoc Z X W) Y) (Word.whiskerR (Word.whiskerL Z (Word.braid X W)) Y) (Word.assoc Z (W.tensor X) Y))))) (Cell.compR (Cell.trans (Cell.compL (Word.whiskerR (Word.whiskerR (Word.braid X Z) W) Y) (Cell.whiskerRComp (Word.assoc Z X W) (Word.whiskerL Z (Word.braid X W)) Y)) (Cell.whiskerRComp (Word.whiskerR (Word.braid X Z) W) ((Word.assoc Z X W).comp (Word.whiskerL Z (Word.braid X W))) Y)) (Word.assoc Z (W.tensor X) Y)))))))))) (Cell.symm (Cell.trans (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) ((Word.whiskerL X (Word.assoc Y Z W)).comp ((Word.whiskerL X (Word.braid Y (Z.tensor W))).comp ((Word.whiskerL X (Word.assoc Z W Y)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))))) ((Word.whiskerR (wHexRTgt X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.assoc Y Z W)) ((Word.whiskerL X (Word.braid Y (Z.tensor W))).comp ((Word.whiskerL X (Word.assoc Z W Y)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y)))) ((Word.whiskerR (wHexRTgt X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.braid Y (Z.tensor W))) ((Word.whiskerL X (Word.assoc Z W Y)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))) ((Word.whiskerR (wHexRTgt X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z.tensor W))) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.assoc Z W Y)) ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y)) ((Word.whiskerR (wHexRTgt X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))) (Cell.compL (Word.whiskerL X (Word.assoc Z W Y)) (Cell.compAssoc (Word.assocInv X Z (W.tensor Y)) (Word.assocInv (X.tensor Z) W Y) ((Word.whiskerR (wHexRTgt X Z W) Y).comp (Word.assoc Z (W.tensor X) Y)))))))))))))
/-- Right, after `R14`: the tensorator of `R14` back, `R15` (`π_4(X,Z,W,Y)`). -/
def c22R5 : Cell (w22R14t X Y Z W) (w22Q X Y Z W) := (Cell.trans (Cell.trans (Cell.trans (Cell.compAssoc (Word.assoc X (Y.tensor Z) W) ((Word.whiskerL X (Word.assoc Y Z W)).comp ((Word.whiskerL X (Word.braid Y (Z.tensor W))).comp ((Word.whiskerL X (Word.assoc Z W Y)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))))) ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.assoc Y Z W)) ((Word.whiskerL X (Word.braid Y (Z.tensor W))).comp ((Word.whiskerL X (Word.assoc Z W Y)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y)))) ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.braid Y (Z.tensor W))) ((Word.whiskerL X (Word.assoc Z W Y)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))) ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))) (Cell.compL (Word.whiskerL X (Word.braid Y (Z.tensor W))) (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.assoc Z W Y)) ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y)) ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))) (Cell.compL (Word.whiskerL X (Word.assoc Z W Y)) (Cell.compAssoc (Word.assocInv X Z (W.tensor Y)) (Word.assocInv (X.tensor Z) W Y) ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))))))))))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compL (Word.whiskerL X (Word.braid Y (Z.tensor W))) (Cell.compL (Word.whiskerL X (Word.assoc Z W Y)) (Cell.compL (Word.assocInv X Z (W.tensor Y)) (Cell.compL (Word.assocInv (X.tensor Z) W Y) (Cell.trans (Cell.compR (Cell.symm (Cell.trans (Cell.compL (Word.whiskerR (Word.assoc X Z W) Y) (Cell.whiskerRComp (Word.braid X (Z.tensor W)) (Word.assoc Z W X) Y)) (Cell.whiskerRComp (Word.assoc X Z W) ((Word.braid X (Z.tensor W)).comp (Word.assoc Z W X)) Y))) (Word.assoc Z (W.tensor X) Y)) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.assoc X Z W) Y) ((Word.whiskerR (Word.braid X (Z.tensor W)) Y).comp (Word.whiskerR (Word.assoc Z W X) Y)) (Word.assoc Z (W.tensor X) Y)) (Cell.compL (Word.whiskerR (Word.assoc X Z W) Y) (Cell.compAssoc (Word.whiskerR (Word.braid X (Z.tensor W)) Y) (Word.whiskerR (Word.assoc Z W X) Y) (Word.assoc Z (W.tensor X) Y)))))))))))) (Cell.compL (Word.assoc X (Y.tensor Z) W) (Cell.compL (Word.whiskerL X (Word.assoc Y Z W)) (Cell.compL (Word.whiskerL X (Word.braid Y (Z.tensor W))) (Cell.trans (Cell.symm (Cell.trans (Cell.compAssoc (Word.whiskerL X (Word.assoc Z W Y)) ((Word.assocInv X Z (W.tensor Y)).comp ((Word.assocInv (X.tensor Z) W Y).comp (Word.whiskerR (Word.assoc X Z W) Y))) ((Word.whiskerR (Word.braid X (Z.tensor W)) Y).comp ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)))) (Cell.compL (Word.whiskerL X (Word.assoc Z W Y)) (Cell.trans (Cell.compAssoc (Word.assocInv X Z (W.tensor Y)) ((Word.assocInv (X.tensor Z) W Y).comp (Word.whiskerR (Word.assoc X Z W) Y)) ((Word.whiskerR (Word.braid X (Z.tensor W)) Y).comp ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)))) (Cell.compL (Word.assocInv X Z (W.tensor Y)) (Cell.compAssoc (Word.assocInv (X.tensor Z) W Y) (Word.whiskerR (Word.assoc X Z W) Y) ((Word.whiskerR (Word.braid X (Z.tensor W)) Y).comp ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y))))))))) (Cell.compR (pentVar₄Cell X Z W Y) ((Word.whiskerR (Word.braid X (Z.tensor W)) Y).comp ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)))))))))

/-- **Axiom (2,2) in the transport vocabulary.** The left side is `(hexR (X ⊗ Y) Z W)⁻¹` then `hexS X Y (Z ⊗ W)`, each in its
context; the right side is `hexS X Y Z ⊗ U_W`, `U_Z ⊗ hexS X Y W`, the interchange `icW b_{X,Z} b_{Y,W}`, `(U_X ⊗ hexR Y Z W)⁻¹`,
`(hexR X Z W ⊗ U_Y)⁻¹`, each in its context; all bookkeeping of `shuffle_2_2` (the pentagonator variations `π_1 … π_4`, the
naturalities of `a` and `a•` with the unit constraints, the tensorators) is `rebr`. -/
theorem shuffle22_rebrConj :
    rebrConj (w22P X Y Z W) (w22M₁ X Y Z W)
        (ctxIso (Word.whiskerR (Word.assocInv X Y Z) W) (hexW (X.tensor Y) Z W).symm (Word.whiskerL Z (Word.assocInv W X Y)))
        (by braids_eq) (by braids_eq) ≪≫
      rebrConj (w22M₁ X Y Z W) (w22Q X Y Z W) (ctxIso ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))) (hexSW X Y (Z.tensor W)) ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y))) (by braids_eq) (by braids_eq) =
    rebrConj (w22P X Y Z W) (w22M₂ X Y Z W) (ctxIso (Word.id _) (trW (hexSW X Y Z) W) (w22Post₂ X Y Z W)) (by braids_eq) (by braids_eq) ≪≫
      rebrConj (w22M₂ X Y Z W) (w22M₃ X Y Z W) (ctxIso (w22Pre₃ X Y Z W) (tlW Z (hexSW X Y W)) (Word.id _)) (by braids_eq) (by braids_eq) ≪≫
      rebrConj (w22M₃ X Y Z W) (w22M₄ X Y Z W) (ctxIso (w22Pre₆ X Y Z W) (icW (Word.braid X Z) (Word.braid Y W)) (w22Post₆ X Y Z W))
        (by braids_eq) (by braids_eq) ≪≫
      rebrConj (w22M₄ X Y Z W) (w22M₅ X Y Z W) (ctxIso (Word.assoc X (Y.tensor Z) W) (tlW X (hexW Y Z W)).symm (w22Post₁₃ X Y Z W)) (by braids_eq) (by braids_eq) ≪≫
      rebrConj (w22M₅ X Y Z W) (w22Q X Y Z W) (ctxIso (w22Pre₁₄ X Y Z W) (trW (hexW X Z W) Y).symm (Word.assoc Z (W.tensor X) Y)) (by braids_eq) (by braids_eq) := by
  have ax := shuffle_2_2 X.eval Y.eval Z.eval W.eval
  rw [braidInterchange_eq_icW] at ax
  dsimp only [rebrConj]
  rw [rebr_eq_cell (c22L0 X Y Z W), rebr_refl (w22M₁ X Y Z W), rebr_eq_cell (c22L1 X Y Z W), rebr_eq_cell (c22L2 X Y Z W),
    rebr_eq_cell (c22R0 X Y Z W), rebr_refl (w22M₂ X Y Z W), rebr_eq_cell (c22R1 X Y Z W), rebr_refl (w22M₃ X Y Z W),
    rebr_eq_cell (c22R2 X Y Z W), rebr_refl (w22M₄ X Y Z W), rebr_eq_cell (c22R3 X Y Z W), rebr_refl (w22M₅ X Y Z W),
    rebr_eq_cell (c22R4 X Y Z W), rebr_eq_cell (c22R5 X Y Z W)]
  ext
  dsimp only [c22L0, c22L1, c22L2, c22R0, c22R1, c22R2, c22R3, c22R4, c22R5, Cell.eval, ctxIso, hexW, hexSW, icW, tlW, trW, tlIso, trIso,
    tensorIsoL, tensorIsoR, Word.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, PrelaxFunctor.map₂Iso, Iso.prod]
  simp only [pentVar₁Cell_eval, pentVar₂Cell_eval, pentVar₃Cell_eval, pentVar₄Cell_eval]
  refine Eq.trans ?_ (Eq.trans ax ?_)
  · dsimp only [Obj.eval]
    bicategory
  · dsimp only [tensorRightIso₃₃, tensorLeftIso₃₃, tensorRightComp₃, tensorLeftComp₃, tensorIdLeft, tensorIdRight, icW, whiskerLeftIso,
      whiskerRightIso, Iso.trans, Iso.symm, Iso.refl, PrelaxFunctor.map₂Iso, Iso.prod, Obj.eval]
    bicategory

end Shuffle22

section NuSymmWords

variable {B : Type u} {a b : Obj B} (X Y : Obj B) (pre : Word a (X.tensor Y)) (post : Word (Y.tensor X) b)

/-- Stations of the symmetry step: `ν_{X,Y}` before a `b_{X,Y}`, and `ν_{Y,X}` after one. -/
abbrev nsS₁ : Word a b := pre.comp ((((Word.braid X Y).comp (Word.braid Y X))).comp ((Word.braid X Y).comp post))
abbrev nsT₁ : Word a b := pre.comp ((Word.id (X.tensor Y)).comp ((Word.braid X Y).comp post))
abbrev nsS₂ : Word a b := (pre.comp (Word.braid X Y)).comp (((Word.braid Y X).comp (Word.braid X Y)).comp post)
abbrev nsT₂ : Word a b := (pre.comp (Word.braid X Y)).comp ((Word.id (Y.tensor X)).comp post)

theorem braids_nsS : (nsS₂ X Y pre post).braids = (nsS₁ X Y pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc]
theorem braids_nsT : (nsT₁ X Y pre post).braids = (nsT₂ X Y pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append]

end NuSymmWords

section NuSymm

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {a b : Obj B} (X Y : Obj B)
  (pre : Word a (X.tensor Y)) (post : Word (Y.tensor X) b)

/-- Associators only. -/
def nsCellS : Cell (nsS₂ X Y pre post) (nsS₁ X Y pre post) := (Cell.trans (Cell.trans (Cell.compL (pre.comp (Word.braid X Y)) (Cell.compAssoc (Word.braid Y X) (Word.braid X Y) post)) (Cell.compAssoc pre (Word.braid X Y) ((Word.braid Y X).comp ((Word.braid X Y).comp post)))) (Cell.symm (Cell.compL pre (Cell.compAssoc (Word.braid X Y) (Word.braid Y X) ((Word.braid X Y).comp post)))))
/-- Associators and unitors only. -/
def nsCellT : Cell (nsT₁ X Y pre post) (nsT₂ X Y pre post) := (Cell.trans (Cell.compL pre (Cell.idComp ((Word.braid X Y).comp post))) (Cell.symm (Cell.trans (Cell.compL (pre.comp (Word.braid X Y)) (Cell.idComp post)) (Cell.compAssoc pre (Word.braid X Y) post))))

/-- **The symmetry axiom in the transport vocabulary**, stations free: `ν_{X,Y}` followed by a crossing `b_{X,Y}` is the crossing
followed by `ν_{Y,X}` (`SymmetricMonoidalBicategory.syllepsis_symmetry`, with the unitors and associators as `rebr`). -/
theorem nu_symm_rebrConj {A C : Word a b}
    (h₁ : A.braids = (nsS₁ X Y pre post).braids) (h₂ : (nsT₁ X Y pre post).braids = C.braids)
    (h₁' : A.braids = (nsS₂ X Y pre post).braids) (h₂' : (nsT₂ X Y pre post).braids = C.braids) :
    rebrConj A C (ctxIso pre (nuW X Y) ((Word.braid X Y).comp post)) h₁ h₂ =
      rebrConj A C (ctxIso (pre.comp (Word.braid X Y)) (nuW Y X) post) h₁' h₂' := by
  ext
  simp only [rebrConj_hom]
  rw [← rebr_hom_trans_assoc A (nsS₂ X Y pre post) (nsS₁ X Y pre post) h₁' (braids_nsS X Y pre post),
    ← rebr_hom_trans (nsT₁ X Y pre post) (nsT₂ X Y pre post) C (braids_nsT X Y pre post) h₂']
  rw [cancel_epi]
  simp only [← Category.assoc]
  rw [cancel_mono]
  simp only [Category.assoc]
  erw [rebr_eq_cell (nsCellS X Y pre post) _, rebr_eq_cell (nsCellT X Y pre post) _]
  have h : (syllepsis X.eval Y.eval).hom ▷ braid X.eval Y.eval =
      (α_ _ _ _).hom ≫ braid X.eval Y.eval ◁ (syllepsis Y.eval X.eval).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [← cancel_mono (λ_ (braid X.eval Y.eval)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact SymmetricMonoidalBicategory.syllepsis_symmetry X.eval Y.eval
  have h2 : (syllepsis X.eval Y.eval).hom ▷ (braid X.eval Y.eval ≫ post.eval) =
      (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ braid X.eval Y.eval ◁ (syllepsis Y.eval X.eval).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv) ▷
        post.eval ≫ (α_ _ _ _).hom := by
    rw [← h]; bicategory
  dsimp only [nsCellS, nsCellT, Cell.eval, ctxIso, nuW, Word.eval, Obj.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm,
    Iso.refl]
  erw [h2]
  bicategory

end NuSymm

section Shuffle22Pair

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] (X Y Z W : Obj B)

/-- The exchange data of the two inverse hexagons `R13`, `R14` of axiom (2,2): they act on the disjoint segments `X ⊗ R_{Y,Z,W}`
and `R_{X,Z,W} ⊗ Y` of the word, separated by `a•_{X,Z,W⊗Y} ⊙ a•_{X⊗Z,W,Y}`. -/
abbrev w22Mid : Word (X.tensor (Z.tensor (W.tensor Y))) (((X.tensor Z).tensor W).tensor Y) := ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))

/-- Axiom (2,2) with the two inverse hexagons exchanged into the critical pair's order (`R_{X,Z,W} ⊗ Y` before
`X ⊗ R_{Y,Z,W}`), by `rebrConj_exchange` after `rebrConj_ctx` alignments and a change of station. -/
theorem shuffle22_rebrConj' :
    rebrConj (w22P X Y Z W) (w22M₁ X Y Z W)
        (ctxIso (Word.whiskerR (Word.assocInv X Y Z) W) (hexW (X.tensor Y) Z W).symm (Word.whiskerL Z (Word.assocInv W X Y))) (by braids_eq) (by braids_eq) ≪≫
      rebrConj (w22M₁ X Y Z W) (w22Q X Y Z W) (ctxIso ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))) (hexSW X Y (Z.tensor W)) ((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y))) (by braids_eq) (by braids_eq) =
    rebrConj (w22P X Y Z W) (w22M₂ X Y Z W) (ctxIso (Word.id _) (trW (hexSW X Y Z) W) (w22Post₂ X Y Z W)) (by braids_eq) (by braids_eq) ≪≫
      rebrConj (w22M₂ X Y Z W) (w22M₃ X Y Z W) (ctxIso (w22Pre₃ X Y Z W) (tlW Z (hexSW X Y W)) (Word.id _)) (by braids_eq) (by braids_eq) ≪≫
      rebrConj (w22M₃ X Y Z W) (w22M₄ X Y Z W) (ctxIso (w22Pre₆ X Y Z W) (icW (Word.braid X Z) (Word.braid Y W)) (w22Post₆ X Y Z W)) (by braids_eq) (by braids_eq) ≪≫
      rebrConj (w22M₄ X Y Z W) (exM (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (wHexRTgt Y Z W)) (w22Mid X Y Z W) (Word.whiskerR (wHexRSrc X Z W) Y) (Word.assoc Z (W.tensor X) Y))
        (ctxIso ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRTgt Y Z W)).comp (w22Mid X Y Z W))) (trW (hexW X Z W) Y).symm (Word.assoc Z (W.tensor X) Y)) (by braids_eq) (by braids_eq) ≪≫
      rebrConj (exM (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (wHexRTgt Y Z W)) (w22Mid X Y Z W) (Word.whiskerR (wHexRSrc X Z W) Y) (Word.assoc Z (W.tensor X) Y)) (w22Q X Y Z W)
        (ctxIso (Word.assoc X (Y.tensor Z) W) (tlW X (hexW Y Z W)).symm ((w22Mid X Y Z W).comp ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y)))) (by braids_eq) (by braids_eq) := by
  have hB := shuffle22_rebrConj X Y Z W
  rw [rebrConj_ctx (tlW X (hexW Y Z W)).symm (Word.assoc X (Y.tensor Z) W) (Word.assoc X (Y.tensor Z) W) (w22Post₁₃ X Y Z W) ((w22Mid X Y Z W).comp ((Word.whiskerR (wHexRTgt X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))) (by braids_eq) (by braids_eq),
    rebrConj_ctx (trW (hexW X Z W) Y).symm (w22Pre₁₄ X Y Z W) ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRSrc Y Z W)).comp (w22Mid X Y Z W))) (Word.assoc Z (W.tensor X) Y) (Word.assoc Z (W.tensor X) Y) (by braids_eq) (by braids_eq),
    rebrConj_trans_rebrConj_mid (ctxIso (Word.assoc X (Y.tensor Z) W) (tlW X (hexW Y Z W)).symm ((w22Mid X Y Z W).comp ((Word.whiskerR (wHexRTgt X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))))
      (ctxIso ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRSrc Y Z W)).comp (w22Mid X Y Z W))) (trW (hexW X Z W) Y).symm (Word.assoc Z (W.tensor X) Y)) _ _ _ _
      (b' := exT1 (Word.assoc X (Y.tensor Z) W) (Word.whiskerL X (wHexRSrc Y Z W)) (w22Mid X Y Z W) (Word.whiskerR (wHexRTgt X Z W) Y) (Word.assoc Z (W.tensor X) Y)) (by braids_eq) (by braids_eq)] at hB
  rw [hB]
  exact congrArg (Iso.trans _) (congrArg (Iso.trans _) (congrArg (Iso.trans _)
    (rebrConj_exchange (Word.assoc X (Y.tensor Z) W) (tlW X (hexW Y Z W)).symm (w22Mid X Y Z W) (trW (hexW X Z W) Y).symm (Word.assoc Z (W.tensor X) Y) (by braids_eq) (by braids_eq) (by braids_eq) (by braids_eq))))


section PairFormWords

variable {B : Type u} {a b : Obj B} (X Y Z W : Obj B) (pre : Word a ((X.tensor (Y.tensor Z)).tensor W))
  (post : Word (Z.tensor ((W.tensor X).tensor Y)) b)

/-- Stations of the pair form of axiom (2,2) in an outer context `pre`/`post`: the sources and targets of its seven atoms. -/
abbrev w22W0 : Word a b := (pre.comp ((w22P X Y Z W).comp post))
abbrev w22Wn : Word a b := (pre.comp ((w22Q X Y Z W).comp post))
abbrev w22sS : Word a b := ((pre.comp ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W)))).comp ((wHexSSrc X Y (Z.tensor W)).comp (((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)).comp post)))
abbrev w22tS : Word a b := ((pre.comp ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W)))).comp ((wHexSTgt X Y (Z.tensor W)).comp (((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)).comp post)))
abbrev w22sXR : Word a b := ((pre.comp (Word.assoc X (Y.tensor Z) W)).comp ((Word.whiskerL X (wHexRSrc Y Z W)).comp ((((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y)).comp ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))).comp post)))
abbrev w22tXR : Word a b := ((pre.comp (Word.assoc X (Y.tensor Z) W)).comp ((Word.whiskerL X (wHexRTgt Y Z W)).comp ((((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y)).comp ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))).comp post)))
abbrev w22sRY : Word a b := ((pre.comp ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRTgt Y Z W)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))))).comp ((Word.whiskerR (wHexRSrc X Z W) Y).comp ((Word.assoc Z (W.tensor X) Y).comp post)))
abbrev w22tRY : Word a b := ((pre.comp ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRTgt Y Z W)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))))).comp ((Word.whiskerR (wHexRTgt X Z W) Y).comp ((Word.assoc Z (W.tensor X) Y).comp post)))
abbrev w22sHR : Word a b := ((pre.comp (Word.whiskerR (Word.assocInv X Y Z) W)).comp ((wHexRSrc (X.tensor Y) Z W).comp ((Word.whiskerL Z (Word.assocInv W X Y)).comp post)))
abbrev w22tHR : Word a b := ((pre.comp (Word.whiskerR (Word.assocInv X Y Z) W)).comp ((wHexRTgt (X.tensor Y) Z W).comp ((Word.whiskerL Z (Word.assocInv W X Y)).comp post)))
abbrev w22sSW : Word a b := ((pre.comp (Word.id ((X.tensor (Y.tensor Z)).tensor W))).comp ((Word.whiskerR (wHexSSrc X Y Z) W).comp ((w22Post₂ X Y Z W).comp post)))
abbrev w22tSW : Word a b := ((pre.comp (Word.id ((X.tensor (Y.tensor Z)).tensor W))).comp ((Word.whiskerR (wHexSTgt X Y Z) W).comp ((w22Post₂ X Y Z W).comp post)))
abbrev w22sZS : Word a b := ((pre.comp (w22Pre₃ X Y Z W)).comp ((Word.whiskerL Z (wHexSSrc X Y W)).comp ((Word.id (Z.tensor ((W.tensor X).tensor Y))).comp post)))
abbrev w22tZS : Word a b := ((pre.comp (w22Pre₃ X Y Z W)).comp ((Word.whiskerL Z (wHexSTgt X Y W)).comp ((Word.id (Z.tensor ((W.tensor X).tensor Y))).comp post)))
abbrev w22sIC : Word a b := ((pre.comp (w22Pre₆ X Y Z W)).comp (((Word.whiskerR (Word.braid X Z) (Y.tensor W)).comp (Word.whiskerL (Z.tensor X) (Word.braid Y W))).comp ((w22Post₆ X Y Z W).comp post)))
abbrev w22tIC : Word a b := ((pre.comp (w22Pre₆ X Y Z W)).comp (((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp (Word.whiskerR (Word.braid X Z) (W.tensor Y))).comp ((w22Post₆ X Y Z W).comp post)))

theorem braids_w22_sHRsS : (w22sHR X Y Z W pre post).braids = (w22sS X Y Z W pre post).braids := by braids_eq
theorem braids_w22_W0tHR : (w22W0 X Y Z W pre post).braids = (w22tHR X Y Z W pre post).braids := by braids_eq
theorem braids_w22_sRYtXR : (w22sRY X Y Z W pre post).braids = (w22tXR X Y Z W pre post).braids := by braids_eq
theorem braids_w22_sXRWn : (w22sXR X Y Z W pre post).braids = (w22Wn X Y Z W pre post).braids := by braids_eq

end PairFormWords

variable {a b : Obj B} (pre : Word a ((X.tensor (Y.tensor Z)).tensor W)) (post : Word (Z.tensor ((W.tensor X).tensor Y)) b)

/-- **Axiom (2,2), pair form** (`hsCP_shuffle22` on the unframed hexagons): `S_{X,Y,Z⊗W} · (X ⊗ R_{Y,Z,W}) · (R_{X,Z,W} ⊗ Y)` equals
`R_{X⊗Y,Z,W} · (S_{X,Y,Z} ⊗ W) · (Z ⊗ S_{X,Y,W}) · IC`, in the contexts of `shuffle22_rebrConj'` conjugated by `pre ⊙ _ ⊙ post`,
stations free (the three inverse hexagons of the axiom moved across at the hom level). -/
theorem shuffle22_pairform {A M N C M' N' K' : Word a b}
    (h₁ : A.braids = (w22sS X Y Z W pre post).braids) (k₁ : (w22tS X Y Z W pre post).braids = M.braids)
    (k₁' : M.braids = (w22sXR X Y Z W pre post).braids) (k₂ : (w22tXR X Y Z W pre post).braids = N.braids)
    (k₂' : N.braids = (w22sRY X Y Z W pre post).braids) (h₂ : (w22tRY X Y Z W pre post).braids = C.braids)
    (h₁' : A.braids = (w22sHR X Y Z W pre post).braids) (l₁ : (w22tHR X Y Z W pre post).braids = M'.braids)
    (l₁' : M'.braids = (w22sSW X Y Z W pre post).braids) (l₂ : (w22tSW X Y Z W pre post).braids = N'.braids)
    (l₂' : N'.braids = (w22sZS X Y Z W pre post).braids) (l₃ : (w22tZS X Y Z W pre post).braids = K'.braids)
    (l₃' : K'.braids = (w22sIC X Y Z W pre post).braids) (h₂' : (w22tIC X Y Z W pre post).braids = C.braids) :
    rebrConj A M (ctxIso (pre.comp ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W)))) (hexSW X Y (Z.tensor W)) (((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)).comp post)) h₁ k₁ ≪≫
      rebrConj M N (ctxIso (pre.comp (Word.assoc X (Y.tensor Z) W)) (tlW X (hexW Y Z W)) ((((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y)).comp ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))).comp post)) k₁' k₂ ≪≫
      rebrConj N C (ctxIso (pre.comp ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRTgt Y Z W)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))))) (trW (hexW X Z W) Y) ((Word.assoc Z (W.tensor X) Y).comp post)) k₂' h₂ =
    rebrConj A M' (ctxIso (pre.comp (Word.whiskerR (Word.assocInv X Y Z) W)) (hexW (X.tensor Y) Z W) ((Word.whiskerL Z (Word.assocInv W X Y)).comp post)) h₁' l₁ ≪≫
      rebrConj M' N' (ctxIso (pre.comp (Word.id ((X.tensor (Y.tensor Z)).tensor W))) (trW (hexSW X Y Z) W) ((w22Post₂ X Y Z W).comp post)) l₁' l₂ ≪≫
      rebrConj N' K' (ctxIso (pre.comp (w22Pre₃ X Y Z W)) (tlW Z (hexSW X Y W)) ((Word.id (Z.tensor ((W.tensor X).tensor Y))).comp post)) l₂' l₃ ≪≫
      rebrConj K' C (ctxIso (pre.comp (w22Pre₆ X Y Z W)) (icW (Word.braid X Z) (Word.braid Y W)) ((w22Post₆ X Y Z W).comp post)) l₃' h₂' := by
  have hB := congrArg (fun t => ctxIso pre t post) (shuffle22_rebrConj' X Y Z W)
  rw [ctxIso_trans, ctxIso_trans, ctxIso_trans, ctxIso_trans, ctxIso_trans, ctxIso_rebrConj, ctxIso_rebrConj, ctxIso_rebrConj,
    ctxIso_rebrConj, ctxIso_rebrConj, ctxIso_rebrConj, ctxIso_rebrConj, rebrConj_ctx_nest, rebrConj_ctx_nest, rebrConj_ctx_nest,
    rebrConj_ctx_nest, rebrConj_ctx_nest, rebrConj_ctx_nest, rebrConj_ctx_nest] at hB
  have key := congrArg Iso.hom hB
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc] at key
  rw [← ctxIso_inv, ← ctxIso_inv, ← ctxIso_inv] at key
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]
  rw [← rebr_hom_trans_assoc A (w22sHR X Y Z W pre post) (w22sS X Y Z W pre post) h₁' (braids_w22_sHRsS X Y Z W pre post)]
  rw [cancel_epi]
  rw [← cancel_epi ((rebr (w22W0 X Y Z W pre post) (w22tHR X Y Z W pre post) (braids_w22_W0tHR X Y Z W pre post)).hom ≫
    (ctxIso (pre.comp (Word.whiskerR (Word.assocInv X Y Z) W)) (hexW (X.tensor Y) Z W).symm ((Word.whiskerL Z (Word.assocInv W X Y)).comp post)).hom)]
  rw [← ctxIso_inv (pre.comp (Word.whiskerR (Word.assocInv X Y Z) W)) (hexW (X.tensor Y) Z W) ((Word.whiskerL Z (Word.assocInv W X Y)).comp post)]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc]
  simp only [rebr_hom_trans_assoc]
  rw [← cancel_mono ((rebr C (w22tRY X Y Z W pre post) h₂.symm).hom ≫ (ctxIso (pre.comp ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRTgt Y Z W)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))))) (trW (hexW X Z W) Y).symm ((Word.assoc Z (W.tensor X) Y).comp post)).hom ≫
    (rebr (w22sRY X Y Z W pre post) (w22tXR X Y Z W pre post) (braids_w22_sRYtXR X Y Z W pre post)).hom ≫ (ctxIso (pre.comp (Word.assoc X (Y.tensor Z) W)) (tlW X (hexW Y Z W)).symm ((((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y)).comp ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))).comp post)).hom ≫
    (rebr (w22sXR X Y Z W pre post) (w22Wn X Y Z W pre post) (braids_w22_sXRWn X Y Z W pre post)).hom)]
  simp only [Category.assoc, rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp]
  rw [← ctxIso_inv (pre.comp ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRTgt Y Z W)).comp ((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y))))) (trW (hexW X Z W) Y) ((Word.assoc Z (W.tensor X) Y).comp post), Iso.hom_inv_id_assoc]
  simp only [rebr_hom_trans_assoc, rebr_hom_self, Category.id_comp]
  rw [← ctxIso_inv (pre.comp (Word.assoc X (Y.tensor Z) W)) (tlW X (hexW Y Z W)) ((((Word.assocInv X Z (W.tensor Y)).comp (Word.assocInv (X.tensor Z) W Y)).comp ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))).comp post), Iso.hom_inv_id_assoc, rebr_hom_trans]
  exact key


end Shuffle22Pair

section Shuffle22PairFramed

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] (X Y Z W : Obj B)

/-- Bookkeeping words of the shuffle22 critical pair (the generated contexts of `hsCP_shuffle22L/R`, read off `Ctx.pre`/`Ctx.post`). -/
abbrev s22L2 : Word (X.tensor ((Z.tensor W).tensor Y)) (Z.tensor (W.tensor (X.tensor Y))) :=
  (Word.whiskerL X (Word.assoc Z W Y)).comp ((Word.whiskerL X (Word.assocInv Z W Y)).comp ((Word.assocInv X (Z.tensor W) Y).comp
    ((Word.whiskerR (Word.braid X (Z.tensor W)) Y).comp ((Word.assoc (Z.tensor W) X Y).comp (Word.assoc Z W (X.tensor Y))))))
abbrev s22Pa : Word (X.tensor (Y.tensor (Z.tensor W))) (X.tensor (Z.tensor (Y.tensor W))) :=
  (Word.whiskerL X (Word.assocInv Y Z W)).comp ((Word.whiskerL X (Word.whiskerR (Word.braid Y Z) W)).comp (Word.whiskerL X (Word.assoc Z Y W)))
abbrev s22L3 : Word (X.tensor (Y.tensor (Z.tensor W))) ((X.tensor (Z.tensor W)).tensor Y) :=
  (s22Pa X Y Z W).comp (((Word.assocInv X Z (Y.tensor W)).comp ((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp (Word.assoc X Z (W.tensor Y)))).comp
    ((Word.whiskerL X (Word.assocInv Z W Y)).comp (Word.assocInv X (Z.tensor W) Y)))
abbrev s22L3post : Word (((Z.tensor W).tensor X).tensor Y) (Z.tensor (W.tensor (X.tensor Y))) :=
  (Word.assoc (Z.tensor W) X Y).comp (Word.assoc Z W (X.tensor Y))
abbrev s22R2 : Word ((Z.tensor (X.tensor Y)).tensor W) (Z.tensor (W.tensor (X.tensor Y))) :=
  (Word.assoc Z (X.tensor Y) W).comp ((Word.whiskerL Z (Word.assoc X Y W)).comp ((Word.whiskerL Z (Word.assocInv X Y W)).comp
    (Word.whiskerL Z (Word.braid (X.tensor Y) W))))
abbrev s22R3 : Word (X.tensor (Y.tensor (Z.tensor W))) (Z.tensor ((X.tensor Y).tensor W)) :=
  (s22Pa X Y Z W).comp (((Word.assocInv X Z (Y.tensor W)).comp ((Word.whiskerR (Word.braid X Z) (Y.tensor W)).comp (Word.assoc Z X (Y.tensor W)))).comp
    (Word.whiskerL Z (Word.assocInv X Y W)))
abbrev s22R4pre : Word (X.tensor (Y.tensor (Z.tensor W))) ((X.tensor Z).tensor (Y.tensor W)) := (s22Pa X Y Z W).comp (Word.assocInv X Z (Y.tensor W))
abbrev s22R4post : Word ((Z.tensor X).tensor (W.tensor Y)) (Z.tensor (W.tensor (X.tensor Y))) :=
  (Word.assoc Z X (W.tensor Y)).comp ((Word.whiskerL Z (Word.assocInv X W Y)).comp ((Word.whiskerL Z (Word.whiskerR (Word.braid X W) Y)).comp
    (Word.whiskerL Z (Word.assoc W X Y))))

variable {a b : Obj B} (pre : Word a (X.tensor (Y.tensor (Z.tensor W)))) (post : Word (Z.tensor (W.tensor (X.tensor Y))) b)

/-- Stations of the shuffle22 pair: sources and targets of its seven framed cells, in a free outer context `pre`/`post`. -/
abbrev p22sL1 : Word a b := (pre.comp (Word.assocInv X Y (Z.tensor W))).comp ((Word.braid (X.tensor Y) (Z.tensor W)).comp ((Word.assoc Z W (X.tensor Y)).comp post))
abbrev p22tL1 : Word a b := (pre.comp (Word.assocInv X Y (Z.tensor W))).comp ((wS₁Tgt X Y (Z.tensor W)).comp ((Word.assoc Z W (X.tensor Y)).comp post))
abbrev p22sL2 : Word a b := pre.comp ((Word.whiskerL X (Word.braid Y (Z.tensor W))).comp ((s22L2 X Y Z W).comp post))
abbrev p22tL2 : Word a b := pre.comp ((Word.whiskerL X (wR₁Tgt Y Z W)).comp ((s22L2 X Y Z W).comp post))
abbrev p22sL3 : Word a b := (pre.comp (s22L3 X Y Z W)).comp ((Word.whiskerR (Word.braid X (Z.tensor W)) Y).comp ((s22L3post X Y Z W).comp post))
abbrev p22tL3 : Word a b := (pre.comp (s22L3 X Y Z W)).comp ((Word.whiskerR (wR₁Tgt X Z W) Y).comp ((s22L3post X Y Z W).comp post))
abbrev p22tR1 : Word a b := (pre.comp (Word.assocInv X Y (Z.tensor W))).comp ((wR₁Tgt (X.tensor Y) Z W).comp ((Word.assoc Z W (X.tensor Y)).comp post))
abbrev p22sR2 : Word a b := (pre.comp ((Word.assocInv X Y (Z.tensor W)).comp (Word.assocInv (X.tensor Y) Z W))).comp
  ((Word.whiskerR (Word.braid (X.tensor Y) Z) W).comp ((s22R2 X Y Z W).comp post))
abbrev p22tR2 : Word a b := (pre.comp ((Word.assocInv X Y (Z.tensor W)).comp (Word.assocInv (X.tensor Y) Z W))).comp
  ((Word.whiskerR (wS₁Tgt X Y Z) W).comp ((s22R2 X Y Z W).comp post))
abbrev p22sR3 : Word a b := (pre.comp (s22R3 X Y Z W)).comp ((Word.whiskerL Z (Word.braid (X.tensor Y) W)).comp post)
abbrev p22tR3 : Word a b := (pre.comp (s22R3 X Y Z W)).comp ((Word.whiskerL Z (wS₁Tgt X Y W)).comp post)
abbrev p22sR4 : Word a b := (pre.comp (s22R4pre X Y Z W)).comp
  (((Word.whiskerR (Word.braid X Z) (Y.tensor W)).comp (Word.whiskerL (Z.tensor X) (Word.braid Y W))).comp ((s22R4post X Y Z W).comp post))
abbrev p22tR4 : Word a b := (pre.comp (s22R4pre X Y Z W)).comp
  (((Word.whiskerL (X.tensor Z) (Word.braid Y W)).comp (Word.whiskerR (Word.braid X Z) (W.tensor Y))).comp ((s22R4post X Y Z W).comp post))

variable {a b : Obj B} (pre : Word a (X.tensor (Y.tensor (Z.tensor W)))) (post : Word (Z.tensor (W.tensor (X.tensor Y))) b)

/-- The shuffle22 critical pair in `rebrConj` form, with free stations and plain proof binders (applied by `exact`):
`S₁(X,Y,Z⊗W) · (X ⊗ R₁(Y,Z,W)) · (R₁(X,Z,W) ⊗ Y) = R₁(X⊗Y,Z,W) · (S₁(X,Y,Z) ⊗ W) · (Z ⊗ S₁(X,Y,W)) · icW b_{X,Z} b_{Y,W}` in the generated
contexts (G4's `hsCP_shuffle22`, axiom (2,2) in the engine's cells). Proof: the framed hexagons unframed by `hexSVar₁W_rebrConj`,
`hexRVar₁W_rebrConj` (through `tlW_ctx_eq`/`trW_ctx_eq` under the whiskers), the contexts aligned by `rebrConj_ctx` to those of
`shuffle22_pairform` (conjugated by `(X ◁ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W}` / `Z ◁ a_{W,X,Y}`), then `exact`. -/
theorem shuffle22_pair {A M N C M' N' K' : Word a b}
    (h₁ : A.braids = (p22sL1 X Y Z W pre post).braids) (k₁ : (p22tL1 X Y Z W pre post).braids = M.braids)
    (k₁' : M.braids = (p22sL2 X Y Z W pre post).braids) (k₂ : (p22tL2 X Y Z W pre post).braids = N.braids)
    (k₂' : N.braids = (p22sL3 X Y Z W pre post).braids) (h₂ : (p22tL3 X Y Z W pre post).braids = C.braids)
    (h₁' : A.braids = (p22sL1 X Y Z W pre post).braids) (l₁ : (p22tR1 X Y Z W pre post).braids = M'.braids)
    (l₁' : M'.braids = (p22sR2 X Y Z W pre post).braids) (l₂ : (p22tR2 X Y Z W pre post).braids = N'.braids)
    (l₂' : N'.braids = (p22sR3 X Y Z W pre post).braids) (l₃ : (p22tR3 X Y Z W pre post).braids = K'.braids)
    (l₃' : K'.braids = (p22sR4 X Y Z W pre post).braids) (h₂' : (p22tR4 X Y Z W pre post).braids = C.braids) :
    rebrConj A M (ctxIso (pre.comp (Word.assocInv X Y (Z.tensor W))) (hexSVar₁W X Y (Z.tensor W)) ((Word.assoc Z W (X.tensor Y)).comp post)) h₁ k₁ ≪≫
      rebrConj M N (ctxIso pre (tlW X (hexRVar₁W Y Z W)) ((s22L2 X Y Z W).comp post)) k₁' k₂ ≪≫
      rebrConj N C (ctxIso (pre.comp (s22L3 X Y Z W)) (trW (hexRVar₁W X Z W) Y) ((s22L3post X Y Z W).comp post)) k₂' h₂ =
    rebrConj A M' (ctxIso (pre.comp (Word.assocInv X Y (Z.tensor W))) (hexRVar₁W (X.tensor Y) Z W) ((Word.assoc Z W (X.tensor Y)).comp post)) h₁' l₁ ≪≫
      rebrConj M' N' (ctxIso (pre.comp ((Word.assocInv X Y (Z.tensor W)).comp (Word.assocInv (X.tensor Y) Z W))) (trW (hexSVar₁W X Y Z) W)
        ((s22R2 X Y Z W).comp post)) l₁' l₂ ≪≫
      rebrConj N' K' (ctxIso (pre.comp (s22R3 X Y Z W)) (tlW Z (hexSVar₁W X Y W)) post) l₂' l₃ ≪≫
      rebrConj K' C (ctxIso (pre.comp (s22R4pre X Y Z W)) (icW (Word.braid X Z) (Word.braid Y W)) ((s22R4post X Y Z W).comp post)) l₃' h₂' := by
  rw [hexSVar₁W_rebrConj X Y (Z.tensor W), ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [hexRVar₁W_rebrConj Y Z W, rebrConj_tlW, ctxIso_rebrConj, rebrConj_conj, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [hexRVar₁W_rebrConj X Z W, rebrConj_trW, ctxIso_rebrConj, rebrConj_conj, trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [hexRVar₁W_rebrConj (X.tensor Y) Z W, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [hexSVar₁W_rebrConj X Y Z, rebrConj_trW, ctxIso_rebrConj, rebrConj_conj, trW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [hexSVar₁W_rebrConj X Y W, rebrConj_tlW, ctxIso_rebrConj, rebrConj_conj, tlW_ctx_eq, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [rebrConj_ctx (hexSW X Y (Z.tensor W)) ((pre.comp (Word.assocInv X Y (Z.tensor W))).comp (Word.assoc X Y (Z.tensor W)))
      ((pre.comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))).comp ((Word.assoc X (Y.tensor Z) W).comp (Word.whiskerL X (Word.assoc Y Z W))))
      ((Word.assoc (Z.tensor W) X Y).comp ((Word.assoc Z W (X.tensor Y)).comp post)) (((Word.whiskerR (Word.assoc Z W X) Y).comp (Word.assoc Z (W.tensor X) Y)).comp ((Word.whiskerL Z (Word.assoc W X Y)).comp post))
      (by simp only [Word.braids, Word.braidsAux, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]),
    rebrConj_ctx (tlW X (hexW Y Z W)) (pre.comp (Word.whiskerL X (Word.assocInv Y Z W)))
      ((pre.comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))).comp (Word.assoc X (Y.tensor Z) W))
      ((Word.whiskerL X (Word.assocInv Z W Y)).comp ((s22L2 X Y Z W).comp post))
      (((w22Mid X Y Z W).comp ((Word.whiskerR (wHexRSrc X Z W) Y).comp (Word.assoc Z (W.tensor X) Y))).comp ((Word.whiskerL Z (Word.assoc W X Y)).comp post)) (by simp only [Word.braids, Word.braidsAux, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]),
    rebrConj_ctx (trW (hexW X Z W) Y) ((pre.comp (s22L3 X Y Z W)).comp (Word.whiskerR (Word.assocInv X Z W) Y))
      ((pre.comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))).comp ((Word.assoc X (Y.tensor Z) W).comp ((Word.whiskerL X (wHexRTgt Y Z W)).comp (w22Mid X Y Z W))))
      ((Word.whiskerR (Word.assocInv Z W X) Y).comp ((s22L3post X Y Z W).comp post)) ((Word.assoc Z (W.tensor X) Y).comp ((Word.whiskerL Z (Word.assoc W X Y)).comp post)) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]),
    rebrConj_ctx (hexW (X.tensor Y) Z W) ((pre.comp (Word.assocInv X Y (Z.tensor W))).comp (Word.assocInv (X.tensor Y) Z W))
      ((pre.comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))).comp (Word.whiskerR (Word.assocInv X Y Z) W))
      ((Word.assocInv Z W (X.tensor Y)).comp ((Word.assoc Z W (X.tensor Y)).comp post))
      ((Word.whiskerL Z (Word.assocInv W X Y)).comp ((Word.whiskerL Z (Word.assoc W X Y)).comp post)) (by simp only [Word.braids, Word.braidsAux, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.nil_append]),
    rebrConj_ctx (trW (hexSW X Y Z) W) ((pre.comp ((Word.assocInv X Y (Z.tensor W)).comp (Word.assocInv (X.tensor Y) Z W))).comp (Word.whiskerR (Word.assoc X Y Z) W))
      ((pre.comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))).comp (Word.id ((X.tensor (Y.tensor Z)).tensor W)))
      ((Word.whiskerR (Word.assoc Z X Y) W).comp ((s22R2 X Y Z W).comp post)) ((w22Post₂ X Y Z W).comp ((Word.whiskerL Z (Word.assoc W X Y)).comp post)) (by simp only [Word.braids, Word.braidsAux, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]),
    rebrConj_ctx (tlW Z (hexSW X Y W)) ((pre.comp (s22R3 X Y Z W)).comp (Word.whiskerL Z (Word.assoc X Y W)))
      ((pre.comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))).comp (w22Pre₃ X Y Z W))
      ((Word.whiskerL Z (Word.assoc W X Y)).comp post) ((Word.id (Z.tensor ((W.tensor X).tensor Y))).comp ((Word.whiskerL Z (Word.assoc W X Y)).comp post)) (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.nil_append]),
    rebrConj_ctx (icW (Word.braid X Z) (Word.braid Y W)) (pre.comp (s22R4pre X Y Z W))
      ((pre.comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W))).comp (w22Pre₆ X Y Z W))
      ((s22R4post X Y Z W).comp post) ((w22Post₆ X Y Z W).comp ((Word.whiskerL Z (Word.assoc W X Y)).comp post)) (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil])]
  exact shuffle22_pairform X Y Z W (pre.comp ((Word.whiskerL X (Word.assocInv Y Z W)).comp (Word.assocInv X (Y.tensor Z) W)))
    ((Word.whiskerL Z (Word.assoc W X Y)).comp post) _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Shuffle22PairFramed


end BraidedMonoidalBicategory
end Cattrace
