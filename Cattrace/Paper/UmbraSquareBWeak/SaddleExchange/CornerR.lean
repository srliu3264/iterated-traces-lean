import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.SwapSrc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts

/-!
# (SX-R): the corner `(𝖯, 𝖰)` of the saddle exchange

Four theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXB, 2026-12-02). (SX-R) is the proposition
`Cattrace.TwoDualizableData.SXR d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts` (the statement module of the
corner identities), for a 2-dualizable datum `d` on `A` and two boxes `P`, `M : A ⟶ A`: `λ₂ = (t′ ▷ 𝖰) ; α ; (𝖯 ◁ u′)`.
`sxR d P M` proves it; the three other theorems are its steps in an arbitrary bicategory. The module is the mirror of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CornerL`.

## The cells

`A* = d.dual`, `I = unitObj B`, `U_Y = 𝟙 Y`, `b_{Y,Z} = braid Y Z`, `R_A = runit A`, `L_A = lunit A` with adjoint inverses `R•_A`, `L•_A`;
`C = d.coev`, `E = d.ev`, `G_M = genSource d M`, `K′ = sxK' d M` (so that `G_M` is `C ⊙ K′`), the scalar `⟨M⟩ = shWord d M` with the
re-bracketing `shWordIso d M : G_M ⊙ E ≅ ⟨M⟩` (`Cattrace.Paper.UmbraSquareBWeak.RightNormalForm`); `𝖯 = d.splitP`, `𝖰 = d.splitQ` are
two half-frames and `Y_R = sxFrameR d P M`.

* `λ₂ = sxLam2 d P M : hd′ ⊙ 𝖰 ≅ 𝖯 ⊙ tl′` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame`): the frame read as the scalar
  box of `⟨M⟩`, the box carried back past `P`, swapped to the other side of the strand through `ζ_A` as one loop, and split.
* `t′ = sxT' d P M : hd′ ≅ 𝖯 ⊙ Y_R` and `u′ = sxU' d P M : Y_R ⊙ 𝖰 ≅ tl′` (the statement module): the head and the tail conversion — `P`
  through the head, the strand past the source `G_M` through `u_A` (`Cattrace.ZigzagBraided.zbSrc G_M`), the source split as `C ⊙ K′`, the unit of the
  associator; `P` out through `𝖰`, the strand past the sink `E` through `ζ_A`, the syllepsis `ν_{A*⊗A,A}`, the tensorator at `(K′, E)`.

## The theorems

* `sxR d P M : SXR d P M` — `sxLam2 d P M` is the composite of `sxT' d P M ▷ 𝖰`, the associator and `𝖯 ◁ sxU' d P M`.
* `sx_cross_right` (any bicategory) — (CROSS-R): a box `P` back across a composite letter closed by a 2-cell. For a 2-cell
  `t : e_G ⊙ e_E ⟹ e_s`, box squares `r_N : P_I ⊙ R ≅ R ⊙ P`, `r_I : P ⊙ R• ≅ R• ⊙ P_I`, `i_s : e_s ⊙ P_I ≅ P_I ⊙ e_s`,
  `i_G : e_G ⊙ P_X ≅ P_I ⊙ e_G`, `i_E : e_E ⊙ P_I ≅ P_X ⊙ e_E` and the hypothesis `hI` (`P_I ◁ t ; i_s⁻¹` is the pasting of `i_G⁻¹` and
  `i_E⁻¹` followed by `t ▷ P_I`): one 2-cell `P ⊙ ((R• ⊙ e_G) ⊙ (e_E ⊙ R)) ⟹ (R• ⊙ (e_s ⊙ R)) ⊙ P` is both "`t`, `r_I`, `i_s⁻¹`, `r_N`"
  and "`r_I`, `i_G⁻¹`, `i_E⁻¹`, `r_N`, `t`".
* `sx_loop_right` (any bicategory) — (LOOP-R) with (SWAP-src): without the box. One 2-cell
  `(R• ⊙ e_G) ⊙ (e_E ⊙ R) ⟹ (L• ⊙ (c_C ⊙ a)) ⊙ (a• ⊙ (c_N ⊙ L))` is both "the loop closed (`t`), swapped as one loop (`ζ⁻¹`, the square
  `n_S`, the mate `k`) and split (`ρ_{CN}⁻¹`, the unit `η_a`)" and "the strand past the source (`zbs`), the source split (`ρ_{CK}⁻¹`),
  `η_a`; then the strand past the sink (`ζ⁻¹`, the square `n_E`), the cancellation `ν_T`; then `ρ_{KN}`". Hypotheses: `hN` (`t` followed
  by the square `n_S` is the pasting of `n_E` and `n_G` followed by `ρ_{GS}`); `hT` (`ρ_{GS} ; ρ_{CN}⁻¹` is `ρ_{CK}⁻¹`, the associator,
  `ρ_{KN}`); `hS`, the conclusion of `sx_swap_src` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.SwapSrc`) on these
  letters.
* `sx_corner_right` (any bicategory) — (SX-R) on abstract letters: the three isomorphisms of `SXR` are written out as the texts of
  `sxLam2`, `sxT'`, `sxU'`; the closing 2-cell is `τ_{GE} ; ψ` and the split is `ρ_{GE} ; χ`; hypotheses `hI`, `hN`, `hT`, `hS`.

**The class.** The three abstract theorems bind a bicategory, nothing else. `sxR` is typed over and binds
`SymmetricMonoidalBicategoryWeak`, with `d : TwoDualizableData A`.

**Proof.** `sx_cross_right`: `hI` and two uses of the interchange law (`whisker_exchange`, Mathlib). `sx_loop_right`: `hS` is read as an
equation of 2-cells; `hN`, then `hS` and `hT` are substituted; five interchanges. `sx_corner_right`: `hI`, `hN`, `hT` are restated at
the closing 2-cell `τ_{GE} ; ψ` and the split `ρ_{GE} ; χ`; then `sx_cross_right`, `sx_loop_right` and one interchange (the box through
the tail against the source side); the tactic `bicategory` between the steps of all three. `sxR`: `sx_corner_right` at the letters
`e_G = U_A ⊗ G_M`, `e_E = U_A ⊗ E`, `e_s = U_A ⊗ ⟨M⟩`, the tensorators `tensorLeftComp` of `U_A ⊗ −` and `tensorRightComp` of `− ⊗ U_A`,
`ψ` and `χ` the images of `shWordIso d M` under `U_A ⊗ −` and `− ⊗ U_A`, the box squares `runitNat P`, `runitInvNaturality P`,
`blockInterchange P −`, `ζ = braidUnitZetaIso A`, the squares `braidNat (𝟙 A) −`, `k = bigSqRunitInvBraid A`, `zbs = Cattrace.ZigzagBraided.zbSrc G_M`,
`ν_T = syllepsis (A* ⊗ A) A`, `η_a = assocUnit A A* A`, and

* `hI` — the landed `blockInterchange_natural_right` (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`) at `shWordIso d M`, rewritten
  by the landed `blockInterchange_comp_right` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp`) at `(P, G_M, E)`;
* `hN` — the landed `braidNat_natural` (`Cattrace.Bicategory.Monoidal.BraidingNaturality`) at `shWordIso d M`, rewritten by the landed
  `braidNat_tensorLeftComp_hom` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`) at `(G_M, E)`;
* `hT` — proved in place from the landed `tensorRight_map₂_associator`
  (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPasting`), `tensorRightComp_natural_right` and `map₂_mkHom_comp_id`
  (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`): the associativity and the naturality of the tensorator of `− ⊗ U_A`;
* `hS` — (SWAP-src) at the WHOLE source `G_M`: `sxSwapSrc (genSource d M)`.

**The consumer.** `saddleExchange_of_parts` of the statement module takes `SXR d P M` as a hypothesis; it is applied to `sxR d P M` in the assembly of the route
(a later module).

**Source.** No document states it; (SX-R) is a proposition of the statement module, and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Abstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **(CROSS-R), in any bicategory.** A box `P` back across the composite letter `e_s`, closed from `e_G ⊙ e_E` by a 2-cell `t`: if the
inverse square `i_s⁻¹` after `t` is the pasting of the inverse squares `i_G⁻¹`, `i_E⁻¹` followed by `t` (`hI`), then "`t`, `R•` at `P`,
`i_s⁻¹`, `R` at `P`" is "`R•` at `P`, `i_G⁻¹`, `i_E⁻¹`, `R` at `P`, `t`". -/
theorem sx_cross_right {oA oR oW : C} {P : oA ⟶ oA} {PI : oR ⟶ oR} {PX : oW ⟶ oW} {Rinv : oA ⟶ oR} {R : oR ⟶ oA}
    {eG : oR ⟶ oW} {eE : oW ⟶ oR} {es : oR ⟶ oR}
    (t : eG ≫ eE ⟶ es) (rN : PI ≫ R ≅ R ≫ P) (rI : P ≫ Rinv ≅ Rinv ≫ PI)
    (is : es ≫ PI ≅ PI ≫ es) (iG : eG ≫ PX ≅ PI ≫ eG) (iE : eE ≫ PI ≅ PX ≫ eE)
    (hI : PI ◁ t ≫ is.inv = (α_ PI eG eE).inv ≫ iG.inv ▷ eE ≫ (α_ eG PX eE).hom ≫ eG ◁ iE.inv ≫
      (α_ eG eE PI).inv ≫ t ▷ PI) :
    ∃ c : P ≫ ((Rinv ≫ eG) ≫ (eE ≫ R)) ⟶ (Rinv ≫ (es ≫ R)) ≫ P,
      c = 𝟙 _ ⊗≫ (P ≫ Rinv) ◁ (t ▷ R) ⊗≫ rI.hom ▷ (es ≫ R) ⊗≫ Rinv ◁ (is.inv ▷ R) ⊗≫
          (Rinv ≫ es) ◁ rN.hom ⊗≫ 𝟙 _ ∧
      c = 𝟙 _ ⊗≫ rI.hom ▷ (eG ≫ (eE ≫ R)) ⊗≫ Rinv ◁ (iG.inv ▷ (eE ≫ R)) ⊗≫ (Rinv ≫ eG) ◁ (iE.inv ▷ R) ⊗≫
          (Rinv ≫ eG ≫ eE) ◁ rN.hom ⊗≫ Rinv ◁ (t ▷ (R ≫ P)) ⊗≫ 𝟙 _ := by
  refine ⟨_, rfl, ?_⟩
  calc _ = 𝟙 _ ⊗≫ ((P ≫ Rinv) ◁ (t ▷ R) ≫ rI.hom ▷ (es ≫ R)) ⊗≫ Rinv ◁ (is.inv ▷ R) ⊗≫ (Rinv ≫ es) ◁ rN.hom ⊗≫
          𝟙 ((Rinv ≫ (es ≫ R)) ≫ P) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (rI.hom ▷ ((eG ≫ eE) ≫ R) ≫ (Rinv ≫ PI) ◁ (t ▷ R)) ⊗≫ Rinv ◁ (is.inv ▷ R) ⊗≫
          (Rinv ≫ es) ◁ rN.hom ⊗≫ 𝟙 ((Rinv ≫ (es ≫ R)) ≫ P) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ rI.hom ▷ (eG ≫ (eE ≫ R)) ⊗≫ Rinv ◁ ((PI ◁ t ≫ is.inv) ▷ R) ⊗≫ (Rinv ≫ es) ◁ rN.hom ⊗≫
          𝟙 ((Rinv ≫ (es ≫ R)) ≫ P) := by
        bicategory
    _ = 𝟙 _ ⊗≫ rI.hom ▷ (eG ≫ (eE ≫ R)) ⊗≫
          Rinv ◁ (((α_ PI eG eE).inv ≫ iG.inv ▷ eE ≫ (α_ eG PX eE).hom ≫ eG ◁ iE.inv ≫ (α_ eG eE PI).inv ≫
            t ▷ PI) ▷ R) ⊗≫
          (Rinv ≫ es) ◁ rN.hom ⊗≫ 𝟙 ((Rinv ≫ (es ≫ R)) ≫ P) := by
        rw [hI]
    _ = 𝟙 _ ⊗≫ rI.hom ▷ (eG ≫ (eE ≫ R)) ⊗≫ Rinv ◁ (iG.inv ▷ (eE ≫ R)) ⊗≫ (Rinv ≫ eG) ◁ (iE.inv ▷ R) ⊗≫
          Rinv ◁ (t ▷ (PI ≫ R) ≫ es ◁ rN.hom) ⊗≫ 𝟙 ((Rinv ≫ (es ≫ R)) ≫ P) := by
        bicategory
    _ = 𝟙 _ ⊗≫ rI.hom ▷ (eG ≫ (eE ≫ R)) ⊗≫ Rinv ◁ (iG.inv ▷ (eE ≫ R)) ⊗≫ (Rinv ≫ eG) ◁ (iE.inv ▷ R) ⊗≫
          Rinv ◁ ((eG ≫ eE) ◁ rN.hom ≫ t ▷ (R ≫ P)) ⊗≫ 𝟙 ((Rinv ≫ (es ≫ R)) ≫ P) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **(LOOP-R) with (SWAP-src), in any bicategory.** The closed loop `e_G ⊙ e_E` under the scalar box (closing 2-cell `t`), swapped
through `ζ` as one loop (`ζ⁻¹`, the square `n_S`, the mate `k`) and split (`ρ_{CN}⁻¹`, the unit `η_a`) is: the strand past the source
through `u` (`zbs`), the source split (`ρ_{CK}⁻¹`), `η_a`; then the strand past the sink through `ζ` (`ζ⁻¹`, `n_E`), `ν`, and the
tensorator `ρ_{KN}`. Hypotheses: `hN` (the square of `b` at the composite, after `t`), `hT` (the re-split of the tensorators), `hS`
((SWAP-src) at the source). -/
theorem sx_loop_right {oA oR oL oW oT oU : C} {Rinv : oA ⟶ oR} {R : oR ⟶ oA} {Linv : oA ⟶ oL} {L : oL ⟶ oA}
    {eG : oR ⟶ oW} {eE : oW ⟶ oR} {es : oR ⟶ oR} {bI' : oR ⟶ oL} {bX : oW ⟶ oT} {bT : oT ⟶ oW}
    {a : oU ⟶ oW} {ai : oW ⟶ oU} {cS : oL ⟶ oL} {cC : oL ⟶ oU} {cN : oU ⟶ oL} {cG : oL ⟶ oT} {cK : oU ⟶ oT}
    {cE : oT ⟶ oL}
    (t : eG ≫ eE ⟶ es) (ζ : bI' ≫ L ≅ R) (nS : es ≫ bI' ≅ bI' ≫ cS) (nG : eG ≫ bX ≅ bI' ≫ cG)
    (nE : eE ≫ bI' ≅ bX ≫ cE) (k : Rinv ≫ bI' ≅ Linv) (zbs : Rinv ≫ eG ≅ Linv ≫ (cG ≫ bT))
    (νT : bT ≫ bX ≅ 𝟙 oT) (ρCN : cC ≫ cN ≅ cS) (ρGS : cG ≫ cE ≅ cS) (ρCK : cC ≫ cK ≅ cG) (ρKN : cK ≫ cE ≅ cN)
    (ηa : 𝟙 oU ≅ a ≫ ai)
    (hN : t ▷ bI' ≫ nS.hom = ((α_ eG eE bI').hom ≫ eG ◁ nE.hom ≫ (α_ eG bX cE).inv ≫ nG.hom ▷ cE ≫
      (α_ bI' cG cE).hom) ≫ bI' ◁ ρGS.hom)
    (hT : ρGS.hom ≫ ρCN.inv = ρCK.inv ▷ cE ≫ (α_ cC cK cE).hom ≫ cC ◁ ρKN.hom)
    (hS : α_ Rinv eG bX ≪≫ whiskerLeftIso Rinv nG ≪≫ (α_ Rinv bI' cG).symm ≪≫ whiskerRightIso k cG =
      whiskerRightIso zbs bX ≪⊗≫ whiskerLeftIso (Linv ≫ cG) νT ≪⊗≫ Iso.refl (Linv ≫ cG)) :
    ∃ c : (Rinv ≫ eG) ≫ (eE ≫ R) ⟶ (Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L)),
      c = 𝟙 _ ⊗≫ Rinv ◁ (t ▷ R) ⊗≫ (Rinv ≫ es) ◁ ζ.inv ⊗≫ Rinv ◁ (nS.hom ▷ L) ⊗≫ k.hom ▷ (cS ≫ L) ⊗≫
          Linv ◁ (ρCN.inv ▷ L) ⊗≫ (Linv ≫ cC) ◁ (ηa.hom ▷ (cN ≫ L)) ⊗≫ 𝟙 _ ∧
      c = 𝟙 _ ⊗≫
          (zbs.hom ≫ Linv ◁ ((ρCK.inv ≫ cC ◁ ((λ_ cK).inv ≫ ηa.hom ▷ cK)) ▷ bT)) ▷ (eE ≫ R) ⊗≫
          (Linv ≫ (cC ≫ ((a ≫ ai) ≫ cK))) ◁
            (bT ◁ (eE ◁ ζ.inv ≫ (α_ eE bI' L).inv ≫ nE.hom ▷ L ≫ (α_ bX cE L).hom) ≫
              (α_ bT bX (cE ≫ L)).inv ≫ νT.hom ▷ (cE ≫ L) ≫ (λ_ (cE ≫ L)).hom) ⊗≫
          (Linv ≫ (cC ≫ (a ≫ ai))) ◁ (ρKN.hom ▷ L) ⊗≫ 𝟙 _ := by
  -- (SWAP-src) as an equation of 2-cells
  have hS' : (α_ Rinv eG bX).hom ≫ Rinv ◁ nG.hom ≫ (α_ Rinv bI' cG).inv ≫ k.hom ▷ cG =
      𝟙 _ ⊗≫ zbs.hom ▷ bX ⊗≫ (Linv ≫ cG) ◁ νT.hom ⊗≫ 𝟙 (Linv ≫ cG) := by
    have h := congrArg Iso.hom hS
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
      BicategoricalCoherence.iso] at h
    exact h.trans (by bicategory)
  refine ⟨_, rfl, ?_⟩
  calc _ = 𝟙 _ ⊗≫ Rinv ◁ (t ▷ R ≫ es ◁ ζ.inv) ⊗≫ Rinv ◁ (nS.hom ▷ L) ⊗≫ k.hom ▷ (cS ≫ L) ⊗≫
          Linv ◁ (ρCN.inv ▷ L) ⊗≫ (Linv ≫ cC) ◁ (ηa.hom ▷ (cN ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ Rinv ◁ ((eG ≫ eE) ◁ ζ.inv ≫ t ▷ (bI' ≫ L)) ⊗≫ Rinv ◁ (nS.hom ▷ L) ⊗≫ k.hom ▷ (cS ≫ L) ⊗≫
          Linv ◁ (ρCN.inv ▷ L) ⊗≫ (Linv ≫ cC) ◁ (ηa.hom ▷ (cN ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eG ≫ eE) ◁ ζ.inv ⊗≫ Rinv ◁ ((t ▷ bI' ≫ nS.hom) ▷ L) ⊗≫ k.hom ▷ (cS ≫ L) ⊗≫
          Linv ◁ (ρCN.inv ▷ L) ⊗≫ (Linv ≫ cC) ◁ (ηa.hom ▷ (cN ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eG) ◁ (eE ◁ ζ.inv ≫ (α_ eE bI' L).inv ≫ nE.hom ▷ L ≫ (α_ bX cE L).hom) ⊗≫
          Rinv ◁ (nG.hom ▷ (cE ≫ L)) ⊗≫
          ((Rinv ≫ bI') ◁ (ρGS.hom ▷ L) ≫ k.hom ▷ (cS ≫ L)) ⊗≫
          Linv ◁ (ρCN.inv ▷ L) ⊗≫ (Linv ≫ cC) ◁ (ηa.hom ▷ (cN ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L))) := by
        rw [hN]
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eG) ◁ (eE ◁ ζ.inv ≫ (α_ eE bI' L).inv ≫ nE.hom ▷ L ≫ (α_ bX cE L).hom) ⊗≫
          Rinv ◁ (nG.hom ▷ (cE ≫ L)) ⊗≫
          (k.hom ▷ ((cG ≫ cE) ≫ L) ≫ Linv ◁ (ρGS.hom ▷ L)) ⊗≫
          Linv ◁ (ρCN.inv ▷ L) ⊗≫ (Linv ≫ cC) ◁ (ηa.hom ▷ (cN ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eG) ◁ (eE ◁ ζ.inv ≫ (α_ eE bI' L).inv ≫ nE.hom ▷ L ≫ (α_ bX cE L).hom) ⊗≫
          ((α_ Rinv eG bX).hom ≫ Rinv ◁ nG.hom ≫ (α_ Rinv bI' cG).inv ≫ k.hom ▷ cG) ▷ (cE ≫ L) ⊗≫
          Linv ◁ ((ρGS.hom ≫ ρCN.inv) ▷ L) ⊗≫ (Linv ≫ cC) ◁ (ηa.hom ▷ (cN ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L))) := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((Rinv ≫ eG) ◁ (eE ◁ ζ.inv ≫ (α_ eE bI' L).inv ≫ nE.hom ▷ L ≫ (α_ bX cE L).hom) ≫
            zbs.hom ▷ (bX ≫ (cE ≫ L))) ⊗≫
          (Linv ≫ cG) ◁ (νT.hom ▷ (cE ≫ L)) ⊗≫ Linv ◁ (ρCK.inv ▷ (cE ≫ L)) ⊗≫
          (Linv ≫ cC) ◁ (𝟙 oU ◁ (ρKN.hom ▷ L) ≫ ηa.hom ▷ (cN ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L))) := by
        rw [hS', hT]
        bicategory
    _ = 𝟙 _ ⊗≫
          (zbs.hom ▷ (eE ≫ R) ≫
            (Linv ≫ (cG ≫ bT)) ◁ (eE ◁ ζ.inv ≫ (α_ eE bI' L).inv ≫ nE.hom ▷ L ≫ (α_ bX cE L).hom)) ⊗≫
          (Linv ≫ cG) ◁ (νT.hom ▷ (cE ≫ L)) ⊗≫ Linv ◁ (ρCK.inv ▷ (cE ≫ L)) ⊗≫
          (Linv ≫ cC) ◁ (ηa.hom ▷ ((cK ≫ cE) ≫ L) ≫ (a ≫ ai) ◁ (ρKN.hom ▷ L)) ⊗≫
          𝟙 ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L))) := by
        rw [whisker_exchange, whisker_exchange]
    _ = 𝟙 _ ⊗≫ zbs.hom ▷ (eE ≫ R) ⊗≫
          Linv ◁ (cG ◁ (bT ◁ (eE ◁ ζ.inv ≫ (α_ eE bI' L).inv ≫ nE.hom ▷ L ≫ (α_ bX cE L).hom) ≫
              (α_ bT bX (cE ≫ L)).inv ≫ νT.hom ▷ (cE ≫ L) ≫ (λ_ (cE ≫ L)).hom) ≫
            (ρCK.inv ≫ cC ◁ ((λ_ cK).inv ≫ ηa.hom ▷ cK)) ▷ (cE ≫ L)) ⊗≫
          (Linv ≫ (cC ≫ (a ≫ ai))) ◁ (ρKN.hom ▷ L) ⊗≫ 𝟙 ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ zbs.hom ▷ (eE ≫ R) ⊗≫
          Linv ◁ ((ρCK.inv ≫ cC ◁ ((λ_ cK).inv ≫ ηa.hom ▷ cK)) ▷ (bT ≫ (eE ≫ R)) ≫
            (cC ≫ ((a ≫ ai) ≫ cK)) ◁ (bT ◁ (eE ◁ ζ.inv ≫ (α_ eE bI' L).inv ≫ nE.hom ▷ L ≫ (α_ bX cE L).hom) ≫
              (α_ bT bX (cE ≫ L)).inv ≫ νT.hom ▷ (cE ≫ L) ≫ (λ_ (cE ≫ L)).hom)) ⊗≫
          (Linv ≫ (cC ≫ (a ≫ ai))) ◁ (ρKN.hom ▷ L) ⊗≫ 𝟙 ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L))) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **(SX-R), in any bicategory**: the corner identity `λ₂ = (t′ ▷ 𝖰) ; α ; (𝖯 ◁ u′)` in the shape of `SXR` (the three
isomorphisms are the texts of `sxLam2`, `sxT'`, `sxU'` on abstract letters), from (CROSS-R), (LOOP-R) and one interchange of the box
through the tail (`i_E⁻¹`, `R` at `P`) with the source side (`zbs`, `ρ_{CK}⁻¹`, `η_a`). -/
theorem sx_corner_right {oA oR oL oW oT oU : C} {P : oA ⟶ oA} {PI : oR ⟶ oR} {PX : oW ⟶ oW}
    {Rinv : oA ⟶ oR} {R : oR ⟶ oA} {Linv : oA ⟶ oL} {L : oL ⟶ oA}
    {eG : oR ⟶ oW} {eE : oW ⟶ oR} {eGE es : oR ⟶ oR} {bI' : oR ⟶ oL} {bX : oW ⟶ oT} {bT : oT ⟶ oW}
    {a : oU ⟶ oW} {ai : oW ⟶ oU} {cS cGE : oL ⟶ oL} {cC : oL ⟶ oU} {cN : oU ⟶ oL} {cG : oL ⟶ oT} {cK : oU ⟶ oT}
    {cE : oT ⟶ oL}
    (τGE : eG ≫ eE ≅ eGE) (ψ : eGE ≅ es) (ρGE : cG ≫ cE ≅ cGE) (χ : cGE ≅ cS)
    (ρCN : cC ≫ cN ≅ cS) (ρCK : cC ≫ cK ≅ cG) (ρKN : cK ≫ cE ≅ cN)
    (rN : PI ≫ R ≅ R ≫ P) (rI : P ≫ Rinv ≅ Rinv ≫ PI)
    (is : es ≫ PI ≅ PI ≫ es) (iG : eG ≫ PX ≅ PI ≫ eG) (iE : eE ≫ PI ≅ PX ≫ eE)
    (ζ : bI' ≫ L ≅ R) (nS : es ≫ bI' ≅ bI' ≫ cS) (nG : eG ≫ bX ≅ bI' ≫ cG) (nE : eE ≫ bI' ≅ bX ≫ cE)
    (k : Rinv ≫ bI' ≅ Linv) (zbs : Rinv ≫ eG ≅ Linv ≫ (cG ≫ bT)) (νT : bT ≫ bX ≅ 𝟙 oT) (ηa : 𝟙 oU ≅ a ≫ ai)
    (hI : ψ.hom ▷ PI ≫ is.hom = (τGE.inv ▷ PI ≫ (α_ eG eE PI).hom ≫ eG ◁ iE.hom ≫ (α_ eG PX eE).inv ≫
      iG.hom ▷ eE ≫ (α_ PI eG eE).hom ≫ PI ◁ τGE.hom) ≫ PI ◁ ψ.hom)
    (hN : ψ.hom ▷ bI' ≫ nS.hom = (τGE.inv ▷ bI' ≫ ((α_ eG eE bI').hom ≫ eG ◁ nE.hom ≫ (α_ eG bX cE).inv ≫
      nG.hom ▷ cE ≫ (α_ bI' cG cE).hom) ≫ bI' ◁ ρGE.hom) ≫ bI' ◁ χ.hom)
    (hT : ρGE.hom ≫ χ.hom ≫ ρCN.inv = ρCK.inv ▷ cE ≫ (α_ cC cK cE).hom ≫ cC ◁ ρKN.hom)
    (hS : α_ Rinv eG bX ≪≫ whiskerLeftIso Rinv nG ≪≫ (α_ Rinv bI' cG).symm ≪≫ whiskerRightIso k cG =
      whiskerRightIso zbs bX ≪⊗≫ whiskerLeftIso (Linv ≫ cG) νT ≪⊗≫ Iso.refl (Linv ≫ cG)) :
    (α_ P (Rinv ≫ eG) (eE ≫ R) ≪≫
        whiskerLeftIso P ((α_ Rinv eG (eE ≫ R) ≪≫
            whiskerLeftIso Rinv ((α_ eG eE R).symm ≪≫ whiskerRightIso τGE R)) ≪≫
          whiskerLeftIso Rinv (whiskerRightIso ψ R)) ≪≫
        (Iso.refl ((Rinv ≫ (es ≫ R)) ≫ P) ≪⊗≫ whiskerLeftIso Rinv (whiskerLeftIso es rN.symm) ≪⊗≫
          whiskerLeftIso Rinv (whiskerRightIso is R) ≪⊗≫ whiskerRightIso rI.symm (es ≫ R) ≪⊗≫
          Iso.refl (P ≫ (Rinv ≫ (es ≫ R)))).symm ≪≫
        whiskerRightIso ((whiskerLeftIso Rinv (whiskerLeftIso es ζ.symm) ≪⊗≫
              whiskerLeftIso Rinv (whiskerRightIso nS L) ≪⊗≫ whiskerRightIso k (cS ≫ L) ≪⊗≫
              Iso.refl (Linv ≫ (cS ≫ L))) ≪≫
            (whiskerLeftIso Linv (whiskerRightIso ρCN.symm L) ≪⊗≫
              whiskerLeftIso (Linv ≫ cC) (whiskerRightIso ηa (cN ≫ L)) ≪⊗≫
              Iso.refl ((Linv ≫ (cC ≫ a)) ≫ (ai ≫ (cN ≫ L)))) ≪≫
            whiskerRightIso (α_ Linv cC a).symm (ai ≫ (cN ≫ L))) P ≪≫
        α_ ((Linv ≫ cC) ≫ a) (ai ≫ (cN ≫ L)) P).hom =
      ((Iso.refl (P ≫ (Rinv ≫ eG)) ≪⊗≫ whiskerRightIso rI eG ≪⊗≫ whiskerLeftIso Rinv iG.symm ≪⊗≫
              Iso.refl ((Rinv ≫ eG) ≫ PX)) ≪⊗≫
            whiskerRightIso zbs PX ≪⊗≫
            whiskerLeftIso Linv (whiskerRightIso ρCK.symm (bT ≫ PX)) ≪⊗≫
            whiskerLeftIso (Linv ≫ cC) (whiskerRightIso ηa (cK ≫ (bT ≫ PX))) ≪⊗≫
            Iso.refl (((Linv ≫ cC) ≫ a) ≫ (ai ≫ (cK ≫ (bT ≫ PX))))).hom ▷ (eE ≫ R) ≫
        (α_ ((Linv ≫ cC) ≫ a) (ai ≫ (cK ≫ (bT ≫ PX))) (eE ≫ R)).hom ≫
        ((Linv ≫ cC) ≫ a) ◁
          (Iso.refl ((ai ≫ (cK ≫ (bT ≫ PX))) ≫ (eE ≫ R)) ≪⊗≫
            whiskerLeftIso (ai ≫ cK ≫ bT) (Iso.refl ((eE ≫ R) ≫ P) ≪⊗≫ whiskerLeftIso eE rN.symm ≪⊗≫
              whiskerRightIso iE R ≪⊗≫ Iso.refl (PX ≫ (eE ≫ R))).symm ≪⊗≫
            whiskerLeftIso (ai ≫ cK ≫ bT) (whiskerRightIso ((α_ bX cE L).symm ≪≫ whiskerRightIso nE.symm L ≪≫
              α_ eE bI' L ≪≫ whiskerLeftIso eE ζ).symm P) ≪⊗≫
            whiskerLeftIso (ai ≫ cK) (whiskerRightIso νT ((cE ≫ L) ≫ P)) ≪⊗≫
            whiskerLeftIso ai (whiskerRightIso ρKN (L ≫ P)) ≪⊗≫
            Iso.refl ((ai ≫ (cN ≫ L)) ≫ P)).hom := by
  -- `hI` for the inverse square, after the closing 2-cell `τ ; ψ`
  have hIt : PI ◁ (τGE.hom ≫ ψ.hom) ≫ is.inv = (α_ PI eG eE).inv ≫ iG.inv ▷ eE ≫ (α_ eG PX eE).hom ≫
      eG ◁ iE.inv ≫ (α_ eG eE PI).inv ≫ (τGE.hom ≫ ψ.hom) ▷ PI := by
    rw [Iso.comp_inv_eq]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [hI]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  -- `hN` after the closing 2-cell
  have hNt : (τGE.hom ≫ ψ.hom) ▷ bI' ≫ nS.hom = ((α_ eG eE bI').hom ≫ eG ◁ nE.hom ≫ (α_ eG bX cE).inv ≫
      nG.hom ▷ cE ≫ (α_ bI' cG cE).hom) ≫ bI' ◁ (ρGE ≪≫ χ).hom := by
    rw [comp_whiskerRight, Category.assoc, hN]
    simp only [Iso.trans_hom, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc]
  have hTt : (ρGE ≪≫ χ).hom ≫ ρCN.inv = ρCK.inv ▷ cE ≫ (α_ cC cK cE).hom ≫ cC ◁ ρKN.hom := by
    rw [Iso.trans_hom, Category.assoc, hT]
  obtain ⟨c1, hc1, hc1'⟩ := sx_cross_right (P := P) (Rinv := Rinv) (R := R) (τGE.hom ≫ ψ.hom) rN rI is iG iE hIt
  obtain ⟨c2, hc2, hc2'⟩ := sx_loop_right (a := a) (ai := ai) (τGE.hom ≫ ψ.hom) ζ nS nG nE k zbs νT ρCN (ρGE ≪≫ χ)
    ρCK ρKN ηa hNt hTt hS
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp, Iso.refl_hom, BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ c1 ⊗≫ ((Rinv ≫ es) ◁ ζ.inv) ▷ P ⊗≫ (Rinv ◁ (nS.hom ▷ L)) ▷ P ⊗≫ (k.hom ▷ (cS ≫ L)) ▷ P ⊗≫
          (Linv ◁ (ρCN.inv ▷ L)) ▷ P ⊗≫ ((Linv ≫ cC) ◁ (ηa.hom ▷ (cN ≫ L))) ▷ P ⊗≫
          𝟙 (((Linv ≫ cC) ≫ a) ≫ ((ai ≫ (cN ≫ L)) ≫ P)) := by
        rw [hc1]
        bicategory
    _ = 𝟙 _ ⊗≫ rI.hom ▷ (eG ≫ (eE ≫ R)) ⊗≫ Rinv ◁ (iG.inv ▷ (eE ≫ R)) ⊗≫ (Rinv ≫ eG) ◁ (iE.inv ▷ R) ⊗≫
          (Rinv ≫ eG ≫ eE) ◁ rN.hom ⊗≫ c2 ▷ P ⊗≫ 𝟙 (((Linv ≫ cC) ≫ a) ≫ ((ai ≫ (cN ≫ L)) ≫ P)) := by
        rw [hc1', hc2]
        bicategory
    _ = 𝟙 _ ⊗≫ rI.hom ▷ (eG ≫ (eE ≫ R)) ⊗≫ Rinv ◁ (iG.inv ▷ (eE ≫ R)) ⊗≫
          ((Rinv ≫ eG) ◁ (iE.inv ▷ R ≫ (α_ eE PI R).hom ≫ eE ◁ rN.hom ≫ (α_ eE R P).inv) ≫
            (zbs.hom ≫ Linv ◁ ((ρCK.inv ≫ cC ◁ ((λ_ cK).inv ≫ ηa.hom ▷ cK)) ▷ bT)) ▷ ((eE ≫ R) ≫ P)) ⊗≫
          ((Linv ≫ (cC ≫ ((a ≫ ai) ≫ cK))) ◁
            (bT ◁ (eE ◁ ζ.inv ≫ (α_ eE bI' L).inv ≫ nE.hom ▷ L ≫ (α_ bX cE L).hom) ≫
              (α_ bT bX (cE ≫ L)).inv ≫ νT.hom ▷ (cE ≫ L) ≫ (λ_ (cE ≫ L)).hom)) ▷ P ⊗≫
          ((Linv ≫ (cC ≫ (a ≫ ai))) ◁ (ρKN.hom ▷ L)) ▷ P ⊗≫
          𝟙 (((Linv ≫ cC) ≫ a) ≫ ((ai ≫ (cN ≫ L)) ≫ P)) := by
        rw [hc2']
        bicategory
    _ = 𝟙 _ ⊗≫ rI.hom ▷ (eG ≫ (eE ≫ R)) ⊗≫ Rinv ◁ (iG.inv ▷ (eE ≫ R)) ⊗≫
          ((zbs.hom ≫ Linv ◁ ((ρCK.inv ≫ cC ◁ ((λ_ cK).inv ≫ ηa.hom ▷ cK)) ▷ bT)) ▷ ((PX ≫ eE) ≫ R) ≫
            (Linv ≫ ((cC ≫ ((a ≫ ai) ≫ cK)) ≫ bT)) ◁
              (iE.inv ▷ R ≫ (α_ eE PI R).hom ≫ eE ◁ rN.hom ≫ (α_ eE R P).inv)) ⊗≫
          ((Linv ≫ (cC ≫ ((a ≫ ai) ≫ cK))) ◁
            (bT ◁ (eE ◁ ζ.inv ≫ (α_ eE bI' L).inv ≫ nE.hom ▷ L ≫ (α_ bX cE L).hom) ≫
              (α_ bT bX (cE ≫ L)).inv ≫ νT.hom ▷ (cE ≫ L) ≫ (λ_ (cE ≫ L)).hom)) ▷ P ⊗≫
          ((Linv ≫ (cC ≫ (a ≫ ai))) ◁ (ρKN.hom ▷ L)) ▷ P ⊗≫
          𝟙 (((Linv ≫ cC) ≫ a) ≫ ((ai ≫ (cN ≫ L)) ≫ P)) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Abstract

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-- **(SX-R)**: the corner `(𝖯, 𝖰)` of the saddle exchange — the cell `λ₂ = sxLam2` (the scalar box of `⟨M⟩ = C ⊙ K′ ⊙ E` carried
back past `P` and swapped through `ζ_A` as one loop, split as `C | K′E`) is the frame's way `(t′ ▷ 𝖰) ; α ; (𝖯 ◁ u′)`:
`sx_corner_right` at the landed `blockInterchange_comp_right` and `blockInterchange_natural_right`, the landed
`braidNat_tensorLeftComp_hom` and `braidNat_natural`, the tensorator's associativity and naturality
(`tensorRight_map₂_associator`, `tensorRightComp_natural_right`: the re-split) and (SWAP-src) at the whole source `G_M`
(`sxSwapSrc`). -/
theorem sxR : SXR d P M := by
  have hI := blockInterchange_natural_right P (shWordIso d M).hom
  rw [MonoidalBicategory.blockInterchange_comp_right P (genSource d M) d.ev] at hI
  have hN := braidNat_natural (𝟙 (𝟙 A)) (shWordIso d M).hom
  rw [braidNat_tensorLeftComp_hom (X := A) (genSource d M) d.ev] at hN
  -- the re-split of the tensorators of `− ⊗ U_A`: `(C K′) | E` against `C | K′E`
  have hT : (tensorRightComp (genSource d M) d.ev A).hom ≫
        ((tensorFun B).map₂Iso (Iso.prod (shWordIso d M) (Iso.refl (𝟙 A)))).hom ≫
        (tensorRightComp d.coev (lambdaEshRest d M) A).inv =
      (tensorRightComp d.coev (sxK' d M) A).inv ▷ (d.ev ⊗ₘ 𝟙 A) ≫ (α_ _ _ _).hom ≫
        (d.coev ⊗ₘ 𝟙 A) ◁ (tensorRightComp (sxK' d M) d.ev A ≪≫
          (tensorFun B).map₂Iso (Iso.prod (α_ (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) d.ev) (Iso.refl (𝟙 A)))).hom := by
    have e₁ := tensorRight_map₂_associator d.coev (sxK' d M) d.ev A
    have e₂ := tensorRightComp_natural_right d.coev (α_ (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) d.ev).hom A
    have e₃ : ((tensorFun B).map₂Iso (Iso.prod (shWordIso d M) (Iso.refl (𝟙 A)))).hom =
        (tensorFun B).map₂ (a := (unitObj B, A)) (b := (unitObj B, A))
            ((α_ d.coev (sxK' d M) d.ev).hom ×ₘ 𝟙 (𝟙 A)) ≫
          (tensorFun B).map₂ (a := (unitObj B, A)) (b := (unitObj B, A))
            ((d.coev ◁ (α_ (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) d.ev).hom) ×ₘ 𝟙 (𝟙 A)) := by
      rw [map₂_mkHom_comp_id]
      rfl
    rw [e₃, e₁]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% e₂]
    simp only [Iso.hom_inv_id, Category.comp_id, Iso.trans_hom, whiskerLeft_comp, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom]
  exact sx_corner_right (tensorLeftComp A (genSource d M) d.ev)
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (shWordIso d M)))
    (tensorRightComp (genSource d M) d.ev A) ((tensorFun B).map₂Iso (Iso.prod (shWordIso d M) (Iso.refl (𝟙 A))))
    (tensorRightComp d.coev (lambdaEshRest d M) A) (tensorRightComp d.coev (sxK' d M) A)
    (tensorRightComp (sxK' d M) d.ev A ≪≫
      (tensorFun B).map₂Iso (Iso.prod (α_ (M ⊗ₘ 𝟙 d.dual) (braid A d.dual) d.ev) (Iso.refl (𝟙 A))))
    (runitNat P) (runitInvNaturality P) (blockInterchange P (shWord d M)) (blockInterchange P (genSource d M))
    (blockInterchange P d.ev) (braidUnitZetaIso A) (braidNat (𝟙 A) (shWord d M)) (braidNat (𝟙 A) (genSource d M))
    (braidNat (𝟙 A) d.ev) (bigSqRunitInvBraid A) (Cattrace.ZigzagBraided.zbSrc (genSource d M)) (syllepsis (d.dual ⊗ A) A)
    (assocUnit A d.dual A) hI hN hT (sxSwapSrc (genSource d M))

end TwoDualizableData

end Cattrace
