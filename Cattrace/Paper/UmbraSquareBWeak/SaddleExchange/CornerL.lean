import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.SwapSnk
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts

/-!
# (SX-L): the corner `(𝖰*, 𝖯*)` of the saddle exchange

Four theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXB, 2026-12-02). (SX-L) is the proposition
`Cattrace.TwoDualizableData.SXL d P M` of `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts` (the statement module of the
corner identities), for a 2-dualizable datum `d` on `A` and two boxes `P`, `M : A ⟶ A`: `λ₁ = (𝖰* ◁ t) ; α⁻¹ ; (u ▷ 𝖯*)`.
`sxL d P M` proves it; the three other theorems are its steps in an arbitrary bicategory.

## The cells

`A* = d.dual`, `I = unitObj B`, `U_Y = 𝟙 Y`, `b_{Y,Z} = braid Y Z`, `R_A = runit A`, `L_A = lunit A` with adjoint inverses `R•_A`, `L•_A`;
`E* = d.evDual`, `C* = d.coevDual`, `F_P = genSink d P`, `K = sxK d P` (so that `F_P` re-brackets to `K ⊙ C*`); `𝖰* = d.splitQStar`,
`𝖯* = d.splitPStar` are two half-frames and `Y_L = sxFrameL d P M`.

* `λ₁ = sxLam1 d P M : 𝖰* ⊙ tl ≅ hd ⊙ 𝖯*` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Frame`): the frame read as the scalar
  box of `E* ⊙ F_P`, the box carried past `M`, the scalar re-bracketed, swapped to the other side of the strand through `u_A` as one
  loop, and split.
* `t = sxT d P M : tl ≅ Y_L ⊙ 𝖯*` and `u = sxU d P M : 𝖰* ⊙ Y_L ≅ hd` (the statement module): the tail and the head conversion — `M`
  through the tail, the sink split as `K ⊙ C*` (`sxSinkSplit d P`), the strand past the sink `C*` through `ζ_A` (`Cattrace.ZigzagBraided.zbSnk C*`
  inverted), the unit of the associator; `M` out through `𝖰*`, the tensorator at `(E*, K)`, the strand past the source `E* ⊙ K`
  through `u_A`, the syllepsis `ν_{A⊗A*,A}`.

## The theorems

* `sxL d P M : SXL d P M` — `sxLam1 d P M` is the composite of `𝖰* ◁ sxT d P M`, the associator inverted and `sxU d P M ▷ 𝖯*`.
* `sx_cross_left` (any bicategory) — (CROSS-L): a box `M` across a composite letter. For an isomorphism `τ : e_E ⊙ e_F ≅ e_s`, box
  squares `r_N : M_I ⊙ R ≅ R ⊙ M`, `r_I : M ⊙ R• ≅ R• ⊙ M_I`, `i_s : e_s ⊙ M_I ≅ M_I ⊙ e_s`, `i_F : e_F ⊙ M_I ≅ M_X ⊙ e_F`,
  `i_E : e_E ⊙ M_X ≅ M_I ⊙ e_E` and the hypothesis `hI` (`i_s` is `τ⁻¹`, the pasting of `i_F` and `i_E`, `τ`): one 2-cell
  `((R• ⊙ e_E) ⊙ (e_F ⊙ R)) ⊙ M ⟹ M ⊙ (R• ⊙ (e_s ⊙ R))` is both "`τ`, `r_N⁻¹`, `i_s`, `r_I⁻¹`" and "`r_N⁻¹`, `i_F`, `i_E`, `r_I⁻¹`, `τ`".
* `sx_loop_left` (any bicategory) — (LOOP-L) with (SWAP-snk): without the box. One 2-cell
  `(R• ⊙ e_E) ⊙ (e_F ⊙ R) ⟹ (L• ⊙ (c_g ⊙ a)) ⊙ (a• ⊙ (c_C ⊙ L))` is both "the loop closed (`τ_{EF}`), re-bracketed (`φ`), swapped as one
  loop (`m`, the square `n_s` inverted, `u`) and split (`ρ_{gC}⁻¹`, the unit `η_a`)" and "the sink split (`σ`), the strand past the
  sink (`z_b⁻¹`), `η_a`; then `τ_{EK}`, the strand past the source (`m`, the square `n_g` inverted); then the cancellation `ν_U`".
  Hypotheses: `hT` (`τ_{EF} ; φ` is `σ`, `τ_{EK}`, `τ_{gC}`); `hN` (the square `n_s` of the composite is `ρ_{gC}⁻¹`, the pasting of `n_C`
  and `n_g`, `τ_{gC}`); `hS`, the conclusion of `sx_swap_snk` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.SwapSnk`)
  on these letters.
* `sx_corner_left` (any bicategory) — (SX-L) on abstract letters: the three isomorphisms of `SXL` are written out as the texts of
  `sxLam1`, `sxT`, `sxU`; hypotheses `hI`, `hT`, `hN`, `hS`.

**The class.** The three abstract theorems bind a bicategory, nothing else. `sxL` is typed over and binds
`SymmetricMonoidalBicategoryWeak`, with `d : TwoDualizableData A`.

**Proof.** `sx_cross_left`: `hI` is substituted; two uses of the interchange law (`whisker_exchange`, Mathlib). `sx_loop_left`: `hN` is
solved for the inverse square of the composite, `hS` is read as an equation of 2-cells, `hT` is substituted; four interchanges.
`sx_corner_left`: `sx_cross_left`, `sx_loop_left` and one interchange (the box through the head against the sink side); the tactic
`bicategory` between the steps of all three. `sxL`: `sx_corner_left` at the letters `e_E = U_A ⊗ E*`, `e_F = U_A ⊗ F_P`,
`e_K = U_A ⊗ K`, `e_C = U_A ⊗ C*`, the tensorators `tensorLeftComp` of `U_A ⊗ −` and `tensorRightComp` of `− ⊗ U_A`, the box squares
`runitNat M`, `runitInvNaturality M`, `blockInterchange M −`, `m = runitInv_iso_lunitInv_braidUnit A`, `u = braidUnitUIso A`, the
squares `braidNat − (𝟙 A)`, `z_b = Cattrace.ZigzagBraided.zbSnk C*`, `ν_U = syllepsis (A ⊗ A*) A`, `η_a = assocUnit A A* A`, and

* `hI` — the landed `blockInterchange_comp_right` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeComp`) at
  `(M, E*, F_P)`;
* `hT` — proved in place from the landed `tensorLeftComp_natural_right` (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`),
  `tensorLeft_map₂_associator_inv` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft`) and `map₂_id_mkHom_comp`
  (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`): the naturality and the associativity of the tensorator of `U_A ⊗ −`;
* `hN` — the landed `braidNat_tensorRightComp_hom` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`): the square
  of the braiding at `(−, U_A)` at a composite;
* `hS` — (SWAP-snk) at the sink `C*`: `sxSwapSnk d.coevDual`.

**The consumer.** `saddleExchange_of_parts` of the statement module takes `SXL d P M` as a hypothesis; it is applied to `sxL d P M` in the assembly of the route
(a later module).

**Source.** No document states it; (SX-L) is a proposition of the statement module, and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Abstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **(CROSS-L), in any bicategory.** A box `M` (with `M_I`, `M_X` its images on the two sides of the letters) across the composite
letter `e_s ≅ e_E ⊙ e_F`: if the square `i_s` of the composite is the pasting of the squares `i_F`, `i_E` of the factors between the
tensorator `τ` (`hI`), then "`τ`, `R` at `M`, `i_s`, `R•` at `M`" is "`R` at `M`, `i_F`, `i_E`, `R•` at `M`, `τ`". -/
theorem sx_cross_left {oA oR oW : C} {M : oA ⟶ oA} {MI : oR ⟶ oR} {MX : oW ⟶ oW} {Rinv : oA ⟶ oR} {R : oR ⟶ oA}
    {eE : oR ⟶ oW} {eF : oW ⟶ oR} {es : oR ⟶ oR}
    (τEF : eE ≫ eF ≅ es) (rN : MI ≫ R ≅ R ≫ M) (rI : M ≫ Rinv ≅ Rinv ≫ MI)
    (is : es ≫ MI ≅ MI ≫ es) (iF : eF ≫ MI ≅ MX ≫ eF) (iE : eE ≫ MX ≅ MI ≫ eE)
    (hI : is.hom = τEF.inv ▷ MI ≫ (α_ eE eF MI).hom ≫ eE ◁ iF.hom ≫ (α_ eE MX eF).inv ≫ iE.hom ▷ eF ≫
      (α_ MI eE eF).hom ≫ MI ◁ τEF.hom) :
    ∃ c : ((Rinv ≫ eE) ≫ (eF ≫ R)) ≫ M ⟶ M ≫ (Rinv ≫ (es ≫ R)),
      c = 𝟙 _ ⊗≫ Rinv ◁ (τEF.hom ▷ (R ≫ M)) ⊗≫ (Rinv ≫ es) ◁ rN.inv ⊗≫ Rinv ◁ (is.hom ▷ R) ⊗≫
          rI.inv ▷ (es ≫ R) ⊗≫ 𝟙 _ ∧
      c = 𝟙 _ ⊗≫ (Rinv ≫ eE ≫ eF) ◁ rN.inv ⊗≫ (Rinv ≫ eE) ◁ (iF.hom ▷ R) ⊗≫ Rinv ◁ (iE.hom ▷ (eF ≫ R)) ⊗≫
          rI.inv ▷ ((eE ≫ eF) ≫ R) ⊗≫ (M ≫ Rinv) ◁ (τEF.hom ▷ R) ⊗≫ 𝟙 _ := by
  have hI' : τEF.hom ▷ MI ≫ is.hom = (α_ eE eF MI).hom ≫ eE ◁ iF.hom ≫ (α_ eE MX eF).inv ≫ iE.hom ▷ eF ≫
      (α_ MI eE eF).hom ≫ MI ◁ τEF.hom := by
    rw [hI, hom_inv_whiskerRight_assoc]
  refine ⟨_, rfl, ?_⟩
  calc _ = 𝟙 _ ⊗≫ Rinv ◁ (τEF.hom ▷ (R ≫ M) ≫ es ◁ rN.inv) ⊗≫ Rinv ◁ (is.hom ▷ R) ⊗≫ rI.inv ▷ (es ≫ R) ⊗≫
          𝟙 (M ≫ (Rinv ≫ (es ≫ R))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ Rinv ◁ ((eE ≫ eF) ◁ rN.inv ≫ τEF.hom ▷ (MI ≫ R)) ⊗≫ Rinv ◁ (is.hom ▷ R) ⊗≫ rI.inv ▷ (es ≫ R) ⊗≫
          𝟙 (M ≫ (Rinv ≫ (es ≫ R))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE ≫ eF) ◁ rN.inv ⊗≫ Rinv ◁ ((τEF.hom ▷ MI ≫ is.hom) ▷ R) ⊗≫ rI.inv ▷ (es ≫ R) ⊗≫
          𝟙 (M ≫ (Rinv ≫ (es ≫ R))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE ≫ eF) ◁ rN.inv ⊗≫
          Rinv ◁ (((α_ eE eF MI).hom ≫ eE ◁ iF.hom ≫ (α_ eE MX eF).inv ≫ iE.hom ▷ eF ≫ (α_ MI eE eF).hom ≫
            MI ◁ τEF.hom) ▷ R) ⊗≫
          rI.inv ▷ (es ≫ R) ⊗≫ 𝟙 (M ≫ (Rinv ≫ (es ≫ R))) := by
        rw [hI']
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE ≫ eF) ◁ rN.inv ⊗≫ (Rinv ≫ eE) ◁ (iF.hom ▷ R) ⊗≫ Rinv ◁ (iE.hom ▷ (eF ≫ R)) ⊗≫
          ((Rinv ≫ MI) ◁ (τEF.hom ▷ R) ≫ rI.inv ▷ (es ≫ R)) ⊗≫ 𝟙 (M ≫ (Rinv ≫ (es ≫ R))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE ≫ eF) ◁ rN.inv ⊗≫ (Rinv ≫ eE) ◁ (iF.hom ▷ R) ⊗≫ Rinv ◁ (iE.hom ▷ (eF ≫ R)) ⊗≫
          (rI.inv ▷ ((eE ≫ eF) ≫ R) ≫ (M ≫ Rinv) ◁ (τEF.hom ▷ R)) ⊗≫ 𝟙 (M ≫ (Rinv ≫ (es ≫ R))) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **(LOOP-L) with (SWAP-snk), in any bicategory.** The closed loop `e_E ⊙ e_F` under the scalar box (tensorator `τ_{EF}`, the
re-bracketing `φ`), swapped through `u` as one loop (`m`, the square `n_s` of the composite, `u`) and split (`ρ⁻¹`, the unit `η_a`) is:
the sink split (`σ`), the strand past the sink through `ζ` (`zb⁻¹`), `η_a`; then the tensorator `τ_{EK}`, the strand past the source
through `u` (`m`, `n_g⁻¹`), and `ν`. Hypotheses: `hT` (the tensorators), `hN` (the square of `b` at the composite `g ⊙ C*`), `hS`
((SWAP-snk) at the sink). -/
theorem sx_loop_left {oA oR oL oW oV oU : C} {Rinv : oA ⟶ oR} {R : oR ⟶ oA} {Linv : oA ⟶ oL} {L : oL ⟶ oA}
    {eE : oR ⟶ oW} {eF : oW ⟶ oR} {eK : oW ⟶ oV} {eC : oV ⟶ oR} {eg : oR ⟶ oV} {es es' : oR ⟶ oR}
    {bV : oV ⟶ oU} {bU : oU ⟶ oV} {bI : oL ⟶ oR} {a : oU ⟶ oW} {ai : oW ⟶ oU}
    {cC : oU ⟶ oL} {cg : oL ⟶ oU} {cs : oL ⟶ oL}
    (τEF : eE ≫ eF ≅ es) (φ : es ≅ es') (σ : eF ≅ eK ≫ eC) (τEK : eE ≫ eK ≅ eg) (τgC : eg ≫ eC ≅ es')
    (ρgC : cg ≫ cC ≅ cs) (m : Rinv ≅ Linv ≫ bI) (u : bI ≫ R ≅ L)
    (ns : cs ≫ bI ≅ bI ≫ es') (ng : cg ≫ bU ≅ bI ≫ eg) (nC : cC ≫ bI ≅ bU ≫ eC)
    (zb : bV ≫ (cC ≫ L) ≅ eC ≫ R) (νU : bU ≫ bV ≅ 𝟙 oU) (ηa : 𝟙 oU ≅ a ≫ ai)
    (hT : τEF.hom ≫ φ.hom = eE ◁ σ.hom ≫ (α_ eE eK eC).inv ≫ τEK.hom ▷ eC ≫ τgC.hom)
    (hN : ns.hom = ρgC.inv ▷ bI ≫ ((α_ cg cC bI).hom ≫ cg ◁ nC.hom ≫ (α_ cg bU eC).inv ≫ ng.hom ▷ eC ≫
      (α_ bI eg eC).hom) ≫ bI ◁ τgC.hom)
    (hS : (α_ bU eC R).symm ≪≫ whiskerRightIso nC.symm R ≪≫ α_ cC bI R ≪≫ whiskerLeftIso cC u =
      whiskerLeftIso bU zb.symm ≪⊗≫ whiskerRightIso νU (cC ≫ L) ≪⊗≫ Iso.refl (cC ≫ L)) :
    ∃ c : (Rinv ≫ eE) ≫ (eF ≫ R) ⟶ (Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L)),
      c = 𝟙 _ ⊗≫ Rinv ◁ (τEF.hom ▷ R) ⊗≫ Rinv ◁ (φ.hom ▷ R) ⊗≫ m.hom ▷ (es' ≫ R) ⊗≫ Linv ◁ (ns.inv ▷ R) ⊗≫
          (Linv ≫ cs) ◁ u.hom ⊗≫ Linv ◁ (ρgC.inv ▷ L) ⊗≫ (Linv ≫ cg) ◁ (ηa.hom ▷ (cC ≫ L)) ⊗≫ 𝟙 _ ∧
      c = 𝟙 _ ⊗≫
          (Rinv ≫ eE) ◁ (σ.hom ▷ R ≫ (α_ eK eC R).hom ≫
            eK ◁ (zb.inv ≫ bV ◁ ((λ_ (cC ≫ L)).inv ≫ ηa.hom ▷ (cC ≫ L)))) ⊗≫
          (Rinv ◁ τEK.hom ≫ m.hom ▷ eg ≫ (α_ Linv bI eg).hom ≫ Linv ◁ ng.inv) ▷ (bV ≫ ((a ≫ ai) ≫ (cC ≫ L))) ⊗≫
          (Linv ≫ cg) ◁ (νU.hom ▷ ((a ≫ ai) ≫ (cC ≫ L))) ⊗≫ 𝟙 _ := by
  -- `hN` solved for the inverse square of the composite
  have hN' : bI ◁ τgC.hom ≫ ns.inv = (α_ bI eg eC).inv ≫ ng.inv ▷ eC ≫ (α_ cg bU eC).hom ≫ cg ◁ nC.inv ≫
      (α_ cg cC bI).inv ≫ ρgC.hom ▷ bI := by
    rw [Iso.comp_inv_eq, hN]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  -- (SWAP-snk) as an equation of 2-cells
  have hS' : (α_ bU eC R).inv ≫ nC.inv ▷ R ≫ (α_ cC bI R).hom ≫ cC ◁ u.hom =
      𝟙 _ ⊗≫ bU ◁ zb.inv ⊗≫ νU.hom ▷ (cC ≫ L) ⊗≫ 𝟙 (cC ≫ L) := by
    have h := congrArg Iso.hom hS
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
      BicategoricalCoherence.iso] at h
    exact h.trans (by bicategory)
  refine ⟨_, rfl, ?_⟩
  calc _ = 𝟙 _ ⊗≫ Rinv ◁ ((τEF.hom ≫ φ.hom) ▷ R) ⊗≫ m.hom ▷ (es' ≫ R) ⊗≫ Linv ◁ (ns.inv ▷ R) ⊗≫
          (Linv ≫ cs) ◁ u.hom ⊗≫ Linv ◁ (ρgC.inv ▷ L) ⊗≫ (Linv ≫ cg) ◁ (ηa.hom ▷ (cC ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE) ◁ (σ.hom ▷ R) ⊗≫ Rinv ◁ (τEK.hom ▷ (eC ≫ R)) ⊗≫
          (Rinv ◁ (τgC.hom ▷ R) ≫ m.hom ▷ (es' ≫ R)) ⊗≫ Linv ◁ (ns.inv ▷ R) ⊗≫
          (Linv ≫ cs) ◁ u.hom ⊗≫ Linv ◁ (ρgC.inv ▷ L) ⊗≫ (Linv ≫ cg) ◁ (ηa.hom ▷ (cC ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        rw [hT]
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE) ◁ (σ.hom ▷ R) ⊗≫ Rinv ◁ (τEK.hom ▷ (eC ≫ R)) ⊗≫
          (m.hom ▷ ((eg ≫ eC) ≫ R) ≫ (Linv ≫ bI) ◁ (τgC.hom ▷ R)) ⊗≫ Linv ◁ (ns.inv ▷ R) ⊗≫
          (Linv ≫ cs) ◁ u.hom ⊗≫ Linv ◁ (ρgC.inv ▷ L) ⊗≫ (Linv ≫ cg) ◁ (ηa.hom ▷ (cC ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE) ◁ (σ.hom ▷ R) ⊗≫ Rinv ◁ (τEK.hom ▷ (eC ≫ R)) ⊗≫ m.hom ▷ ((eg ≫ eC) ≫ R) ⊗≫
          Linv ◁ ((bI ◁ τgC.hom ≫ ns.inv) ▷ R) ⊗≫
          (Linv ≫ cs) ◁ u.hom ⊗≫ Linv ◁ (ρgC.inv ▷ L) ⊗≫ (Linv ≫ cg) ◁ (ηa.hom ▷ (cC ≫ L)) ⊗≫
          𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE) ◁ (σ.hom ▷ R) ⊗≫ Rinv ◁ (τEK.hom ▷ (eC ≫ R)) ⊗≫ m.hom ▷ ((eg ≫ eC) ≫ R) ⊗≫
          Linv ◁ (ng.inv ▷ (eC ≫ R)) ⊗≫
          (Linv ≫ cg) ◁ ((α_ bU eC R).inv ≫ nC.inv ▷ R ≫ (α_ cC bI R).hom) ⊗≫
          Linv ◁ (ρgC.hom ▷ (bI ≫ R) ≫ cs ◁ u.hom) ⊗≫ Linv ◁ (ρgC.inv ▷ L) ⊗≫
          (Linv ≫ cg) ◁ (ηa.hom ▷ (cC ≫ L)) ⊗≫ 𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        rw [hN']
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE) ◁ (σ.hom ▷ R) ⊗≫ Rinv ◁ (τEK.hom ▷ (eC ≫ R)) ⊗≫ m.hom ▷ ((eg ≫ eC) ≫ R) ⊗≫
          Linv ◁ (ng.inv ▷ (eC ≫ R)) ⊗≫
          (Linv ≫ cg) ◁ ((α_ bU eC R).inv ≫ nC.inv ▷ R ≫ (α_ cC bI R).hom) ⊗≫
          Linv ◁ ((cg ≫ cC) ◁ u.hom ≫ ρgC.hom ▷ L) ⊗≫ Linv ◁ (ρgC.inv ▷ L) ⊗≫
          (Linv ≫ cg) ◁ (ηa.hom ▷ (cC ≫ L)) ⊗≫ 𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE) ◁ (σ.hom ▷ R) ⊗≫ Rinv ◁ (τEK.hom ▷ (eC ≫ R)) ⊗≫ m.hom ▷ ((eg ≫ eC) ≫ R) ⊗≫
          Linv ◁ (ng.inv ▷ (eC ≫ R)) ⊗≫
          (Linv ≫ cg) ◁ ((α_ bU eC R).inv ≫ nC.inv ▷ R ≫ (α_ cC bI R).hom ≫ cC ◁ u.hom) ⊗≫
          Linv ◁ ((ρgC.hom ≫ ρgC.inv) ▷ L) ⊗≫
          (Linv ≫ cg) ◁ (ηa.hom ▷ (cC ≫ L)) ⊗≫ 𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE) ◁ (σ.hom ▷ R) ⊗≫ Rinv ◁ (τEK.hom ▷ (eC ≫ R)) ⊗≫ m.hom ▷ ((eg ≫ eC) ≫ R) ⊗≫
          Linv ◁ (ng.inv ▷ (eC ≫ R)) ⊗≫ (Linv ≫ cg ≫ bU) ◁ zb.inv ⊗≫
          (Linv ≫ cg) ◁ (νU.hom ▷ (𝟙 oU ≫ (cC ≫ L)) ≫ 𝟙 oU ◁ (ηa.hom ▷ (cC ≫ L))) ⊗≫
          𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        rw [hS', Iso.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE) ◁ (σ.hom ▷ R) ⊗≫ Rinv ◁ (τEK.hom ▷ (eC ≫ R)) ⊗≫ m.hom ▷ ((eg ≫ eC) ≫ R) ⊗≫
          Linv ◁ (ng.inv ▷ (eC ≫ R)) ⊗≫ (Linv ≫ cg ≫ bU) ◁ zb.inv ⊗≫
          (Linv ≫ cg) ◁ ((bU ≫ bV) ◁ (ηa.hom ▷ (cC ≫ L)) ≫ νU.hom ▷ ((a ≫ ai) ≫ (cC ≫ L))) ⊗≫
          𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE) ◁ (σ.hom ▷ R) ⊗≫
          ((Rinv ◁ τEK.hom ≫ m.hom ▷ eg ≫ (α_ Linv bI eg).hom ≫ Linv ◁ ng.inv) ▷ (eC ≫ R) ≫
            (Linv ≫ (cg ≫ bU)) ◁ (zb.inv ≫ bV ◁ ((λ_ (cC ≫ L)).inv ≫ ηa.hom ▷ (cC ≫ L)))) ⊗≫
          (Linv ≫ cg) ◁ (νU.hom ▷ ((a ≫ ai) ≫ (cC ≫ L))) ⊗≫ 𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE) ◁ (σ.hom ▷ R) ⊗≫
          ((Rinv ≫ (eE ≫ eK)) ◁ (zb.inv ≫ bV ◁ ((λ_ (cC ≫ L)).inv ≫ ηa.hom ▷ (cC ≫ L))) ≫
            (Rinv ◁ τEK.hom ≫ m.hom ▷ eg ≫ (α_ Linv bI eg).hom ≫ Linv ◁ ng.inv) ▷ (bV ≫ ((a ≫ ai) ≫ (cC ≫ L)))) ⊗≫
          (Linv ≫ cg) ◁ (νU.hom ▷ ((a ≫ ai) ≫ (cC ≫ L))) ⊗≫ 𝟙 ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **(SX-L), in any bicategory**: the corner identity `λ₁ = (𝖰* ◁ t) ; α⁻¹ ; (u ▷ 𝖯*)` in the shape of `SXL` (the three
isomorphisms are the texts of `sxLam1`, `sxT`, `sxU` on abstract letters), from (CROSS-L), (LOOP-L) and one interchange of the box
through the head (`i_E`, `R•` at `M`) with the sink side (`σ`, `zb⁻¹`, `η_a`). -/
theorem sx_corner_left {oA oR oL oW oV oU : C} {M : oA ⟶ oA} {MI : oR ⟶ oR} {MX : oW ⟶ oW}
    {Rinv : oA ⟶ oR} {R : oR ⟶ oA} {Linv : oA ⟶ oL} {L : oL ⟶ oA}
    {eE : oR ⟶ oW} {eF : oW ⟶ oR} {eK : oW ⟶ oV} {eC : oV ⟶ oR} {eg : oR ⟶ oV} {es es' : oR ⟶ oR}
    {bV : oV ⟶ oU} {bU : oU ⟶ oV} {bI : oL ⟶ oR} {a : oU ⟶ oW} {ai : oW ⟶ oU}
    {cC : oU ⟶ oL} {cg : oL ⟶ oU} {cs : oL ⟶ oL}
    (τEF : eE ≫ eF ≅ es) (φ : es ≅ es') (σ : eF ≅ eK ≫ eC) (τEK : eE ≫ eK ≅ eg) (τgC : eg ≫ eC ≅ es')
    (ρgC : cg ≫ cC ≅ cs) (rN : MI ≫ R ≅ R ≫ M) (rI : M ≫ Rinv ≅ Rinv ≫ MI)
    (is : es ≫ MI ≅ MI ≫ es) (iF : eF ≫ MI ≅ MX ≫ eF) (iE : eE ≫ MX ≅ MI ≫ eE)
    (m : Rinv ≅ Linv ≫ bI) (u : bI ≫ R ≅ L)
    (ns : cs ≫ bI ≅ bI ≫ es') (ng : cg ≫ bU ≅ bI ≫ eg) (nC : cC ≫ bI ≅ bU ≫ eC)
    (zb : bV ≫ (cC ≫ L) ≅ eC ≫ R) (νU : bU ≫ bV ≅ 𝟙 oU) (ηa : 𝟙 oU ≅ a ≫ ai)
    (hI : is.hom = τEF.inv ▷ MI ≫ (α_ eE eF MI).hom ≫ eE ◁ iF.hom ≫ (α_ eE MX eF).inv ≫ iE.hom ▷ eF ≫
      (α_ MI eE eF).hom ≫ MI ◁ τEF.hom)
    (hT : τEF.hom ≫ φ.hom = eE ◁ σ.hom ≫ (α_ eE eK eC).inv ≫ τEK.hom ▷ eC ≫ τgC.hom)
    (hN : ns.hom = ρgC.inv ▷ bI ≫ ((α_ cg cC bI).hom ≫ cg ◁ nC.hom ≫ (α_ cg bU eC).inv ≫ ng.hom ▷ eC ≫
      (α_ bI eg eC).hom) ≫ bI ◁ τgC.hom)
    (hS : (α_ bU eC R).symm ≪≫ whiskerRightIso nC.symm R ≪≫ α_ cC bI R ≪≫ whiskerLeftIso cC u =
      whiskerLeftIso bU zb.symm ≪⊗≫ whiskerRightIso νU (cC ≫ L) ≪⊗≫ Iso.refl (cC ≫ L)) :
    ((α_ (Rinv ≫ eE) (eF ≫ R) M).symm ≪≫
        whiskerRightIso (α_ Rinv eE (eF ≫ R) ≪≫
          whiskerLeftIso Rinv ((α_ eE eF R).symm ≪≫ whiskerRightIso τEF R)) M ≪≫
        (Iso.refl ((Rinv ≫ (es ≫ R)) ≫ M) ≪⊗≫ whiskerLeftIso Rinv (whiskerLeftIso es rN.symm) ≪⊗≫
          whiskerLeftIso Rinv (whiskerRightIso is R) ≪⊗≫ whiskerRightIso rI.symm (es ≫ R) ≪⊗≫
          Iso.refl (M ≫ (Rinv ≫ (es ≫ R)))) ≪≫
        whiskerLeftIso M (whiskerLeftIso Rinv (whiskerRightIso φ R) ≪≫
          (whiskerRightIso m (es' ≫ R) ≪⊗≫ whiskerLeftIso Linv (whiskerRightIso ns.symm R) ≪⊗≫
            whiskerLeftIso Linv (whiskerLeftIso cs u) ≪⊗≫ Iso.refl (Linv ≫ (cs ≫ L))) ≪≫
          (whiskerLeftIso Linv (whiskerRightIso ρgC.symm L) ≪⊗≫
            whiskerLeftIso (Linv ≫ cg) (whiskerRightIso ηa (cC ≫ L)) ≪⊗≫
            Iso.refl ((Linv ≫ (cg ≫ a)) ≫ (ai ≫ (cC ≫ L))))) ≪≫
        (α_ M (Linv ≫ (cg ≫ a)) (ai ≫ (cC ≫ L))).symm).hom =
      (Rinv ≫ eE) ◁
          ((Iso.refl ((eF ≫ R) ≫ M) ≪⊗≫ whiskerLeftIso eF rN.symm ≪⊗≫ whiskerRightIso iF R ≪⊗≫
              Iso.refl (MX ≫ (eF ≫ R))) ≪⊗≫
            whiskerLeftIso MX (whiskerRightIso σ R) ≪⊗≫
            whiskerLeftIso (MX ≫ eK) zb.symm ≪⊗≫
            whiskerLeftIso (MX ≫ eK ≫ bV) (whiskerRightIso ηa (cC ≫ L)) ≪⊗≫
            Iso.refl ((MX ≫ (eK ≫ (bV ≫ a))) ≫ (ai ≫ (cC ≫ L)))).hom ≫
        (α_ (Rinv ≫ eE) (MX ≫ (eK ≫ (bV ≫ a))) (ai ≫ (cC ≫ L))).inv ≫
        (Iso.refl ((Rinv ≫ eE) ≫ (MX ≫ (eK ≫ (bV ≫ a)))) ≪⊗≫
            whiskerRightIso (Iso.refl (M ≫ (Rinv ≫ eE)) ≪⊗≫ whiskerRightIso rI eE ≪⊗≫
              whiskerLeftIso Rinv iE.symm ≪⊗≫ Iso.refl ((Rinv ≫ eE) ≫ MX)).symm (eK ≫ (bV ≫ a)) ≪⊗≫
            whiskerLeftIso (M ≫ Rinv) (whiskerRightIso τEK (bV ≫ a)) ≪⊗≫
            whiskerLeftIso M (whiskerRightIso (whiskerRightIso m eg ≪≫ α_ Linv bI eg ≪≫
              whiskerLeftIso Linv ng.symm) (bV ≫ a)) ≪⊗≫
            whiskerLeftIso (M ≫ Linv ≫ cg) (whiskerRightIso νU a) ≪⊗≫
            Iso.refl (M ≫ (Linv ≫ (cg ≫ a)))).hom ▷ (ai ≫ (cC ≫ L)) := by
  obtain ⟨c1, hc1, hc1'⟩ := sx_cross_left (M := M) (Rinv := Rinv) (R := R) τEF rN rI is iF iE hI
  obtain ⟨c2, hc2, hc2'⟩ := sx_loop_left (a := a) (ai := ai) τEF φ σ τEK τgC ρgC m u ns ng nC zb νU ηa hT hN hS
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp, Iso.refl_hom, BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ c1 ⊗≫ M ◁ (Rinv ◁ (φ.hom ▷ R)) ⊗≫ M ◁ (m.hom ▷ (es' ≫ R)) ⊗≫ M ◁ (Linv ◁ (ns.inv ▷ R)) ⊗≫
          M ◁ ((Linv ≫ cs) ◁ u.hom) ⊗≫ M ◁ (Linv ◁ (ρgC.inv ▷ L)) ⊗≫
          M ◁ ((Linv ≫ cg) ◁ (ηa.hom ▷ (cC ≫ L))) ⊗≫ 𝟙 ((M ≫ (Linv ≫ (cg ≫ a))) ≫ (ai ≫ (cC ≫ L))) := by
        rw [hc1]
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE ≫ eF) ◁ rN.inv ⊗≫ (Rinv ≫ eE) ◁ (iF.hom ▷ R) ⊗≫ Rinv ◁ (iE.hom ▷ (eF ≫ R)) ⊗≫
          rI.inv ▷ ((eE ≫ eF) ≫ R) ⊗≫ M ◁ c2 ⊗≫ 𝟙 ((M ≫ (Linv ≫ (cg ≫ a))) ≫ (ai ≫ (cC ≫ L))) := by
        rw [hc1', hc2]
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE ≫ eF) ◁ rN.inv ⊗≫ (Rinv ≫ eE) ◁ (iF.hom ▷ R) ⊗≫
          ((Rinv ◁ iE.hom ≫ (α_ Rinv MI eE).inv ≫ rI.inv ▷ eE ≫ (α_ M Rinv eE).hom) ▷ (eF ≫ R) ≫
            (M ≫ (Rinv ≫ eE)) ◁ (σ.hom ▷ R ≫ (α_ eK eC R).hom ≫
              eK ◁ (zb.inv ≫ bV ◁ ((λ_ (cC ≫ L)).inv ≫ ηa.hom ▷ (cC ≫ L))))) ⊗≫
          M ◁ ((Rinv ◁ τEK.hom ≫ m.hom ▷ eg ≫ (α_ Linv bI eg).hom ≫ Linv ◁ ng.inv) ▷
            (bV ≫ ((a ≫ ai) ≫ (cC ≫ L)))) ⊗≫
          M ◁ ((Linv ≫ cg) ◁ (νU.hom ▷ ((a ≫ ai) ≫ (cC ≫ L)))) ⊗≫
          𝟙 ((M ≫ (Linv ≫ (cg ≫ a))) ≫ (ai ≫ (cC ≫ L))) := by
        rw [hc2']
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ≫ eE ≫ eF) ◁ rN.inv ⊗≫ (Rinv ≫ eE) ◁ (iF.hom ▷ R) ⊗≫
          ((Rinv ≫ (eE ≫ MX)) ◁ (σ.hom ▷ R ≫ (α_ eK eC R).hom ≫
              eK ◁ (zb.inv ≫ bV ◁ ((λ_ (cC ≫ L)).inv ≫ ηa.hom ▷ (cC ≫ L)))) ≫
            (Rinv ◁ iE.hom ≫ (α_ Rinv MI eE).inv ≫ rI.inv ▷ eE ≫ (α_ M Rinv eE).hom) ▷
              (eK ≫ (bV ≫ ((a ≫ ai) ≫ (cC ≫ L))))) ⊗≫
          M ◁ ((Rinv ◁ τEK.hom ≫ m.hom ▷ eg ≫ (α_ Linv bI eg).hom ≫ Linv ◁ ng.inv) ▷
            (bV ≫ ((a ≫ ai) ≫ (cC ≫ L)))) ⊗≫
          M ◁ ((Linv ≫ cg) ◁ (νU.hom ▷ ((a ≫ ai) ≫ (cC ≫ L)))) ⊗≫
          𝟙 ((M ≫ (Linv ≫ (cg ≫ a))) ≫ (ai ≫ (cC ≫ L))) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Abstract

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P M : A ⟶ A)

/-- **(SX-L)**: the corner `(𝖰*, 𝖯*)` of the saddle exchange — the cell `λ₁ = sxLam1` (the scalar box of `⟨⟨P⟩⟩ = E* ⊙ K ⊙ C*`
carried past `M` and swapped through `u_A` as one loop) is the frame's way `(𝖰* ◁ t) ; α⁻¹ ; (u ▷ 𝖯*)`: `sx_corner_left` at the landed
`blockInterchange_comp_right`, the tensorator's associativity and naturality (`tensorLeft_map₂_associator_inv`,
`tensorLeftComp_natural_right`), the landed `braidNat_tensorRightComp_hom` and (SWAP-snk) at `C*` (`sxSwapSnk`). -/
theorem sxL : SXL d P M := by
  -- the tensorators: closing `(E*, F_P)` and re-bracketing is splitting `F_P = K ⊙ C*` and closing `(E*, K)`, `(E* K, C*)`
  have hT : (tensorLeftComp A d.evDual (genSink d P)).hom ≫
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (bigSqScalarLoIso d P))).hom =
      (𝟙 A ⊗ₘ d.evDual) ◁ (sxSinkSplit d P).hom ≫ (α_ _ _ _).inv ≫
        (tensorLeftComp A d.evDual (sxK d P)).hom ▷ (𝟙 A ⊗ₘ d.coevDual) ≫
        (tensorLeftComp A (d.evDual ≫ sxK d P) d.coevDual).hom := by
    have e₁ := DualPair.tensorLeftComp_natural_right A d.evDual
      (α_ (braid d.dual A) (P ⊗ₘ 𝟙 d.dual) d.coevDual).inv
    have e₂ := tensorLeft_map₂_associator_inv A d.evDual (sxK d P) d.coevDual
    have e₃ : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (bigSqScalarLoIso d P))).hom =
        (tensorFun B).map₂ (a := (A, unitObj B)) (b := (A, unitObj B))
            (𝟙 (𝟙 A) ×ₘ (d.evDual ◁ (α_ (braid d.dual A) (P ⊗ₘ 𝟙 d.dual) d.coevDual).inv)) ≫
          (tensorFun B).map₂ (a := (A, unitObj B)) (b := (A, unitObj B))
            (𝟙 (𝟙 A) ×ₘ (α_ d.evDual (sxK d P) d.coevDual).inv) := by
      rw [map₂_id_mkHom_comp]
      rfl
    have e₄ : (sxSinkSplit d P).hom =
        (tensorFun B).map₂ (a := (A, d.dual ⊗ A)) (b := (A, unitObj B))
            (𝟙 (𝟙 A) ×ₘ (α_ (braid d.dual A) (P ⊗ₘ 𝟙 d.dual) d.coevDual).inv) ≫
          (tensorLeftComp A (sxK d P) d.coevDual).inv := rfl
    rw [e₃, e₄, ← reassoc_of% e₁, e₂]
    simp only [whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]
  exact sx_corner_left (tensorLeftComp A d.evDual (genSink d P))
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (bigSqScalarLoIso d P))) (sxSinkSplit d P)
    (tensorLeftComp A d.evDual (sxK d P)) (tensorLeftComp A (d.evDual ≫ sxK d P) d.coevDual)
    (tensorRightComp (d.evDual ≫ sxK d P) d.coevDual A) (runitNat M) (runitInvNaturality M)
    (blockInterchange M (d.evDual ≫ genSink d P)) (blockInterchange M (genSink d P)) (blockInterchange M d.evDual)
    (runitInv_iso_lunitInv_braidUnit A) (braidUnitUIso A)
    (braidNat ((d.evDual ≫ sxK d P) ≫ d.coevDual) (𝟙 A)) (braidNat (d.evDual ≫ sxK d P) (𝟙 A))
    (braidNat d.coevDual (𝟙 A)) (Cattrace.ZigzagBraided.zbSnk d.coevDual) (syllepsis (A ⊗ d.dual) A) (assocUnit A d.dual A)
    (MonoidalBicategory.blockInterchange_comp_right M d.evDual (genSink d P)) hT
    (by rw [braidNat_tensorRightComp_hom]; rfl) (sxSwapSnk d.coevDual)

end TwoDualizableData

end Cattrace
