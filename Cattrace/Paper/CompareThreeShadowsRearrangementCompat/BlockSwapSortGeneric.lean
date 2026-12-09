import Cattrace.Bicategory.Monoidal.NecklaceSigma.Comp
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1
import Cattrace.Bicategory.Monoidal.QuasistrictCasts
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetric
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetryViaBraiding

/-!
# The symmetry of `B(I, I)` on two opened blocks is the Σ-sort of their events (generic part, G3 RESIDUES)

`BlockSwapSortGeneric` (PIECES.md, the left and right block-swap leaves `rcL_blockSwap_eq_sort` / `rcR_blockSwap_eq_sort`): for two chains
`S Q : Chain I I` of composable 1-cells (the opened blocks `S'`, `Q'` as the engine lists their events), the symmetry `γ_{S,Q} = (β_ S.comp Q.comp).hom`
of `T = B(I, I)` (`unitEndSymmetry`) is a cast-conjugate (`CastConj`, NecklaceSigma.Erase) of the **sorted swap** `bssSortedSwap S Q`: `Q`'s events
carried one by one, first first, past all of `S`'s events, last first — the chain of the `|Q| · |S|` interchangers `Σ_{qⱼ, sᵢ}` between the tensorator
casts (`Chain.tlIso`, `Chain.trIso`) and the associators of `compNat` / `squarePaste`, framed by `L^•_I ◁ (− ▷ R_I)`. This is the order of the
landed engine routes (`rcL_blockSwapOp`: `E8` to the front past `Ex, b, …, C1`, then `b'`, `P`, `C2`).

The two steps: (1) `γ_{X,Y} = ω'_{X,Y} ; ω_{Y,X}⁻¹` (`unitEndSymmetry_eq_stack_comp_stack'_inv` read through the symmetry law), and inside
`ω'_{X,Y}` the tensorator `χ⁻¹_{(U,X),(Y,U)}` is the interchanger's core `unitBlockMerge Y X`; everything else (`λ^φ`, `ρ^φ`, the steps [1]–[4] of
`φ_2`, `φ(λ, ρ)`, the whole of `ω_{Y,X}` whose tensorator `χ_{(Y,U),(U,X)}` is cubical) is a cast — `bss_castConj_unitEndSymmetry`:
`CastConj (L^• ◁ (Σ_{Y,X} ▷ R)) γ_{X,Y}`. (2) `Σ_{Q.comp, S.comp}` expanded by `sigma_comp_list_left` and `sigma_comp_list` (NecklaceSigma.Comp)
into the sorted swap — `blockInterchange_comp_eq_bssSortedSwap`. Together: `bss_castConj_unitEndSymmetry_sortedSwap`.
Instances: `…Compat.BlockSwapSort` (left), `…CompatRight.BlockSwapSort` (right).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedVariables false

noncomputable section

/-! ### The sorted swap of two chains -/

/-- One event `q` sorted past the chain `S`: the right-hand side of `sigma_comp_list` — the letters `Σ_{q,sᵢ}` (`sigmaChain`, last factor
first) between the tensorators `Chain.tlIso` of the whiskered chain. -/
def bssSortedPass {X X' : B} (q : X ⟶ X') {Y Z : B} (S : Chain Y Z) :
    (𝟙 X ⊗ₘ S.comp) ≫ (q ⊗ₘ 𝟙 Z) ≅ (q ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ S.comp) :=
  whiskerRightIso (S.tlIso X).symm (q ⊗ₘ 𝟙 Z) ≪≫ sigmaChain q S ≪≫ whiskerLeftIso (q ⊗ₘ 𝟙 Y) (S.tlIso X')

theorem blockInterchange_eq_bssSortedPass {X X' : B} (q : X ⟶ X') {Y Z : B} (S : Chain Y Z) :
    blockInterchange q S.comp = bssSortedPass q S :=
  sigma_comp_list q S

/-- The chain `Q` sorted past the chain `S`, event by event, first first: `sigmaChainL` with every letter `Σ_{qⱼ, S.comp}` expanded into
`bssSortedPass qⱼ S`. -/
def bssSortedSwap {Y Y' : B} (S : Chain Y Y') : {X X'' : B} → (Q : Chain X X'') →
    ((𝟙 X ⊗ₘ S.comp) ≫ (Q.tr Y').comp ≅ (Q.tr Y).comp ≫ (𝟙 X'' ⊗ₘ S.comp))
  | _, _, .single q => bssSortedPass q S
  | _, _, .cons q Q => compNat (bssSortedPass q S) (bssSortedSwap S Q)

theorem bssSortedSwap_eq_sigmaChainL {Y Y' : B} (S : Chain Y Y') : {X X'' : B} → (Q : Chain X X'') →
    bssSortedSwap S Q = sigmaChainL S.comp Q
  | _, _, .single q => (blockInterchange_eq_bssSortedPass q S).symm
  | _, _, .cons q Q => by
      show compNat (bssSortedPass q S) (bssSortedSwap S Q) = compNat (blockInterchange q S.comp) (sigmaChainL S.comp Q)
      rw [bssSortedSwap_eq_sigmaChainL S Q, blockInterchange_eq_bssSortedPass]

/-- **The interchanger of two composite blocks is their sorted swap** between the tensorators of the chain on the strand. -/
theorem blockInterchange_comp_eq_bssSortedSwap {Y Y' : B} (S : Chain Y Y') {X X'' : B} (Q : Chain X X'') :
    blockInterchange Q.comp S.comp =
      whiskerLeftIso (𝟙 X ⊗ₘ S.comp) (Q.trIso Y').symm ≪≫ bssSortedSwap S Q ≪≫
        whiskerRightIso (Q.trIso Y) (𝟙 X'' ⊗ₘ S.comp) := by
  rw [sigma_comp_list_left, bssSortedSwap_eq_sigmaChainL]

/-- The tensorators of a chain on a strand are casts (iterated `tensorRightComp`). -/
theorem bss_isCast_trIso (W : B) : {X Y : B} → (c : Chain X Y) → IsCastIso (c.trIso W)
  | _, _, .single _ => IsCastIso.refl _
  | _, _, .cons g c => IsCastIso.trans (IsCastIso.whiskerLeftIso _ (bss_isCast_trIso W c)) (isCast_tensorRightComp g c.comp W)

/-- The tensorators of a chain under a strand are casts (iterated `tensorLeftComp`). -/
theorem bss_isCast_tlIso (W : B) : {X Y : B} → (c : Chain X Y) → IsCastIso (c.tlIso W)
  | _, _, .single _ => IsCastIso.refl _
  | _, _, .cons g c => IsCastIso.trans (IsCastIso.whiskerLeftIso _ (bss_isCast_tlIso W c)) (isCast_tensorLeftComp W g c.comp)

/-! ### The symmetry of `B(I, I)` as a cast-conjugate of the interchanger -/

/-- `γ_{X,Y} = ω'_{X,Y} ; ω_{Y,X}⁻¹`: the other factorization of the symmetry through the stackings (`unitEndSymmetry_eq_stack_comp_stack'_inv` at
`(Y, X)`, inverted by the symmetry law). -/
theorem bss_unitEndSymmetry_eq_stack'_comp_stack_inv (X Y : unitObj B ⟶ unitObj B) :
    unitEndSymmetry X Y = (unitEndStackIso' X Y).hom ≫ (unitEndStackIso Y X).inv := by
  have h := unitEndSymmetry_symmetry Y X
  rw [unitEndSymmetry_eq_stack_comp_stack'_inv Y X] at h
  rw [← cancel_epi (unitEndStack Y X ≫ (unitEndStackIso' X Y).inv), h]
  simp only [unitEndStack, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

theorem bss_isCast_unitEndTheta : IsCastIso (unitEndTheta (B := B)) := by
  unfold unitEndTheta
  kit_closure

theorem bss_isCast_unitEndMulLambda (X : unitObj B ⟶ unitObj B) : IsCastIso (unitEndMulLambda X) := by
  unfold unitEndMulLambda
  kit_closure

theorem bss_isCast_unitEndMulRho (X : unitObj B ⟶ unitObj B) : IsCastIso (unitEndMulRho X) := by
  unfold unitEndMulRho
  kit_closure

/-- Steps [1]–[4] of `φ_2` are casts (associators, `θ`, a left unitor). -/
theorem bss_isCast_unitEndMulTensorPre (M M' : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B) :
    IsCast (unitEndMulTensorPre M M') := by
  unfold unitEndMulTensorPre unitEndTheta
  kit_closure

/-- **The stacking `ω_{Y,X} : Y ⊙ X ≅ φ(Y, X)` with the first block on top is a cast**: its tensorator `χ_{(Y,U),(U,X)}` is cubical
(`isCast_tensor_mapComp_cubical_snd`), the rest unitors, `θ` and associators. -/
theorem bss_isCast_unitEndStackIso (Y X : unitObj B ⟶ unitObj B) : IsCastIso (unitEndStackIso Y X) := by
  unfold unitEndStackIso
  refine IsCastIso.trans (IsCastIso.whiskerRightIso (bss_isCast_unitEndMulRho Y).symm _)
    (IsCastIso.trans (IsCastIso.whiskerLeftIso _ (bss_isCast_unitEndMulLambda X).symm) (IsCastIso.trans ?_ ?_))
  · show IsCast (unitEndMulTensor Y (𝟙 (unitObj B)) (𝟙 (unitObj B)) X).hom
    rw [unitEndMulTensor_hom_eq]
    exact IsCast.comp (bss_isCast_unitEndMulTensorPre _ _)
      (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_tensor_mapComp_cubical_snd Y (𝟙 _) X).inv _))
  · exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerRightIso
      (IsCastIso.tensor_map₂_prod (IsCastIso.rightUnitor _) (IsCastIso.leftUnitor _)) _)

/-- **The symmetry of `B(I, I)` is a cast-conjugate of the framed interchanger** `L^•_I ◁ (Σ_{Y,X} ▷ R_I)`, `Y` (the second block) on top:
inside `ω'_{X,Y}` the tensorator `χ⁻¹_{(U,X),(Y,U)}` is the core of `unitBlockMerge Y X`, and `ω_{Y,X}⁻¹` is a cast. -/
theorem bss_castConj_unitEndSymmetry (X Y : unitObj B ⟶ unitObj B) :
    CastConj (lunitInv (unitObj B) ◁ ((blockInterchange Y X).hom ▷ runit (unitObj B))) (unitEndSymmetry X Y) := by
  have hcore : CastConj (lunitInv (unitObj B) ◁
        ((((tensorFun B).mapComp (𝟙 (unitObj B) ×ₘ X) (Y ×ₘ 𝟙 (unitObj B))).inv) ▷ runit (unitObj B)))
      (lunitInv (unitObj B) ◁ ((blockInterchange Y X).hom ▷ runit (unitObj B))) := by
    simp only [blockInterchange, unitBlockMerge, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp,
      Bicategory.comp_whiskerRight, Category.assoc]
    refine CastConj.comp_right (CastConj.refl _) (IsCast.comp ?_ ?_)
    · exact IsCast.whiskerLeft _ (IsCast.whiskerRight
        (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor _) (IsCastIso.rightUnitor _)) _)
    · exact IsCast.whiskerLeft _ (IsCast.whiskerRight
        (isCast_blockUnitMerge_of _ _ (isCast_tensor_mapComp_cubical_snd _ _ _)).inv _)
  refine CastConj.of_both hcore ?_
  rw [bss_unitEndSymmetry_eq_stack'_comp_stack_inv]
  simp only [unitEndStackIso', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    unitEndMulTensor_hom_eq, Category.assoc]
  refine CastConj.comp_left (IsCast.whiskerRight (bss_isCast_unitEndMulLambda X).inv _)
    (CastConj.comp_left (IsCast.whiskerLeft _ (bss_isCast_unitEndMulRho Y).inv)
      (CastConj.comp_left (bss_isCast_unitEndMulTensorPre _ _)
        (CastConj.comp_right (CastConj.refl _) (IsCast.comp ?_ (bss_isCast_unitEndStackIso Y X).inv))))
  exact IsCast.whiskerLeft _ (IsCast.whiskerRight
    (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor _) (IsCastIso.rightUnitor _)) _)

/-- **(A): the symmetry `β_ S.comp Q.comp` of `B(I, I)` is a cast-conjugate of the framed sorted swap of the two chains.** The sorted swap
carries `Q`'s events one by one, first first, past all of `S`'s events, last first (the engine routes' order). -/
theorem bss_castConj_unitEndSymmetry_sortedSwap (S Q : Chain (unitObj B) (unitObj B)) :
    CastConj (lunitInv (unitObj B) ◁ ((bssSortedSwap S Q).hom ▷ runit (unitObj B))) (unitEndSymmetry S.comp Q.comp) := by
  refine CastConj.trans (bss_castConj_unitEndSymmetry S.comp Q.comp) ?_
  rw [blockInterchange_comp_eq_bssSortedSwap]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight]
  refine CastConj.comp_left ?_ (CastConj.comp_right (CastConj.refl _) ?_)
  · exact IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerLeft _ (bss_isCast_trIso _ Q).inv) _)
  · exact IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerRight (bss_isCast_trIso _ Q) _) _)

/-- The same with the braiding of `T` written as `β_`. -/
theorem bss_castConj_braiding_sortedSwap (S Q : Chain (unitObj B) (unitObj B)) :
    CastConj (lunitInv (unitObj B) ◁ ((bssSortedSwap S Q).hom ▷ runit (unitObj B))) (β_ S.comp Q.comp).hom :=
  bss_castConj_unitEndSymmetry_sortedSwap S Q

end

end MonoidalBicategory

end Cattrace
