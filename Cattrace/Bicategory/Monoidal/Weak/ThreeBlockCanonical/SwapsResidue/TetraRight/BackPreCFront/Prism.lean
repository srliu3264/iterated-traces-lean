import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorIdLeftComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.TensorChainLetters

/-!
# The right tetrahedron T2 of (Σ), junction J5 of the pre cells: the prism of `a_{A,Y,−}` (input (h3))

DAG node `lem_three_block_swaps_residue_tetra_right`, part `TetraRight/BackPreCFront/Prism` (G3 hand TT for G2, 2026-12-02; assembled by
`lean/.sandbox/G3/tetra_right_J5_TT/gen/gen_inputs.py` from `gen/*.lean`, `gen/gen_prism.py`, `gen/gen_inner.py`).
Input (h3) of the pasting `tetraRightBackPre_viaC_eq_viaFront_abs` (`BackPreCFront/Abs`): the 2-naturality of the associator
`a_{A,Y,−}` in its third 1-cell, at a 2-isomorphism `p : s ≫ t ≅ h ≫ m ≫ n` between composites (in T2:
`p = pentVar₂ Z X' X Y'`, `(A, Y) = (Y, Z')`), with its composition law and the unit constraints `tensorIdLeft`. An abstract
prism in a bare bicategory (`…_compLaw_inv`, `…_prism_abs`), the composition law and the naturality of the cell of `a` at
`(U_A, U_Y, −)` (`…_assocCell_comp`, `…_assocCell_natural`: from the landed `assocNat_id_id_comp`,
`tensorIdLeft_comp_tensorLeftComp_inv`, `assocNat_natural₃_weak`, `tensorIdLeft_natural_weak`), and the prism on generic letters
(`…_prism_letters`). No pentagon identity, no braiding. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111); Stay, the associator as a pseudonatural equivalence.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Abs

/-- **The inverse of a pasted composition law** (a bare bicategory): if the cell `gfg` of a composite is the pasting
`x⁻¹ ; f ◁ gg ; gf ▷ l ; a ◁ y` of the cells of its two letters between two merging cells `x`, `y`, then its inverse is the pasting of the
inverses in the reverse order. (The chain as one isomorphism; the inverse of a `≪⊗≫`-chain is the reversed chain: coherence.) -/
theorem tetraRightBackPre_viaC_compLaw_inv {C : Type u} [Bicategory.{w, v} C] {O₁ O₂ O₃ O₄ O₅ O₆ : C} {a0 : O₁ ⟶ O₂} {a1 : O₃ ⟶ O₄} {a2 : O₅ ⟶ O₆}
    {ff : O₁ ⟶ O₃} {fg : O₃ ⟶ O₅} {ffg : O₁ ⟶ O₅} {lf : O₂ ⟶ O₄} {lg : O₄ ⟶ O₆} {lfg : O₂ ⟶ O₆} {gf : ff ≫ a1 ≅ a0 ≫ lf}
    {gg : fg ≫ a2 ≅ a1 ≫ lg} {gfg : ffg ≫ a2 ≅ a0 ≫ lfg} {x : ff ≫ fg ≅ ffg} {y : lf ≫ lg ≅ lfg}
    (hc : gfg.hom = 𝟙 _ ⊗≫ x.inv ▷ a2 ⊗≫ ff ◁ gg.hom ⊗≫ gf.hom ▷ lg ⊗≫ a0 ◁ y.hom ⊗≫ 𝟙 _) :
    gfg.inv = 𝟙 _ ⊗≫ a0 ◁ y.inv ⊗≫ gf.inv ▷ lg ⊗≫ ff ◁ gg.inv ⊗≫ x.hom ▷ a2 ⊗≫ 𝟙 _ := by
  have e : gfg = (Iso.refl _ ≪⊗≫ whiskerRightIso x.symm a2 ≪⊗≫ whiskerLeftIso ff gg ≪⊗≫ whiskerRightIso gf lg ≪⊗≫
      whiskerLeftIso a0 y ≪⊗≫ Iso.refl _) := by
    ext
    rw [hc]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [e]
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **The prism of a pseudonatural family, in inverse cells** (a bare bicategory; abstract letters). Letters `f·` and `l·`: the images of
`s, t, h, m, n` and of the merged words `s ≫ t`, `m ≫ n`, `h ≫ m ≫ n` under two functors; `a0`, `aR`, `aS`, `aQ`, `aT` the components of
the family; `g·` its naturality cells (`f· ≫ a ≅ a ≫ l·`); `x·F`, `x·L` the merging cells; `pF`, `pL` a 2-isomorphism
`p : s ≫ t ≅ h ≫ m ≫ n` under the two functors. From the three composition laws (`hst`, `hmn`, `hhmn`) and the naturality at `p`
(`nat`): `p⁻¹` under the second functor followed by the inverse cells at `s`, `t` is the inverse cells at `h`, `m`, `n` followed by
`p⁻¹` under the first functor.

Proof. Compose both sides with the merging cell `xstF`; the laws inverted (`tetraRightBackPre_viaC_compLaw_inv`), the naturality inverted, one
exchange (`whisker_exchange`: the inverse cell at `h` against the merging cell `xmnL`), three inverse pairs. -/
theorem tetraRightBackPre_viaC_prism_abs {C : Type u} [Bicategory.{w, v} C] {O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ O₉ O₁₀ : C}
    {a0 : O₁ ⟶ O₂} {ls : O₂ ⟶ O₃} {lt : O₃ ⟶ O₄} {lh : O₂ ⟶ O₅} {lm : O₅ ⟶ O₆} {ln : O₆ ⟶ O₄} {fs : O₁ ⟶ O₇} {ft : O₇ ⟶ O₈} {fh : O₁ ⟶ O₉} {fm : O₉ ⟶ O₁₀} {fn : O₁₀ ⟶ O₈} {aR : O₇ ⟶ O₃} {aS : O₈ ⟶ O₄} {aQ : O₉ ⟶ O₅} {aT : O₁₀ ⟶ O₆} {fst : O₁ ⟶ O₈} {fmn : O₉ ⟶ O₈} {fhmn : O₁ ⟶ O₈} {lst : O₂ ⟶ O₄} {lmn : O₅ ⟶ O₄} {lhmn : O₂ ⟶ O₄}
    {gs : fs ≫ aR ≅ a0 ≫ ls} {gt : ft ≫ aS ≅ aR ≫ lt} {gh : fh ≫ aQ ≅ a0 ≫ lh} {gm : fm ≫ aT ≅ aQ ≫ lm} {gn : fn ≫ aS ≅ aT ≫ ln} {gst : fst ≫ aS ≅ a0 ≫ lst} {gmn : fmn ≫ aS ≅ aQ ≫ lmn} {ghmn : fhmn ≫ aS ≅ a0 ≫ lhmn} {xstF : fs ≫ ft ≅ fst} {xmnF : fm ≫ fn ≅ fmn} {xhF : fh ≫ fmn ≅ fhmn} {xstL : ls ≫ lt ≅ lst} {xmnL : lm ≫ ln ≅ lmn} {xhL : lh ≫ lmn ≅ lhmn} {pF : fst ≅ fhmn} {pL : lst ≅ lhmn}
    (hst : gst.hom = 𝟙 _ ⊗≫ xstF.inv ▷ aS ⊗≫ fs ◁ gt.hom ⊗≫ gs.hom ▷ lt ⊗≫ a0 ◁ xstL.hom ⊗≫ 𝟙 _)
    (hmn : gmn.hom = 𝟙 _ ⊗≫ xmnF.inv ▷ aS ⊗≫ fm ◁ gn.hom ⊗≫ gm.hom ▷ ln ⊗≫ aQ ◁ xmnL.hom ⊗≫ 𝟙 _)
    (hhmn : ghmn.hom = 𝟙 _ ⊗≫ xhF.inv ▷ aS ⊗≫ fh ◁ gmn.hom ⊗≫ gh.hom ▷ lmn ⊗≫ a0 ◁ xhL.hom ⊗≫ 𝟙 _)
    (nat : pF.hom ▷ aS ≫ ghmn.hom = gst.hom ≫ a0 ◁ pL.hom) :
    (𝟙 _ ⊗≫ a0 ◁ (lh ◁ xmnL.hom ≫ xhL.hom ≫ pL.inv ≫ xstL.inv) ⊗≫ gs.inv ▷ lt ⊗≫ fs ◁ gt.inv ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fs ≫ ft ≫ aS) =
      (𝟙 _ ⊗≫ gh.inv ▷ (lm ≫ ln) ⊗≫ fh ◁ gm.inv ▷ ln ⊗≫ (fh ≫ fm) ◁ gn.inv ⊗≫ (fh ◁ xmnF.hom ≫ xhF.hom ≫ pF.inv ≫ xstF.inv) ▷ aS ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fs ≫ ft ≫ aS) := by
  have hst := tetraRightBackPre_viaC_compLaw_inv hst
  have hmn := tetraRightBackPre_viaC_compLaw_inv hmn
  have hhmn := tetraRightBackPre_viaC_compLaw_inv hhmn
  have nat' : a0 ◁ pL.inv ≫ gst.inv = ghmn.inv ≫ pF.inv ▷ aS :=
    (congrArg Iso.inv (Iso.ext nat : whiskerRightIso pF aS ≪≫ ghmn = gst ≪≫ whiskerLeftIso a0 pL)).symm
  rw [← cancel_mono ((α_ fs ft aS).inv ≫ xstF.hom ▷ aS)]
  calc (𝟙 _ ⊗≫ a0 ◁ (lh ◁ xmnL.hom ≫ xhL.hom ≫ pL.inv ≫ xstL.inv) ⊗≫ gs.inv ▷ lt ⊗≫ fs ◁ gt.inv ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fs ≫ ft ≫ aS) ≫ ((α_ fs ft aS).inv ≫ xstF.hom ▷ aS)
      = (𝟙 _ ⊗≫ a0 ◁ (lh ◁ xmnL.hom ≫ xhL.hom) ⊗≫ (a0 ◁ pL.inv ≫ (𝟙 _ ⊗≫ a0 ◁ xstL.inv ⊗≫ gs.inv ▷ lt ⊗≫ fs ◁ gt.inv ⊗≫ xstF.hom ▷ aS ⊗≫ 𝟙 _ : a0 ≫ lst ⟶ fst ≫ aS)) ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fst ≫ aS) := by bicategory
    _ = (𝟙 _ ⊗≫ a0 ◁ (lh ◁ xmnL.hom ≫ xhL.hom) ⊗≫ (a0 ◁ pL.inv ≫ gst.inv) ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fst ≫ aS) := by rw [← hst]
    _ = (𝟙 _ ⊗≫ a0 ◁ (lh ◁ xmnL.hom ≫ xhL.hom) ⊗≫ (ghmn.inv ≫ pF.inv ▷ aS) ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fst ≫ aS) := by rw [nat']
    _ = (𝟙 _ ⊗≫ a0 ◁ (lh ◁ xmnL.hom ≫ xhL.hom) ⊗≫ ((𝟙 _ ⊗≫ a0 ◁ xhL.inv ⊗≫ gh.inv ▷ lmn ⊗≫ fh ◁ gmn.inv ⊗≫ xhF.hom ▷ aS ⊗≫ 𝟙 _ : a0 ≫ lhmn ⟶ fhmn ≫ aS) ≫ pF.inv ▷ aS) ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fst ≫ aS) := by rw [hhmn]
    _ = (𝟙 _ ⊗≫ (a0 ≫ lh) ◁ xmnL.hom ⊗≫ a0 ◁ (xhL.hom ≫ xhL.inv) ⊗≫ gh.inv ▷ lmn ⊗≫ fh ◁ gmn.inv ⊗≫ (xhF.hom ≫ pF.inv) ▷ aS ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fst ≫ aS) := by bicategory
    _ = (𝟙 _ ⊗≫ ((a0 ≫ lh) ◁ xmnL.hom ≫ gh.inv ▷ lmn) ⊗≫ fh ◁ gmn.inv ⊗≫ (xhF.hom ≫ pF.inv) ▷ aS ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fst ≫ aS) := by rw [Iso.hom_inv_id]; bicategory
    _ = (𝟙 _ ⊗≫ (gh.inv ▷ (lm ≫ ln) ≫ (fh ≫ aQ) ◁ xmnL.hom) ⊗≫ fh ◁ gmn.inv ⊗≫ (xhF.hom ≫ pF.inv) ▷ aS ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fst ≫ aS) := by rw [whisker_exchange]
    _ = (𝟙 _ ⊗≫ (gh.inv ▷ (lm ≫ ln) ≫ (fh ≫ aQ) ◁ xmnL.hom) ⊗≫ fh ◁ (𝟙 _ ⊗≫ aQ ◁ xmnL.inv ⊗≫ gm.inv ▷ ln ⊗≫ fm ◁ gn.inv ⊗≫ xmnF.hom ▷ aS ⊗≫ 𝟙 _ : aQ ≫ lmn ⟶ fmn ≫ aS) ⊗≫ (xhF.hom ≫ pF.inv) ▷ aS ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fst ≫ aS) := by rw [hmn]
    _ = (𝟙 _ ⊗≫ gh.inv ▷ (lm ≫ ln) ⊗≫ (fh ≫ aQ) ◁ (xmnL.hom ≫ xmnL.inv) ⊗≫ fh ◁ gm.inv ▷ ln ⊗≫ (fh ≫ fm) ◁ gn.inv ⊗≫ (fh ◁ xmnF.hom ≫ xhF.hom ≫ pF.inv) ▷ aS ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fst ≫ aS) := by bicategory
    _ = (𝟙 _ ⊗≫ gh.inv ▷ (lm ≫ ln) ⊗≫ fh ◁ gm.inv ▷ ln ⊗≫ (fh ≫ fm) ◁ gn.inv ⊗≫ (fh ◁ xmnF.hom ≫ xhF.hom ≫ pF.inv ≫ (xstF.inv ≫ xstF.hom)) ▷ aS ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fst ≫ aS) := by rw [Iso.hom_inv_id, Iso.inv_hom_id]; bicategory
    _ = (𝟙 _ ⊗≫ gh.inv ▷ (lm ≫ ln) ⊗≫ fh ◁ gm.inv ▷ ln ⊗≫ (fh ≫ fm) ◁ gn.inv ⊗≫ (fh ◁ xmnF.hom ≫ xhF.hom ≫ pF.inv ≫ xstF.inv) ▷ aS ⊗≫ 𝟙 _ : a0 ≫ lh ≫ lm ≫ ln ⟶ fs ≫ ft ≫ aS) ≫ ((α_ fs ft aS).inv ≫ xstF.hom ▷ aS) := by bicategory

end Abs

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The cell of `a` at `(U_A, U_Y, f ≫ g)` with its unit constraint is the pasting of the cells at `f` and at `g`** (the composition
law of the pseudonatural `a_{A,Y,−}`, with `tensorIdLeft`): between the tensorator of `U_{A⊗Y} ⊗ −` and the tensorators of
`U_A ⊗ (U_Y ⊗ −)`. From the landed `assocNat_id_id_comp` (`AssocSlotComp2`) and `tensorIdLeft_comp_tensorLeftComp_inv`
(`TensorIdLeftComp`), one exchange. The `a`-twin of the landed `assocInvNat_tensorIdLeft_comp`, in pasted form. -/
theorem tetraRightBackPre_viaC_assocCell_comp (A Y : B) {Z₀ Z₁ Z₂ : B} (f : Z₀ ⟶ Z₁) (g : Z₁ ⟶ Z₂) :
    (whiskerRightIso (tensorIdLeft A Y (f ≫ g)).symm (assoc A Y Z₂) ≪≫ assocNat (𝟙 A) (𝟙 Y) (f ≫ g)).hom =
      𝟙 _ ⊗≫ (tensorLeftComp (A ⊗ Y) f g).inv ▷ assoc A Y Z₂ ⊗≫
        (𝟙 (A ⊗ Y) ⊗ₘ f) ◁ (whiskerRightIso (tensorIdLeft A Y g).symm (assoc A Y Z₂) ≪≫ assocNat (𝟙 A) (𝟙 Y) g).hom ⊗≫
        (whiskerRightIso (tensorIdLeft A Y f).symm (assoc A Y Z₁) ≪≫ assocNat (𝟙 A) (𝟙 Y) f).hom ▷ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ g)) ⊗≫
        assoc A Y Z₀ ◁ (tensorLeftComp A (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g) ≪≫ tensorLeftIso₁₁ A (tensorLeftComp Y f g)).hom ⊗≫ 𝟙 _ := by
  have hS := congrArg (fun x => x ▷ assoc A Y Z₂) (tensorIdLeft_comp_tensorLeftComp_inv A Y f g)
  simp only [comp_whiskerRight] at hS
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, tensorLeftIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  rw [assocNat_id_id_comp]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hS]
  calc _ = 𝟙 _ ⊗≫ (tensorLeftComp (A ⊗ Y) f g).inv ▷ assoc A Y Z₂ ⊗≫
          ((tensorIdLeft A Y f).inv ▷ ((𝟙 (A ⊗ Y) ⊗ₘ g) ≫ assoc A Y Z₂) ≫
            ((𝟙 A ⊗ₘ 𝟙 Y) ⊗ₘ f) ◁ ((tensorIdLeft A Y g).inv ▷ assoc A Y Z₂ ≫ (assocNat (𝟙 A) (𝟙 Y) g).hom)) ⊗≫
          (assocNat (𝟙 A) (𝟙 Y) f).hom ▷ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ g)) ⊗≫
          assoc A Y Z₀ ◁ ((tensorLeftComp A (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f g).hom)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp (A ⊗ Y) f g).inv ▷ assoc A Y Z₂ ⊗≫
          ((𝟙 (A ⊗ Y) ⊗ₘ f) ◁ ((tensorIdLeft A Y g).inv ▷ assoc A Y Z₂ ≫ (assocNat (𝟙 A) (𝟙 Y) g).hom) ≫
            (tensorIdLeft A Y f).inv ▷ (assoc A Y Z₁ ≫ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ g)))) ⊗≫
          (assocNat (𝟙 A) (𝟙 Y) f).hom ▷ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ g)) ⊗≫
          assoc A Y Z₀ ◁ ((tensorLeftComp A (𝟙 Y ⊗ₘ f) (𝟙 Y ⊗ₘ g)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorLeftComp Y f g).hom)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- **The cell of `a` at `(U_A, U_Y, −)` with its unit constraint is natural in the third 1-cell**: for a 2-isomorphism `θ : f ≅ f'`,
`U_{A⊗Y} ⊗ θ` followed by the cell at `f'` is the cell at `f` followed by `U_A ⊗ (U_Y ⊗ θ)`. From the landed `assocNat_natural₃_weak`
and `tensorIdLeft_natural_weak` (`KappaMirrorGenericCellsNatural`). -/
theorem tetraRightBackPre_viaC_assocCell_natural (A Y : B) {C₁ C₂ : B} {f f' : C₁ ⟶ C₂} (θ : f ≅ f') :
    (tensorLeftIso₁₁ (A ⊗ Y) θ).hom ▷ assoc A Y C₂ ≫
        (whiskerRightIso (tensorIdLeft A Y f').symm (assoc A Y C₂) ≪≫ assocNat (𝟙 A) (𝟙 Y) f').hom =
      (whiskerRightIso (tensorIdLeft A Y f).symm (assoc A Y C₂) ≪≫ assocNat (𝟙 A) (𝟙 Y) f).hom ≫
        assoc A Y C₁ ◁ (tensorLeftIso₁₁ A (tensorLeftIso₁₁ Y θ)).hom := by
  have h1 := assocNat_natural₃_weak (𝟙 A) (𝟙 Y) θ.hom
  have h2 := tensorIdLeft_natural_weak A Y θ.hom
  have h2' : (tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ Y)) ×ₘ θ.hom) ≫ (tensorIdLeft A Y f').inv =
      (tensorIdLeft A Y f).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A ⊗ₘ 𝟙 Y) ×ₘ θ.hom) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, tensorLeftIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  rw [← Category.assoc, ← comp_whiskerRight, h2', comp_whiskerRight, Category.assoc, h1]

/-- **The prism of `a_{A,Y,−}` at a 2-isomorphism `p : s ≫ t ≅ h ≫ m ≫ n`, in inverse cells** (DAG node
`lem_three_block_swaps_residue_tetra_right`, junction J5, input (h3); generic letters). `p⁻¹` under `U_A ⊗ (U_Y ⊗ −)` between the
tensorators of both levels, followed by the inverse cells of `a` at `(U_A, U_Y, s)` and `(U_A, U_Y, t)` (each with its unit
constraint `tensorIdLeft`), is the inverse cells at `h`, `m`, `n` followed by `p⁻¹` under `U_{A⊗Y} ⊗ −` between tensorators.

Proof. The abstract prism `tetraRightBackPre_viaC_prism_abs` at the composition laws `tetraRightBackPre_viaC_assocCell_comp` (at `(s, t)`, `(m, n)`,
`(h, m ≫ n)`) and the naturality `tetraRightBackPre_viaC_assocCell_natural` at `p`; the two pentagons between tensorators are the ones of the abstract
statement (`tensorLeftComp₃` is two tensorators; `tensorLeftIso₁₁_trans`, `tensorLeftIso₁₁_whiskerLeftIso` of `TensorChainLetters`). -/
theorem tetraRightBackPre_viaC_prism_letters (A Y : B) {P Q T S R : B} {s : P ⟶ R} {t : R ⟶ S} {h : P ⟶ Q} {m : Q ⟶ T} {n : T ⟶ S}
    (p : s ≫ t ≅ h ≫ m ≫ n) :
    (𝟙 _ ⊗≫ assoc A Y P ◁ (tensorLeftComp A (𝟙 Y ⊗ₘ s) (𝟙 Y ⊗ₘ t) ≪≫
            tensorLeftIso₁₁ A (tensorLeftComp Y s t ≪≫ tensorLeftIso₁₁ Y p ≪≫ (tensorLeftComp₃ Y h m n).symm) ≪≫
            (tensorLeftComp₃ A (𝟙 Y ⊗ₘ h) (𝟙 Y ⊗ₘ m) (𝟙 Y ⊗ₘ n)).symm).inv ⊗≫
        ((assocNat (𝟙 A) (𝟙 Y) s).symm.hom ≫ (tensorIdLeft A Y s).hom ▷ assoc A Y R) ▷ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ t)) ⊗≫
        (𝟙 (A ⊗ Y) ⊗ₘ s) ◁ ((assocNat (𝟙 A) (𝟙 Y) t).symm.hom ≫ (tensorIdLeft A Y t).hom ▷ assoc A Y S) ⊗≫ 𝟙 _ :
        assoc A Y P ≫ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ h)) ≫ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ m)) ≫ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ n)) ⟶
          (𝟙 (A ⊗ Y) ⊗ₘ s) ≫ (𝟙 (A ⊗ Y) ⊗ₘ t) ≫ assoc A Y S) =
      𝟙 _ ⊗≫ ((assocNat (𝟙 A) (𝟙 Y) h).inv ≫ (tensorIdLeft A Y h).symm.inv ▷ assoc A Y Q) ▷
          ((𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ m)) ≫ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ n))) ⊗≫
        (𝟙 (A ⊗ Y) ⊗ₘ h) ◁ ((assocNat (𝟙 A) (𝟙 Y) m).symm.hom ≫ (tensorIdLeft A Y m).hom ▷ assoc A Y T) ▷ (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ n)) ⊗≫
        ((𝟙 (A ⊗ Y) ⊗ₘ h) ≫ (𝟙 (A ⊗ Y) ⊗ₘ m)) ◁ ((assocNat (𝟙 A) (𝟙 Y) n).symm.hom ≫ (tensorIdLeft A Y n).hom ▷ assoc A Y S) ⊗≫
        (tensorLeftComp (A ⊗ Y) s t ≪≫ tensorLeftIso₁₁ (A ⊗ Y) p ≪≫ (tensorLeftComp₃ (A ⊗ Y) h m n).symm).inv ▷ assoc A Y S ⊗≫
        𝟙 _ := by
  have key := tetraRightBackPre_viaC_prism_abs (pF := tensorLeftIso₁₁ (A ⊗ Y) p) (pL := tensorLeftIso₁₁ A (tensorLeftIso₁₁ Y p))
    (tetraRightBackPre_viaC_assocCell_comp A Y s t) (tetraRightBackPre_viaC_assocCell_comp A Y m n) (tetraRightBackPre_viaC_assocCell_comp A Y h (m ≫ n))
    (tetraRightBackPre_viaC_assocCell_natural A Y p)
  have hPF : (tensorLeftComp (A ⊗ Y) s t ≪≫ tensorLeftIso₁₁ (A ⊗ Y) p ≪≫ (tensorLeftComp₃ (A ⊗ Y) h m n).symm).inv =
      (𝟙 (A ⊗ Y) ⊗ₘ h) ◁ (tensorLeftComp (A ⊗ Y) m n).hom ≫ (tensorLeftComp (A ⊗ Y) h (m ≫ n)).hom ≫
        (tensorLeftIso₁₁ (A ⊗ Y) p).inv ≫ (tensorLeftComp (A ⊗ Y) s t).inv := by
    simp only [tensorLeftComp₃, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  have hPL : (tensorLeftComp A (𝟙 Y ⊗ₘ s) (𝟙 Y ⊗ₘ t) ≪≫
        tensorLeftIso₁₁ A (tensorLeftComp Y s t ≪≫ tensorLeftIso₁₁ Y p ≪≫ (tensorLeftComp₃ Y h m n).symm) ≪≫
        (tensorLeftComp₃ A (𝟙 Y ⊗ₘ h) (𝟙 Y ⊗ₘ m) (𝟙 Y ⊗ₘ n)).symm).inv =
      (𝟙 A ⊗ₘ (𝟙 Y ⊗ₘ h)) ◁ (tensorLeftComp A (𝟙 Y ⊗ₘ m) (𝟙 Y ⊗ₘ n) ≪≫ tensorLeftIso₁₁ A (tensorLeftComp Y m n)).hom ≫
        (tensorLeftComp A (𝟙 Y ⊗ₘ h) (𝟙 Y ⊗ₘ (m ≫ n)) ≪≫ tensorLeftIso₁₁ A (tensorLeftComp Y h (m ≫ n))).hom ≫
        (tensorLeftIso₁₁ A (tensorLeftIso₁₁ Y p)).inv ≫
        (tensorLeftComp A (𝟙 Y ⊗ₘ s) (𝟙 Y ⊗ₘ t) ≪≫ tensorLeftIso₁₁ A (tensorLeftComp Y s t)).inv := by
    simp only [tensorLeftComp₃, tensorLeftIso₁₁_trans, tensorLeftIso₁₁_symm, tensorLeftIso₁₁_whiskerLeftIso, Iso.trans_inv,
      Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp, Iso.hom_inv_id_assoc]
  rw [hPF, hPL]
  simpa only [Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, Iso.symm_hom] using key

end Cattrace.BraidedMonoidalBicategory
