import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickYangBaxterTransport
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.TensorChainHexR
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi
import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Pasting

/-!
# Step 3 of the slide core, letter by letter: `zbThetaSnk S S' R ⊗ U_{R'}` is `Ξ⁻¹_{R,S,S'} ⊗ U_{R'}` with two cells before it and four behind

One theorem, proved, no `sorry` (proved by SHEAF G3 hand KT for G4, 2026-12-02; the text is generated, by the script
`lean/.sandbox/G3/g4_itemF_EZ_KT/gen/gen_ez.py`):

`zbThetaSnkRightSplit (R R' S S' : B) : ZbThetaSnkRightSplit R R' S S'`, that is,
`slideCoreStep₃ R R' S S' = zbRightPre R R' S S' ≪≫ jHeadBottomXi R R' S S' ≪≫ zbRightPost R R' S S'`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.Bricks`,
with the cells `zbRightPre`, `jHeadBottomXi`, `zbRightPost` and the frame `jHeadBottomPre`); all four 0-cells are free.

**The letters (E-Z) and (Z3).** They are the names that the statement module gives its two propositions, and the declaration docstring
and the comments of the proof use them: (E-Z) is `ZbThetaSnkRightSplit`, "the letterwise form of step 3" of the slide core — the
proposition proved here; (Z3) is `ZbThetaSnkEqXi`, the proposition that `zbThetaSnk` is `Ξ⁻¹` between an inverted counit of the
associator in front and, behind, one opened hexagon, an inverted unit and a counit of the associator — proved as `zbThetaSnkEqXi`, the
fact this proof starts from. The comments (E0), (E1), (E2), (E3) of the proof mark its four layers, below.

## In words

`b` is the braiding, `a`, `a•` the associator and its adjoint inverse, `U_X` the identity 1-cell of `X`, `U = U_{R'}`, `V = S ⊗ S'`;
`Λ_{R,S,S'} = b_{S,S'⊗R} ⊙ a_{S',R,S} ⊙ b_{S',R⊗S}` (`threeBlockSrc R S S'`), `Ρ_{R,S,S'} = a•_{S,S',R} ⊙ b_{V,R} ⊙ a•_{R,S,S'}` (`threeBlockTgt R S S'`) and
`Ξ_{R,S,S'} : Λ ≅ Ρ` (`threeBlockXiIso R S S'`) are those of `Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`.

Step 3 of the slide core (`slideCoreStep₃`, `Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideCore`) is the 2-isomorphism
`zbThetaSnkRight S S' R R'` in the slide frame, `a_{R',S,S'⊗R} ⊙ b_{R',S⊗(S'⊗R)}` in front (`jHeadBottomPre`) and `slideRest` behind:
`zbThetaSnk S S' R ⊗ U` — `Cattrace.ZigzagBraided.zbThetaSnk` (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Snk`), a 2-isomorphism
`a•_{S,S',R} ⊙ b_{V,R} ≅ b_{S,S'⊗R} ⊙ (b_{S',R} ⊗ U_S) ⊙ a_{R,S',S} ⊙ (U_R ⊗ b_{S',S})` — between the tensorator that merges its two source
letters under `− ⊗ U` and the three inverse tensorators that split its four target letters. The theorem says that this is the composite of
seven cells on the letters `w ⊗ U`, in the same frame:

* `zbRightPre`: the counit of `a_{R,S,S'}` under the tensor, inverted (`whiskerRightEquivCounit (assocCounit R S S') R'`), inserts
  `(a•_{R,S,S'} ⊗ U) ⊙ (a_{R,S,S'} ⊗ U)`; the ternary tensorator `tensorRightComp₃` merges
  `(a•_{S,S',R} ⊗ U) ⊙ (b_{V,R} ⊗ U) ⊙ (a•_{R,S,S'} ⊗ U)` into `Ρ_{R,S,S'} ⊗ U`;
* `jHeadBottomXi`: the closed cell `Ξ⁻¹_{R,S,S'} ⊗ U` (`tensorRightIso₁₁ (threeBlockXiIso R S S').symm R'`), from `Ρ_{R,S,S'} ⊗ U` to `Λ_{R,S,S'} ⊗ U`;
* `zbRightPost`: the inverse ternary tensorator splits `Λ_{R,S,S'} ⊗ U` into `(b_{S,S'⊗R} ⊗ U) ⊙ (a_{S',R,S} ⊗ U) ⊙ (b_{S',R⊗S} ⊗ U)`;
  `hexRVar₁TensorRight S' R S R'` opens `b_{S',R⊗S} ⊗ U` into
  `(a•_{S',R,S} ⊗ U) ⊙ ((b_{S',R} ⊗ U_S) ⊗ U) ⊙ (a_{R,S',S} ⊗ U) ⊙ ((U_R ⊗ b_{S',S}) ⊗ U) ⊙ (a•_{R,S,S'} ⊗ U)`; the unit of `a_{S',R,S}` under
  the tensor, inverted (`whiskerRightEquivUnit (assocUnit S' R S) R'`), removes `(a_{S',R,S} ⊗ U) ⊙ (a•_{S',R,S} ⊗ U)`; the counit of
  `a_{R,S,S'}` under the tensor removes `(a•_{R,S,S'} ⊗ U) ⊙ (a_{R,S,S'} ⊗ U)`.

**The class.** The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which its statement module and `zbThetaSnkEqXi` are
typed. The proof uses nothing of the classes beyond the facts named below.

**Proof.** Four layers; the names in parentheses are those of the `have` lines and of the arguments of the text.

1. (E0) (`hθ`) `Cattrace.ZigzagBraided.zbThetaSnk S S' R` is an explicit composite of five 2-isomorphisms, `Y₁ ≪≫ … ≪≫ Y₅`: the chain of the theorem
   `zbThetaSnkEqXi S S' R` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkEqXi`; five cells: `assocCounit R S S'`
   inverted, `threeBlockXiIso R S S'` inverted, `hexRVar₁ S' R S`, `assocUnit S' R S` inverted, `assocCounit R S S'`) with right-nested
   words and every associator and unitor written. The two forms agree by coherence (`ext`, the tactic `bicategory`).
2. (E1) (`hG1`, …, `hG5`) Each `(trWhisk Y_k R').hom` is a chain of tensorators, unit constraints of the tensor and one cell under the tensor:
   the landed transport lemmas `trWhisk_trans_weak`, `trWhisk_symm_weak`, `trWhisk_whiskerLeftIso_weak`, `trWhisk_whiskerRightIso_weak`,
   `trWhisk_associator_weak`, `trWhisk_rightUnitor_weak`, `trWhisk_leftUnitor_weak`
   (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1`), used as rewriting rules, then `bicategory`.
3. (E2) (`key`) The pasting lemma `zbThetaSnkRightSplit_pasting`
   (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.ZbThetaSnkRightSplit.Pasting`; any bicategory, one letter per 1-cell and per cell) at
   these cells: the tensorators cancel in inverse pairs, and the tensorator of the two source letters, the five steps and the three
   inverse tensorators compose to the seven cells without their frame. Its other hypotheses: `nhex` is the landed
   `tensorRightIso₁₁_hexRVar₁ S' R S R'` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.TensorChainHexR`) with its two
   `tensorRightComp₃` unfolded; `nwεi`, `nwε`, `nwηi`, `nc3P`, `nc3Li` are the definitions `whiskerRightEquivCounit`,
   `whiskerRightEquivUnit`, `tensorRightComp₃` (`Cattrace.Bicategory.Monoidal.Struct`) unfolded, then `bicategory`.
4. (`hR`, `hZ`; (E3), the closing lines) `zbThetaSnkRight S S' R R'` is its definition (`rfl`), so its 2-cell is the left side of the
   pasting lemma; both sides of the theorem are then seven cells in one frame, the slide frame, equal by coherence (`ext`, the definitions
   unfolded, `bicategory`).

**Source.** The proposition is that of its statement module, above; no document states it. It is a formal consequence of `zbThetaSnkEqXi`
and of the pseudofunctor `− ⊗ U_{R'}` (tensorators, unit constraints, its values on 2-cells).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(E-Z), the letterwise form of step 3 of the slide core**: `ZbThetaSnkRightSplit R R' S S'`, i.e.
`slideCoreStep₃ R R' S S' = zbRightPre R R' S S' ≪≫ jHeadBottomXi R R' S S' ≪≫ zbRightPost R R' S S'`. From (Z3) at `(S, S', R)`
(`zbThetaSnkEqXi`), the landed transport lemmas of `− ⊗ U_{R'}` and the pasting lemma `zbThetaSnkRightSplit_pasting`; see the module
docstring. -/
theorem zbThetaSnkRightSplit (R R' S S' : B) : ZbThetaSnkRightSplit R R' S S' := by
  -- (E0) the explicit form of the (Z3) chain
  have hθ : Cattrace.ZigzagBraided.zbThetaSnk S S' R =
      (whiskerLeftIso (assocInv S S' R) ((ρ_ (braid (S ⊗ S') R)).symm ≪≫ whiskerLeftIso (braid (S ⊗ S') R) ((assocCounit R S S').symm))) ≪≫
        (whiskerLeftIso (assocInv S S' R) ((α_ (braid (S ⊗ S') R) (assocInv R S S') (assoc R S S')).symm) ≪≫
        (α_ (assocInv S S' R) (braid (S ⊗ S') R ≫ assocInv R S S') (assoc R S S')).symm ≪≫
        whiskerRightIso ((threeBlockXiIso R S S').symm) (assoc R S S') ≪≫
        α_ (braid S (S' ⊗ R)) (assoc S' R S ≫ braid S' (R ⊗ S)) (assoc R S S') ≪≫
        whiskerLeftIso (braid S (S' ⊗ R)) (α_ (assoc S' R S) (braid S' (R ⊗ S)) (assoc R S S'))) ≪≫
        (whiskerLeftIso (braid S (S' ⊗ R)) (whiskerLeftIso (assoc S' R S) (whiskerRightIso (hexRVar₁ S' R S) (assoc R S S') ≪≫
        α_ (assocInv S' R S) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') (assoc R S S') ≪≫
        whiskerLeftIso (assocInv S' R S) (α_ ((braid S' R ⊗ₘ 𝟙 S)) (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') (assoc R S S')) ≪≫
        whiskerLeftIso (assocInv S' R S) (whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 S)) (α_ (assoc R S' S) ((𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') (assoc R S S'))) ≪≫
        whiskerLeftIso (assocInv S' R S) (whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 S)) (whiskerLeftIso (assoc R S' S) (α_ ((𝟙 R ⊗ₘ braid S' S)) (assocInv R S S') (assoc R S S'))))))) ≪≫
        (whiskerLeftIso (braid S (S' ⊗ R)) ((α_ (assoc S' R S) (assocInv S' R S) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S')).symm ≪≫
        whiskerRightIso ((assocUnit S' R S).symm) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S') ≪≫
        λ_ ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S'))) ≪≫
        (whiskerLeftIso (braid S (S' ⊗ R)) (whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 S)) (whiskerLeftIso (assoc R S' S) (whiskerLeftIso ((𝟙 R ⊗ₘ braid S' S)) (assocCounit R S S') ≪≫
        ρ_ ((𝟙 R ⊗ₘ braid S' S)))))) := by
    refine (zbThetaSnkEqXi S S' R).trans ?_
    ext
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  -- the middle of step 3 is the transport of that chain between two tensorators (its definition)
  have hR : zbThetaSnkRight S S' R R' =
      tensorRightComp (assocInv S S' R) (braid (S ⊗ S') R) R' ≪≫ trWhisk (Cattrace.ZigzagBraided.zbThetaSnk S S' R) R' ≪≫
        (tensorRightComp (braid S (S' ⊗ R)) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S)) R').symm ≪≫
        whiskerLeftIso (braid S (S' ⊗ R) ⊗ₘ 𝟙 R')
          ((tensorRightComp (braid S' R ⊗ₘ 𝟙 S) (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S)) R').symm ≪≫
            whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') (tensorRightComp (assoc R S' S) (𝟙 R ⊗ₘ braid S' S) R').symm) :=
    rfl
  -- (E1), (E2) the pasting lemma at the instance
  have key := zbThetaSnkRightSplit_pasting
      (G1 := (trWhisk (whiskerLeftIso (assocInv S S' R) ((ρ_ (braid (S ⊗ S') R)).symm ≪≫ whiskerLeftIso (braid (S ⊗ S') R) ((assocCounit R S S').symm))) R').hom)
      (G2 := (trWhisk (whiskerLeftIso (assocInv S S' R) ((α_ (braid (S ⊗ S') R) (assocInv R S S') (assoc R S S')).symm) ≪≫
          (α_ (assocInv S S' R) (braid (S ⊗ S') R ≫ assocInv R S S') (assoc R S S')).symm ≪≫
          whiskerRightIso ((threeBlockXiIso R S S').symm) (assoc R S S') ≪≫
          α_ (braid S (S' ⊗ R)) (assoc S' R S ≫ braid S' (R ⊗ S)) (assoc R S S') ≪≫
          whiskerLeftIso (braid S (S' ⊗ R)) (α_ (assoc S' R S) (braid S' (R ⊗ S)) (assoc R S S'))) R').hom)
      (G3 := (trWhisk (whiskerLeftIso (braid S (S' ⊗ R)) (whiskerLeftIso (assoc S' R S) (whiskerRightIso (hexRVar₁ S' R S) (assoc R S S') ≪≫
          α_ (assocInv S' R S) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') (assoc R S S') ≪≫
          whiskerLeftIso (assocInv S' R S) (α_ ((braid S' R ⊗ₘ 𝟙 S)) (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') (assoc R S S')) ≪≫
          whiskerLeftIso (assocInv S' R S) (whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 S)) (α_ (assoc R S' S) ((𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') (assoc R S S'))) ≪≫
          whiskerLeftIso (assocInv S' R S) (whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 S)) (whiskerLeftIso (assoc R S' S) (α_ ((𝟙 R ⊗ₘ braid S' S)) (assocInv R S S') (assoc R S S'))))))) R').hom)
      (G4 := (trWhisk (whiskerLeftIso (braid S (S' ⊗ R)) ((α_ (assoc S' R S) (assocInv S' R S) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S')).symm ≪≫
          whiskerRightIso ((assocUnit S' R S).symm) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S') ≪≫
          λ_ ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S'))) R').hom)
      (G5 := (trWhisk (whiskerLeftIso (braid S (S' ⊗ R)) (whiskerLeftIso ((braid S' R ⊗ₘ 𝟙 S)) (whiskerLeftIso (assoc R S' S) (whiskerLeftIso ((𝟙 R ⊗ₘ braid S' S)) (assocCounit R S S') ≪≫
          ρ_ ((𝟙 R ⊗ₘ braid S' S)))))) R').hom)
      (t1 := tensorRightComp (assocInv S S' R) (braid (S ⊗ S') R) R')
      (t2 := tensorRightComp (braid (S ⊗ S') R) (𝟙 (R ⊗ (S ⊗ S'))) R')
      (m3 := (tensorFun B).mapId (R ⊗ (S ⊗ S'), R'))
      (Fε := trWhisk (assocCounit R S S') R')
      (t3 := tensorRightComp (braid (S ⊗ S') R) (assocInv R S S' ≫ assoc R S S') R')
      (t4 := tensorRightComp (assocInv S S' R) (braid (S ⊗ S') R ≫ assocInv R S S' ≫ assoc R S S') R')
      (t5 := tensorRightComp (braid (S ⊗ S') R ≫ assocInv R S S') (assoc R S S') R')
      (t6 := tensorRightComp (braid (S ⊗ S') R) (assocInv R S S') R')
      (t7 := tensorRightComp (assocInv R S S') (assoc R S S') R')
      (t8 := tensorRightComp (assocInv S S' R) ((braid (S ⊗ S') R ≫ assocInv R S S') ≫ assoc R S S') R')
      (t9 := tensorRightComp (assocInv S S' R ≫ braid (S ⊗ S') R ≫ assocInv R S S') (assoc R S S') R')
      (t10 := tensorRightComp (assocInv S S' R) (braid (S ⊗ S') R ≫ assocInv R S S') R')
      (FΞ := trWhisk ((threeBlockXiIso R S S').symm) R')
      (t11 := tensorRightComp (braid S (S' ⊗ R) ≫ assoc S' R S ≫ braid S' (R ⊗ S)) (assoc R S S') R')
      (t12 := tensorRightComp (braid S (S' ⊗ R)) (assoc S' R S ≫ braid S' (R ⊗ S)) R')
      (t13 := tensorRightComp (assoc S' R S ≫ braid S' (R ⊗ S)) (assoc R S S') R')
      (t14 := tensorRightComp (braid S (S' ⊗ R)) ((assoc S' R S ≫ braid S' (R ⊗ S)) ≫ assoc R S S') R')
      (t15 := tensorRightComp (assoc S' R S) (braid S' (R ⊗ S)) R')
      (t16 := tensorRightComp (braid S' (R ⊗ S)) (assoc R S S') R')
      (t17 := tensorRightComp (assoc S' R S) (braid S' (R ⊗ S) ≫ assoc R S S') R')
      (t18 := tensorRightComp (braid S (S' ⊗ R)) (assoc S' R S ≫ braid S' (R ⊗ S) ≫ assoc R S S') R')
      (Fh := trWhisk (hexRVar₁ S' R S) R')
      (t19 := tensorRightComp (assocInv S' R S ≫ (braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') (assoc R S S') R')
      (t20 := tensorRightComp (assocInv S' R S) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') R')
      (t21 := tensorRightComp ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') (assoc R S S') R')
      (t22 := tensorRightComp (assocInv S' R S) (((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') ≫ assoc R S S') R')
      (t23 := tensorRightComp ((braid S' R ⊗ₘ 𝟙 S)) (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') R')
      (t24 := tensorRightComp (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') (assoc R S S') R')
      (t25 := tensorRightComp ((braid S' R ⊗ₘ 𝟙 S)) ((assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') ≫ assoc R S S') R')
      (t26 := tensorRightComp (assocInv S' R S) ((braid S' R ⊗ₘ 𝟙 S) ≫ (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') ≫ assoc R S S') R')
      (t27 := tensorRightComp (assoc R S' S) ((𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') R')
      (t28 := tensorRightComp ((𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') (assoc R S S') R')
      (t29 := tensorRightComp (assoc R S' S) (((𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') ≫ assoc R S S') R')
      (t30 := tensorRightComp ((braid S' R ⊗ₘ 𝟙 S)) (assoc R S' S ≫ ((𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') ≫ assoc R S S') R')
      (t31 := tensorRightComp (assocInv S' R S) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ ((𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S') ≫ assoc R S S') R')
      (t32 := tensorRightComp ((𝟙 R ⊗ₘ braid S' S)) (assocInv R S S') R')
      (t33 := tensorRightComp ((𝟙 R ⊗ₘ braid S' S)) (assocInv R S S' ≫ assoc R S S') R')
      (t34 := tensorRightComp (assoc R S' S) ((𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S') R')
      (t35 := tensorRightComp ((braid S' R ⊗ₘ 𝟙 S)) (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S') R')
      (t36 := tensorRightComp (assocInv S' R S) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S') R')
      (t37 := tensorRightComp (assoc S' R S) (assocInv S' R S ≫ (braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S') R')
      (t38 := tensorRightComp (braid S (S' ⊗ R)) (assoc S' R S ≫ assocInv S' R S ≫ (braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S') R')
      (t39 := tensorRightComp (assoc S' R S ≫ assocInv S' R S) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S') R')
      (t40 := tensorRightComp (assoc S' R S) (assocInv S' R S) R')
      (Fη := trWhisk (assocUnit S' R S) R')
      (t41 := tensorRightComp (𝟙 ((S' ⊗ R) ⊗ S)) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S') R')
      (m5 := (tensorFun B).mapId ((S' ⊗ R) ⊗ S, R'))
      (t42 := tensorRightComp (braid S (S' ⊗ R)) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S) ≫ assocInv R S S' ≫ assoc R S S') R')
      (t43 := tensorRightComp ((𝟙 R ⊗ₘ braid S' S)) (𝟙 (R ⊗ (S ⊗ S'))) R')
      (t44 := tensorRightComp (assoc R S' S) ((𝟙 R ⊗ₘ braid S' S)) R')
      (t45 := tensorRightComp ((braid S' R ⊗ₘ 𝟙 S)) (assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S)) R')
      (t46 := tensorRightComp (braid S (S' ⊗ R)) ((braid S' R ⊗ₘ 𝟙 S) ≫ assoc R S' S ≫ (𝟙 R ⊗ₘ braid S' S)) R')
      (wε := whiskerRightEquivCounit (assocCounit R S S') R')
      (wη := whiskerRightEquivUnit (assocUnit S' R S) R')
      (hT := hexRVar₁TensorRight S' R S R')
      (c3P := tensorRightComp₃ (assocInv S S' R) (braid (S ⊗ S') R) (assocInv R S S') R')
      (c3L := tensorRightComp₃ (braid S (S' ⊗ R)) (assoc S' R S) (braid S' (R ⊗ S)) R')
      (hG1 := by
        simp only [trWhisk_trans_weak, trWhisk_symm_weak, trWhisk_whiskerLeftIso_weak, trWhisk_rightUnitor_weak, Iso.trans_hom,
          Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
        bicategory)
      (hG2 := by
        simp only [trWhisk_trans_weak, trWhisk_symm_weak, trWhisk_whiskerLeftIso_weak, trWhisk_whiskerRightIso_weak,
          trWhisk_associator_weak, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
          whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
        bicategory)
      (hG3 := by
        simp only [trWhisk_trans_weak, trWhisk_whiskerLeftIso_weak, trWhisk_whiskerRightIso_weak, trWhisk_associator_weak, Iso.trans_hom,
          Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory)
      (hG4 := by
        simp only [trWhisk_trans_weak, trWhisk_symm_weak, trWhisk_whiskerLeftIso_weak, trWhisk_whiskerRightIso_weak,
          trWhisk_associator_weak, trWhisk_leftUnitor_weak, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
        bicategory)
      (hG5 := by
        simp only [trWhisk_trans_weak, trWhisk_whiskerLeftIso_weak, trWhisk_rightUnitor_weak, Iso.trans_hom, Iso.symm_hom,
          whiskerLeftIso_hom]
        bicategory)
      (nhex := by
        rw [show (trWhisk (hexRVar₁ S' R S) R').hom = _ from congrArg Iso.hom (tensorRightIso₁₁_hexRVar₁ S' R S R')]
        simp only [tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory)
      (nwεi := by
        simp only [whiskerRightEquivCounit, Iso.trans_inv]
        bicategory)
      (nc3P := by
        simp only [tensorRightComp₃, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory)
      (nc3Li := by
        simp only [tensorRightComp₃, Iso.trans_inv, whiskerLeftIso_inv]
        bicategory)
      (nwηi := by
        simp only [whiskerRightEquivUnit, Iso.trans_inv, Iso.symm_inv]
        bicategory)
      (nwε := by
        simp only [whiskerRightEquivCounit, Iso.trans_hom]
        bicategory)
  -- the middle of step 3 is the left chain of the pasting lemma (coherence)
  have hZ : (zbThetaSnkRight S S' R R').hom = _ := Eq.trans (by
    rw [hR, hθ]
    simp only [trWhisk_trans_weak, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    bicategory) key
  -- (E3) the slide frame
  unfold ZbThetaSnkRightSplit
  ext
  simp only [slideCoreStep₃, zbRightPre, jHeadBottomXi, zbRightPost, tensorRightIso₁₁, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hZ]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
