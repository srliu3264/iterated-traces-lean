import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding

/-!
# The weak level identity of the mirrored swaps: `Ξ'` at one level

DAG node `lem_three_block_swaps_level_identity_upper` (G1, S15's `levelIdentity_weak` of CANONICAL_FORMS v3.1 FINAL §3,
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md`; the upper counterpart of G4's lower row
`lem_three_block_swaps_level_identity`, COMPAT_WEAK_PARTS.md §4): one of the proof parts of the upper swaps-compose twin
`lem_shadow_three_block_swaps_compose_upper_weak` (its steps S5°-S6°), used at the three levels of
`lem_three_block_swaps_intrinsic_compose_upper` ((C°)). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`fig:shadow_isomorphism_assoc`), `literature/iterated_traces-src/iterated_traces.tex` line 1111 ("all regions in these
diagrams commute by the naturality of the monoidal symmetry map and the unit maps") — the agent's lemma: the level identity
of the mirrored swaps.

Stated over a symmetric monoidal bicategory `B` in the FULLY WEAK sense (`Cattrace.SymmetricMonoidalBicategoryWeak`,
`def_symmetric_monoidal_bicategory_weak`, `coord/changes/weak_classes.md`), the one binder of
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells` (v3.1 FINAL §15), every constraint a genuine cell; the
identity itself uses only the sylleptic cells (`Ξ'` carries one component of the syllepsis `ν`) and the pseudonaturality of
`b` and `a`.

## The words and cells (`def_three_block_compat_cells`, the landed `CompatCells`)

For 0-cells `X, Y, Z`: the one-block word `stbsm_botWord X Y Z = b_{Y⊗Z,X} ⊙ a•_{X,Y,Z} : (Y ⊗ Z) ⊗ X → (X ⊗ Y) ⊗ Z`
(one block carried past two); the composite word `threeBlockSrcA' X Y Z = Λ'_{X,Y,Z} ⊙ a•_{X,Y,Z} : (Z ⊗ X) ⊗ Y → (X ⊗ Y) ⊗ Z`
with `Λ' = b_{Z⊗X,Y} ⊙ a•_{Y,Z,X} ⊙ b_{Y⊗Z,X}` (`threeBlockSrc'`, `Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`): the two
one-block words in a row, `stbsm_botWord Y Z X ⊙ stbsm_botWord X Y Z`, have the same four letters `b, a•, b, a•` in another
bracketing, so `r_{X,Y,Z} = stbsm_srcWord_rebracket X Y Z : stbsm_botWord Y Z X ⊙ stbsm_botWord X Y Z ≅ threeBlockSrcA' X Y Z`
is a composite of associators of `⊙`; the top word `threeBlockTgtA' X Y Z = Ρ'_{X,Y,Z} ⊙ a•_{X,Y,Z}` with
`Ρ' = a_{Z,X,Y} ⊙ b_{Z,X⊗Y} ⊙ a_{X,Y,Z}` (`threeBlockTgt'`); and `Ξ'_{X,Y,Z} : Λ' ⇒ Ρ'` the invertible modification of
`lem_three_block_braiding_modification` (`threeBlockXiIso'`), whiskered: `threeBlockXiIsoA' X Y Z = Ξ' ▷ a• :
threeBlockSrcA' ≅ threeBlockTgtA'`. For 1-cells `f : X ⟶ X'`, `g : Y ⟶ Y'`, `h : Z ⟶ Z'` the naturality cells
`stbsm_botNat f g h : ((g ⊗ h) ⊗ f) ⊙ stbsm_botWord X' Y' Z' ≅ stbsm_botWord X Y Z ⊙ ((f ⊗ g) ⊗ h)`
(`= compNat (braidNat (g ⊗ h) f) (assocInvNat f g h)`), `stbsm_srcNat h f g : ((h ⊗ f) ⊗ g) ⊙ threeBlockSrcA' X' Y' Z' ≅
threeBlockSrcA' X Y Z ⊙ ((f ⊗ g) ⊗ h)` (`= compNat (threeBlockSrcNat' h f g) (assocInvNat f g h)`) and
`stbsm_tgtNat h f g : ((h ⊗ f) ⊗ g) ⊙ threeBlockTgtA' X' Y' Z' ≅ threeBlockTgtA' X Y Z ⊙ ((f ⊗ g) ⊗ h)`
(`= compNat (threeBlockTgtNat' h f g) (assocInvNat f g h)`); `compNat` (`Cattrace.Bicategory.Monoidal.Struct`) is the pasting
of two naturality squares along a composite word, with the associators of `⊙` as in Mathlib's `StrongTrans.vcomp`.

## The claim (two parts) and its inverted form

* (P) PASTING (`stbsm_botNat_paste_srcNat`): the pasting of the two one-block naturality cells along the composite word,
  `compNat (stbsm_botNat g h f) (stbsm_botNat f g h) : ((h ⊗ f) ⊗ g) ⊙ (stbsm_botWord Y' Z' X' ⊙ stbsm_botWord X' Y' Z') ≅
  (stbsm_botWord Y Z X ⊙ stbsm_botWord X Y Z) ⊙ ((f ⊗ g) ⊗ h)`, conjugated by the rebracketings `r_{X',Y',Z'}` (before,
  inverted) and `r_{X,Y,Z}` (after), equals `stbsm_srcNat h f g`.
* (L) LEVEL IDENTITY: `((h ⊗ f) ⊗ g) ◁ (Ξ' ▷ a•)_{X',Y',Z'} ≫ (stbsm_tgtNat h f g).hom = (stbsm_srcNat h f g).hom ≫
  (Ξ' ▷ a•)_{X,Y,Z} ▷ ((f ⊗ g) ⊗ h)` — the landed cast-free `stbsm_xiA_naturality` of `CompatCells`, with its solved form
  `stbsm_srcNat_hom` and its inverted form `stbsm_tgtNat_inv`: `(stbsm_tgtNat h f g).inv = (Ξ' ▷ a•)⁻¹_{X,Y,Z} ▷ ((f ⊗ g) ⊗ h) ≫
  (stbsm_srcNat h f g).inv ≫ ((h ⊗ f) ⊗ g) ◁ (Ξ' ▷ a•)_{X',Y',Z'}`. (L) is CITED from `CompatCells`, not restated here.
* TOGETHER, in the inverted form the intrinsic swaps use (`stbsm_level_weak`): the pasting of the two INVERTED one-block cells
  `(stbsm_botNat g h f).inv`, `(stbsm_botNat f g h).inv` at one level of `T°^{bot}_1 ; T°^{bot}_2`, with the rebracketings `r`
  (`= (stbsm_srcNat h f g).inv` by (P)), equals the inverted top cell `(stbsm_tgtNat h f g).inv` of `T°^{top}_1` conjugated by
  `(Ξ' ▷ a•)_{X,Y,Z} ▷ ((f ⊗ g) ⊗ h)` BEFORE and `((h ⊗ f) ⊗ g) ◁ (Ξ' ▷ a•)⁻¹_{X',Y',Z'}` AFTER — `stbsm_tgtNat_inv` read backwards
  with (P) substituted for `(stbsm_srcNat h f g).inv`; equivalently `(stbsm_tgtNat h f g).inv = (Ξ' ▷ a•)⁻¹_{X,Y,Z} ▷ _ ≫ [that
  pasting] ≫ _ ◁ (Ξ' ▷ a•)_{X',Y',Z'}`.

## Why this is a new statement and not the quasistrict `stbsm_level`

The landed quasistrict `stbsm_level` (`ShadowThreeBlockSwapsComposeUpper/G1ComposeMirror.lean` l. 72-93) is stated in the
eqToHom normal form of the erased goal (three `eqToHom` hypotheses under `Bicategory.Strict`) and proved by erasing `Ξ' ▷ a•`
and `assocInvNat` to casts (`isCast_threeBlockXiIso'`, `isCast_assocInvNat`): it has no weak reading as text (the maintainer's
ruling of 2026-11-12: a cast erasure gets a twin written anew). Over the weak class `Ξ' ▷ a•` stays in the equation, the
composition of 1-cells is associative only up to the associators of `⊙` (hence `r`), and the two cast-free halves
`stbsm_xiA_naturality` / `stbsm_srcNat_hom` / `stbsm_tgtNat_inv` were generalized in place into `CompatCells`.

## The three instances ((C°), `lem_three_block_swaps_intrinsic_compose_upper`; the quasistrict `stbsm_level` instances,
`G1ComposeMirror` l. 150-170)

The C-level `(f, g, h) = (C'_R, C'_S, C'_P)`, the box level `(1_{R'} ⊗ M, 1_{S'} ⊗ N, 1_{P'} ⊗ Q)`, the E-level
`(E'_S, E'_P, E'_R)`, each whiskered by the prefix word `u` on the left and the suffix word `R` on the right; the lower row's
letters `(g, h, f)` read `(h, f, g)` here (`G1IntrinsicMirror`'s convention: the mirror of `stbs_botNat f g h` is
`stbsm_botNat f g h`, that of `stbs_tgtNat g h f` is `stbsm_tgtNat h f g`). Mirror correspondence with the lower node
(G4, `Weak/ShadowThreeBlockSwapsCompose/LevelIdentity.lean`, proposed): `stbsm_level_weak ↔ stbs_level_weak`,
`stbsm_botNat_paste_srcNat ↔ stbs_srcNat_eq_botNat_paste_weak`, `stbsm_srcWord_rebracket ↔` (the lower row writes the
rebracketing associators inline), `threeBlockXiIsoA' ↔ threeBlockXiIsoA`, `stbsm_botWord Y Z X ⊙ stbsm_botWord X Y Z ↔
stbs_botWord Z X Y ⊙ stbs_botWord X Y Z`.

## Conventions

As in `CompatCells`: composition diagrammatic (`f ≫ g` is the node's `f ⊙ g`, `α ≫ β` is "`α` then `β`"), `X ⊗ Y`, `f ⊗ₘ g`,
`a = assoc`, `a• = assocInv`, `b = braid`; the coherence isomorphisms of `B` for `⊙` written by name
(`Bicategory.associator`); `◁`, `▷` the whiskerings; `whiskerLeftIso`, `whiskerRightIso`, `≪≫` for isomorphisms.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section Rebracket

variable (X Y Z : B)

/-- `r_{X,Y,Z} : stbsm_botWord Y Z X ⊙ stbsm_botWord X Y Z ≅ threeBlockSrcA' X Y Z` (DAG node
`lem_three_block_swaps_level_identity_upper`, L1°): the two one-block words in a row,
`(b_{Z⊗X,Y} ⊙ a•_{Y,Z,X}) ⊙ (b_{Y⊗Z,X} ⊙ a•_{X,Y,Z})`, and the composite word `(b_{Z⊗X,Y} ⊙ (a•_{Y,Z,X} ⊙ b_{Y⊗Z,X})) ⊙ a•_{X,Y,Z}`
have the same four letters in two bracketings; over weak `B` the composition of 1-cells is associative only up to the
associators of `⊙`, and `r` is their (unique, by the coherence of `⊙`) composite: `a°_{b,a•,b⊙a•} ; (b ◁ a°⁻¹_{a•,b,a•}) ;
a°⁻¹_{b,a•⊙b,a•}`. Quasistrictly `stbsm_tgtA_eq` (`G1ComposeMirror` l. 61) made this an equality through the cast `Ξ'`, which no
longer exists. Data, no `sorry`. -/
def stbsm_srcWord_rebracket : stbsm_botWord Y Z X ≫ stbsm_botWord X Y Z ≅ threeBlockSrcA' X Y Z :=
  Bicategory.associator (braid (Z ⊗ X) Y) (assocInv Y Z X) (braid (Y ⊗ Z) X ≫ assocInv X Y Z) ≪≫
    whiskerLeftIso (braid (Z ⊗ X) Y)
      (Bicategory.associator (assocInv Y Z X) (braid (Y ⊗ Z) X) (assocInv X Y Z)).symm ≪≫
    (Bicategory.associator (braid (Z ⊗ X) Y) (assocInv Y Z X ≫ braid (Y ⊗ Z) X) (assocInv X Y Z)).symm

end Rebracket

section Level

variable {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')

/-- **(P), the pasting** (DAG node `lem_three_block_swaps_level_identity_upper`, L2°): the pasting
`compNat (stbsm_botNat g h f) (stbsm_botNat f g h)` of the two one-block naturality cells along the composite word, conjugated
by the rebracketings `r_{X',Y',Z'}` (inverted, before) and `r_{X,Y,Z}` (after), is the naturality cell `stbsm_srcNat h f g` of the
composite word, as isomorphisms `((h ⊗ f) ⊗ g) ⊙ threeBlockSrcA' X' Y' Z' ≅ threeBlockSrcA' X Y Z ⊙ ((f ⊗ g) ⊗ h)`.

**Proof (L2°).** Unfold the definitions: `stbsm_botNat g h f = compNat (braidNat (h ⊗ f) g) (assocInvNat g h f)`,
`stbsm_botNat f g h = compNat (braidNat (g ⊗ h) f) (assocInvNat f g h)`, and `stbsm_srcNat h f g = compNat (compNat (braidNat
(h ⊗ f) g) (compNat (assocInvNat g h f) (braidNat (g ⊗ h) f))) (assocInvNat f g h)` (`threeBlockSrcNat' h f g`,
`ThreeBlockBraiding`). Both sides are the pasting of the SAME four pseudonaturality cells `braidNat (h ⊗ f) g`,
`assocInvNat g h f`, `braidNat (g ⊗ h) f`, `assocInvNat f g h` (the cells of `b` and `a•` at the letters), in two bracketings of
`compNat`; `compNat` (`Struct.lean`: `(α_ x s₁ s₂).symm ≪≫ whiskerRightIso n₁ s₂ ≪≫ α_ t₁ y₁ s₂ ≪≫ whiskerLeftIso t₁ n₂ ≪≫
(α_ t₁ t₂ y).symm`) is associative up to the associators `α_` of `⊙` — exactly the conjugation by `r_{X',Y',Z'}`, `r_{X,Y,Z}` — by
the coherence of `⊙` (`mathlib_bicategory_coherence`). In Lean: `Iso.ext`, `simp only [compNat, stbsm_botNat, stbsm_srcNat,
threeBlockSrcNat', stbsm_srcWord_rebracket, Iso.trans_hom, …]`, then the `bicategory` tactic. No braided axiom enters (P). -/
theorem stbsm_botNat_paste_srcNat :
    whiskerLeftIso ((h ⊗ₘ f) ⊗ₘ g) (stbsm_srcWord_rebracket X' Y' Z').symm ≪≫
        compNat (stbsm_botNat g h f) (stbsm_botNat f g h) ≪≫
        whiskerRightIso (stbsm_srcWord_rebracket X Y Z) ((f ⊗ₘ g) ⊗ₘ h) =
      stbsm_srcNat h f g := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, stbsm_srcNat, threeBlockSrcNat', stbsm_botNat, stbsm_srcWord_rebracket, compNat, stbsm_botWord,
    threeBlockSrcA', threeBlockSrc', Category.assoc]
  bicategory

/-- **The weak level identity of the mirrored swaps, in the inverted form the intrinsic swaps use** (DAG node
`lem_three_block_swaps_level_identity_upper`, (P)+(L), L4°): the pasting of the two INVERTED one-block cells
`(stbsm_botNat f g h).inv` (under `stbsm_botWord Y Z X`) and `(stbsm_botNat g h f).inv` (over `stbsm_botWord X' Y' Z'`) along
the rebracketings `r_{X,Y,Z}` (inverted, before) and `r_{X',Y',Z'}` (after), with the associators of `⊙` between them — the
inverse of the conjugated `compNat` of (P), written out — equals the inverted top cell `(stbsm_tgtNat h f g).inv` conjugated by
`(Ξ' ▷ a•)_{X,Y,Z} ▷ ((f ⊗ g) ⊗ h)` before and `((h ⊗ f) ⊗ g) ◁ (Ξ' ▷ a•)⁻¹_{X',Y',Z'}` after, as 2-cells
`threeBlockSrcA' X Y Z ⊙ ((f ⊗ g) ⊗ h) ⇒ ((h ⊗ f) ⊗ g) ⊙ threeBlockSrcA' X' Y' Z'`; both sides equal `(stbsm_srcNat h f g).inv`.
Equivalently `(stbsm_tgtNat h f g).inv = (Ξ' ▷ a•)⁻¹_{X,Y,Z} ▷ _ ≫ [the left side] ≫ _ ◁ (Ξ' ▷ a•)_{X',Y',Z'}` — the landed
`stbsm_tgtNat_inv` with (P) substituted. Source: no document states it (`iterated_traces.tex` line 1111, the regions of
Figure 6.14 "commute by the naturality of the monoidal symmetry map"); the agent's lemma.

**Proof (the node's L1°-L4°).**
*L1° (the words and the rebracketing)*: `r = stbsm_srcWord_rebracket` is the composite of associators between the two
bracketings of the four letters `b, a•, b, a•` (its docstring).
*L2° (P)*: `stbsm_botNat_paste_srcNat`: the conjugated pasting of the two one-block cells is `stbsm_srcNat h f g`, by the
associativity of `compNat` up to `α_` (bicategory coherence).
*L3° (L, the modification axiom of `Ξ'` at one level)*: `threeBlockXi'_naturality h f g` (`lem_three_block_braiding_modification`:
`((h ⊗ f) ⊗ g) ◁ Ξ'_{X',Y',Z'} ≫ (threeBlockTgtNat' h f g).hom = (threeBlockSrcNat' h f g).hom ≫ Ξ'_{X,Y,Z} ▷ (f ⊗ (g ⊗ h))`, the
modification axiom of `Ξ' : Λ' ⇛ Ρ'` at the 1-cell `(h, f, g)` of `B³`), whiskered by `a•_{X,Y,Z}` on the right and pasted
with `assocInvNat f g h` (`whisker_exchange` moves the cell of `a•` past `Ξ' ▷ (f ⊗ (g ⊗ h))`), is the landed
`stbsm_xiA_naturality`; solved for `srcNat` it is `stbsm_srcNat_hom`, inverted it is `stbsm_tgtNat_inv`
(`(stbsm_tgtNat h f g).inv = (Ξ' ▷ a•)⁻¹_{X,Y,Z} ▷ _ ≫ (stbsm_srcNat h f g).inv ≫ _ ◁ (Ξ' ▷ a•)_{X',Y',Z'}`) — all three in
`CompatCells`, cited, not re-proved. This is where `Ξ'`, hence one component of the syllepsis `ν`, enters the level.
*L4° (the inverted form)*: solve `stbsm_tgtNat_inv` for `(stbsm_srcNat h f g).inv` (Iso calculus: `Iso.hom_inv_id`,
`Iso.inv_hom_id`, `whiskerLeft`/`whiskerRight` of inverses): `(stbsm_srcNat h f g).inv = (Ξ' ▷ a•)_{X,Y,Z} ▷ ((f ⊗ g) ⊗ h) ≫
(stbsm_tgtNat h f g).inv ≫ ((h ⊗ f) ⊗ g) ◁ (Ξ' ▷ a•)⁻¹_{X',Y',Z'}` — the right side; and invert (P): `(stbsm_srcNat h f g).inv =
r⁻¹_{X,Y,Z} ▷ _ ≫ (compNat (stbsm_botNat g h f) (stbsm_botNat f g h)).inv ≫ _ ◁ r_{X',Y',Z'}`, with `(compNat n₁ n₂).inv =
(α_ t₁ t₂ y).hom ≫ t₁ ◁ n₂.inv ≫ (α_ t₁ y₁ s₂).inv ≫ n₁.inv ▷ s₂ ≫ (α_ x s₁ s₂).hom` (`Iso.trans_inv`, `whiskerLeftIso_inv`,
`whiskerRightIso_inv`, `Iso.symm_inv`) — the left side. In Lean: `rw [← stbsm_botNat_paste_srcNat]` in the inverted
`stbsm_tgtNat_inv`, then `simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, compNat,
Category.assoc]` and the cancellation of `Ξ' ▷ a•` against its inverse (`whiskerRight`/`whiskerLeft` of `Iso.hom_inv_id`). The
three instances: C-level `(C'_R, C'_S, C'_P)`, box level `(1_{R'} ⊗ M, 1_{S'} ⊗ N, 1_{P'} ⊗ Q)`, E-level `(E'_S, E'_P, E'_R)`, each
whiskered by the prefix word `u` and the suffix word `R` of the intrinsic swaps. ∎ -/
theorem stbsm_level_weak :
    (stbsm_srcWord_rebracket X Y Z).inv ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫
        (Bicategory.associator (stbsm_botWord Y Z X) (stbsm_botWord X Y Z) ((f ⊗ₘ g) ⊗ₘ h)).hom ≫
        stbsm_botWord Y Z X ◁ (stbsm_botNat f g h).inv ≫
        (Bicategory.associator (stbsm_botWord Y Z X) ((g ⊗ₘ h) ⊗ₘ f) (stbsm_botWord X' Y' Z')).inv ≫
        (stbsm_botNat g h f).inv ▷ stbsm_botWord X' Y' Z' ≫
        (Bicategory.associator ((h ⊗ₘ f) ⊗ₘ g) (stbsm_botWord Y' Z' X') (stbsm_botWord X' Y' Z')).hom ≫
        ((h ⊗ₘ f) ⊗ₘ g) ◁ (stbsm_srcWord_rebracket X' Y' Z').hom =
      (threeBlockXiIsoA' X Y Z).hom ▷ ((f ⊗ₘ g) ⊗ₘ h) ≫ (stbsm_tgtNat h f g).inv ≫
        ((h ⊗ₘ f) ⊗ₘ g) ◁ (threeBlockXiIsoA' X' Y' Z').inv := by
  rw [stbsm_tgtNat_inv]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
  rw [← stbsm_botNat_paste_srcNat f g h]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, compNat, Category.assoc]

end Level

end Cattrace.BraidedMonoidalBicategory
