import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding

/-!
# The weak level identity of the lower swaps: `Ξ` at one level

DAG node `lem_three_block_swaps_level_identity` (G4; S15's `levelIdentity_weak` of CANONICAL_FORMS v3.4 §3 second table,
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md`, and COMPAT_WEAK_PARTS.md §4): one of the four proof parts of the lower
swaps-compose twin `lem_shadow_three_block_swaps_compose_lower_weak` (its steps S5-S6), used at the three levels of
`lem_three_block_swaps_intrinsic_compose` ((C)). The mirror, word for word (`stbsm_ ↦ stbs_`, the letters `(h, f, g) ↦ (g, h, f)`,
`a• ↦ a`), of G1's landed `Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper.LevelIdentity`
(`lem_three_block_swaps_level_identity_upper`). Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`fig:shadow_isomorphism_assoc`), `literature/iterated_traces-src/iterated_traces.tex` line 1111 ("all regions in these
diagrams commute by the naturality of the monoidal symmetry map and the unit maps") — the agent's lemma: the level identity of
the swaps, the isolation of what the modification axiom of `Ξ` gives at one level.

Stated over a symmetric monoidal bicategory `B` in the FULLY WEAK sense (`Cattrace.SymmetricMonoidalBicategoryWeak`,
`def_symmetric_monoidal_bicategory_weak`, `coord/changes/weak_classes.md`), the one binder of
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells` (CANONICAL_FORMS v3.1 §15), every constraint a genuine cell;
the identity itself uses only the sylleptic cells (`Ξ` carries one component of the syllepsis `ν`, its cell (x5)) and the
pseudonaturality of `b` and `a`.

## The words and cells (`def_three_block_compat_cells`, the landed `CompatCells`; the LOWER words carry `a`, v3.2 §15.2 (a))

For 0-cells `X, Y, Z`: the one-block word `stbs_botWord X Y Z = b_{Z,X⊗Y} ⊙ a_{X,Y,Z} : Z ⊗ (X ⊗ Y) → X ⊗ (Y ⊗ Z)` (the last
block carried to the first place); the composite word `threeBlockSrcA X Y Z = Λ_{X,Y,Z} ⊙ a_{X,Y,Z} : Y ⊗ (Z ⊗ X) → X ⊗ (Y ⊗ Z)`
with `Λ = b_{Y,Z⊗X} ⊙ a_{Z,X,Y} ⊙ b_{Z,X⊗Y}` (`threeBlockSrc`, `Cattrace.Bicategory.Monoidal.ThreeBlockBraiding`): the two
one-block words in a row, `stbs_botWord Z X Y ⊙ stbs_botWord X Y Z`, have the same four letters `b, a, b, a` in another
bracketing, so `r_{X,Y,Z} = stbs_srcWord_rebracket X Y Z : stbs_botWord Z X Y ⊙ stbs_botWord X Y Z ≅ threeBlockSrcA X Y Z` is a
composite of associators of `⊙`; the top word `threeBlockTgtA X Y Z = Ρ_{X,Y,Z} ⊙ a_{X,Y,Z}` with
`Ρ = a•_{Y,Z,X} ⊙ b_{Y⊗Z,X} ⊙ a•_{X,Y,Z}` (`threeBlockTgt`); and `Ξ_{X,Y,Z} : Λ ⇒ Ρ` the invertible modification of
`lem_three_block_braiding_modification` (`threeBlockXiIso`), whiskered: `threeBlockXiIsoA X Y Z = Ξ ▷ a :
threeBlockSrcA ≅ threeBlockTgtA`. For 1-cells `f : X ⟶ X'`, `g : Y ⟶ Y'`, `h : Z ⟶ Z'` the naturality cells
`stbs_botNat f g h : (h ⊗ (f ⊗ g)) ⊙ stbs_botWord X' Y' Z' ≅ stbs_botWord X Y Z ⊙ (f ⊗ (g ⊗ h))`
(`= compNat (braidNat h (f ⊗ g)) (assocNat f g h)`), `stbs_srcNat g h f : (g ⊗ (h ⊗ f)) ⊙ threeBlockSrcA X' Y' Z' ≅
threeBlockSrcA X Y Z ⊙ (f ⊗ (g ⊗ h))` (`= compNat (threeBlockSrcNat g h f) (assocNat f g h)`) and
`stbs_tgtNat g h f : (g ⊗ (h ⊗ f)) ⊙ threeBlockTgtA X' Y' Z' ≅ threeBlockTgtA X Y Z ⊙ (f ⊗ (g ⊗ h))`
(`= compNat (threeBlockTgtNat g h f) (assocNat f g h)`); `compNat` (`Cattrace.Bicategory.Monoidal.Struct`) is the pasting of
two naturality squares along a composite word, with the associators of `⊙` as in Mathlib's `StrongTrans.vcomp`.

## The claim (two parts) and its inverted form

* (P) PASTING (`stbs_srcNat_eq_botNat_paste_weak`, the node's part (i)): the pasting of the two one-block naturality cells along
  the composite word, `compNat (stbs_botNat h f g) (stbs_botNat f g h) : (g ⊗ (h ⊗ f)) ⊙ (stbs_botWord Z' X' Y' ⊙ stbs_botWord X' Y' Z')
  ≅ (stbs_botWord Z X Y ⊙ stbs_botWord X Y Z) ⊙ (f ⊗ (g ⊗ h))`, conjugated by the rebracketings `r_{X',Y',Z'}` (before, inverted)
  and `r_{X,Y,Z}` (after), equals `stbs_srcNat g h f`. Here `stbs_botNat h f g` is the cell of the FIRST bottom word
  (`stbs_botWord Z X Y`, the letters `(h, f, g)` in the roles `(f, g, h)`) and `stbs_botNat f g h` that of the SECOND.
* (L) LEVEL IDENTITY (the node's part (ii)): `(g ⊗ (h ⊗ f)) ◁ (Ξ ▷ a)_{X',Y',Z'} ≫ (stbs_tgtNat g h f).hom =
  (stbs_srcNat g h f).hom ≫ (Ξ ▷ a)_{X,Y,Z} ▷ (f ⊗ (g ⊗ h))` — the landed cast-free `stbs_xiA_naturality` of `CompatCells`, with
  its solved form `stbs_srcNat_hom` and its inverted form `stbs_tgtNat_inv`: `(stbs_tgtNat g h f).inv = (Ξ ▷ a)⁻¹_{X,Y,Z} ▷
  (f ⊗ (g ⊗ h)) ≫ (stbs_srcNat g h f).inv ≫ (g ⊗ (h ⊗ f)) ◁ (Ξ ▷ a)_{X',Y',Z'}`. (L) is CITED from `CompatCells`, not restated.
* TOGETHER, in the inverted form the intrinsic swaps use (`stbs_level_weak`, the node's CONSEQUENCE): the pasting of the two
  INVERTED one-block cells `(stbs_botNat f g h).inv`, `(stbs_botNat h f g).inv` at one level of `T^{bot}_1 ; T^{bot}_2`, with the
  rebracketings `r` (`= (stbs_srcNat g h f).inv` by (P)), equals the inverted top cell `(stbs_tgtNat g h f).inv` of `T^{top}_1`
  conjugated by `(Ξ ▷ a)_{X,Y,Z} ▷ (f ⊗ (g ⊗ h))` BEFORE and `(g ⊗ (h ⊗ f)) ◁ (Ξ ▷ a)⁻¹_{X',Y',Z'}` AFTER — `stbs_tgtNat_inv` read
  backwards with (P) substituted for `(stbs_srcNat g h f).inv`. The node's `lean_proposal` writes the same identity solved for
  `(stbs_tgtNat g h f).inv` (`= (Ξ ▷ a)⁻¹ ▷ _ ≫ [the pasting] ≫ _ ◁ (Ξ ▷ a)`); the orientation chosen here is the mirror's
  (G1's `stbsm_level_weak`: bottom pasting on the left, conjugated top cell on the right, the quasistrict `stbs_level`'s
  orientation), one Iso-calculus line apart, so that the two sides pair word for word.

## Why this is a new statement and not the quasistrict `stbs_level`

The landed quasistrict `stbs_level` (`ShadowThreeBlockSwapsCompose/G1Compose.lean` l. 63-85) is stated in the eqToHom normal form
of the erased goal (three `eqToHom` hypotheses under `Bicategory.Strict`) and proved by erasing `Ξ ▷ a` and `assocNat` to casts
(`isCast_threeBlockXiIso`, `isCast_assocNat`, `stbs_tgtA_eq`): it has no weak reading as text (the maintainer's ruling of 2026-11-12:
a cast erasure gets a twin written anew). Over the weak class `Ξ ▷ a` stays in the equation, the composition of 1-cells is associative
only up to the associators of `⊙` (hence `r`), and the two cast-free halves `stbs_xiA_naturality` / `stbs_srcNat_hom` / `stbs_tgtNat_inv`
were moved into `CompatCells`.

## The three instances ((C), `lem_three_block_swaps_intrinsic_compose`; the quasistrict `stbs_level` instances, `G1Compose` l. 118-137)

The C-level `(f, g, h) = (C'_P, C'_S, C'_R)` from `(I, I, I)` to `(P ⊗ P', S ⊗ S', R ⊗ R')` — top cell `stbs_tgtNat C'_S C'_R C'_P`,
bottom cells `stbs_botNat C'_P C'_S C'_R` (of `T^{bot}_1`) and `stbs_botNat C'_R C'_P C'_S` (of `T^{bot}_2`); the box level
`(Q ⊗ 1_P, N ⊗ 1_S, M ⊗ 1_R)` to the blocks `(R ⊗ P', P ⊗ S', S ⊗ R')`; the E-level `(E'_R, E'_P, E'_S)` from the E-blocks
`(R' ⊗ R, P' ⊗ P, S' ⊗ S)` to `(I, I, I)`; each whiskered by the prefix word on the left and the suffix word on the right.

## Conventions

As in `CompatCells`: composition diagrammatic (`f ≫ g` is the node's `f ⊙ g`, `α ≫ β` is "`α` then `β`"), `X ⊗ Y`, `f ⊗ₘ g`,
`a = assoc`, `a• = assocInv`, `b = braid`; the coherence isomorphisms of `B` for `⊙` written by name (`Bicategory.associator`);
`◁`, `▷` the whiskerings; `whiskerLeftIso`, `whiskerRightIso`, `≪≫` for isomorphisms.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section Rebracket

variable (X Y Z : B)

/-- `r_{X,Y,Z} : stbs_botWord Z X Y ⊙ stbs_botWord X Y Z ≅ threeBlockSrcA X Y Z` (DAG node `lem_three_block_swaps_level_identity`,
part (i), the `⟦ ⟧` bookkeeping): the two one-block words in a row, `(b_{Y,Z⊗X} ⊙ a_{Z,X,Y}) ⊙ (b_{Z,X⊗Y} ⊙ a_{X,Y,Z})`, and the
composite word `(b_{Y,Z⊗X} ⊙ (a_{Z,X,Y} ⊙ b_{Z,X⊗Y})) ⊙ a_{X,Y,Z}` have the same four letters in two bracketings; over weak `B` the
composition of 1-cells is associative only up to the associators of `⊙`, and `r` is their (unique, by the coherence of `⊙`)
composite: `a°_{b,a,b⊙a} ; (b ◁ a°⁻¹_{a,b,a}) ; a°⁻¹_{b,a⊙b,a}`. Quasistrictly `stbs_tgtA_eq` (`G1Compose` l. 51) made this an
equality through the cast `Ξ`, which no longer exists. The mirror of G1's `stbsm_srcWord_rebracket`. Data, no `sorry`. -/
def stbs_srcWord_rebracket : stbs_botWord Z X Y ≫ stbs_botWord X Y Z ≅ threeBlockSrcA X Y Z :=
  Bicategory.associator (braid Y (Z ⊗ X)) (assoc Z X Y) (braid Z (X ⊗ Y) ≫ assoc X Y Z) ≪≫
    whiskerLeftIso (braid Y (Z ⊗ X))
      (Bicategory.associator (assoc Z X Y) (braid Z (X ⊗ Y)) (assoc X Y Z)).symm ≪≫
    (Bicategory.associator (braid Y (Z ⊗ X)) (assoc Z X Y ≫ braid Z (X ⊗ Y)) (assoc X Y Z)).symm

end Rebracket

section Level

variable {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')

/-- **(P), the pasting** (DAG node `lem_three_block_swaps_level_identity`, part (i)): the pasting
`compNat (stbs_botNat h f g) (stbs_botNat f g h)` of the two one-block naturality cells along the composite word, conjugated by
the rebracketings `r_{X',Y',Z'}` (inverted, before) and `r_{X,Y,Z}` (after), is the naturality cell `stbs_srcNat g h f` of the
composite word, as isomorphisms `(g ⊗ (h ⊗ f)) ⊙ threeBlockSrcA X' Y' Z' ≅ threeBlockSrcA X Y Z ⊙ (f ⊗ (g ⊗ h))`.

**Proof (part (i)).** Unfold the definitions: `stbs_botNat h f g = compNat (braidNat g (h ⊗ f)) (assocNat h f g)`,
`stbs_botNat f g h = compNat (braidNat h (f ⊗ g)) (assocNat f g h)`, and `stbs_srcNat g h f = compNat (compNat (braidNat g (h ⊗ f))
(compNat (assocNat h f g) (braidNat h (f ⊗ g)))) (assocNat f g h)` (`threeBlockSrcNat g h f`, `ThreeBlockBraiding`). Both sides are
the pasting of the SAME four pseudonaturality cells `braidNat g (h ⊗ f)`, `assocNat h f g`, `braidNat h (f ⊗ g)`, `assocNat f g h`
(the cells of `b` and `a` at the letters), in two bracketings of `compNat`; `compNat` (`Struct.lean`: `(α_ x s₁ s₂).symm ≪≫
whiskerRightIso n₁ s₂ ≪≫ α_ t₁ y₁ s₂ ≪≫ whiskerLeftIso t₁ n₂ ≪≫ (α_ t₁ t₂ y).symm`) is associative up to the associators `α_` of `⊙`
— exactly the conjugation by `r_{X',Y',Z'}`, `r_{X,Y,Z}` — by the coherence of `⊙` (`mathlib_bicategory_coherence`,
`lem_strong_trans_naturality_composite` (1)). In Lean: `Iso.ext`, unfold to the hom forms, then the `bicategory` tactic. No braided
axiom enters (P). -/
theorem stbs_srcNat_eq_botNat_paste_weak :
    whiskerLeftIso (g ⊗ₘ (h ⊗ₘ f)) (stbs_srcWord_rebracket X' Y' Z').symm ≪≫
        compNat (stbs_botNat h f g) (stbs_botNat f g h) ≪≫
        whiskerRightIso (stbs_srcWord_rebracket X Y Z) (f ⊗ₘ (g ⊗ₘ h)) =
      stbs_srcNat g h f := by
  ext
  simp only [stbs_srcNat, stbs_botNat, threeBlockSrcNat, compNat, stbs_srcWord_rebracket, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
  bicategory

/-- **The weak level identity of the lower swaps, in the inverted form the intrinsic swaps use** (DAG node
`lem_three_block_swaps_level_identity`, (i)+(ii), the CONSEQUENCE): the pasting of the two INVERTED one-block cells
`(stbs_botNat f g h).inv` (under `stbs_botWord Z X Y`) and `(stbs_botNat h f g).inv` (over `stbs_botWord X' Y' Z'`) along the
rebracketings `r_{X,Y,Z}` (inverted, before) and `r_{X',Y',Z'}` (after), with the associators of `⊙` between them — the inverse of
the conjugated `compNat` of (P), written out — equals the inverted top cell `(stbs_tgtNat g h f).inv` conjugated by
`(Ξ ▷ a)_{X,Y,Z} ▷ (f ⊗ (g ⊗ h))` before and `(g ⊗ (h ⊗ f)) ◁ (Ξ ▷ a)⁻¹_{X',Y',Z'}` after, as 2-cells
`threeBlockSrcA X Y Z ⊙ (f ⊗ (g ⊗ h)) ⇒ (g ⊗ (h ⊗ f)) ⊙ threeBlockSrcA X' Y' Z'`; both sides equal `(stbs_srcNat g h f).inv`.
Equivalently (the node's `lean_proposal` text) `(stbs_tgtNat g h f).inv = (Ξ ▷ a)⁻¹_{X,Y,Z} ▷ _ ≫ [the left side] ≫ _ ◁ (Ξ ▷ a)_{X',Y',Z'}`
— the landed `stbs_tgtNat_inv` with (P) substituted. Source: no document states it (`iterated_traces.tex` line 1111, the regions of
Figure 6.14 "commute by the naturality of the monoidal symmetry map"); the agent's lemma. The mirror of G1's `stbsm_level_weak`.

**Proof (the node's (i), (ii), CONSEQUENCE).**
*(the words and the rebracketing)*: `r = stbs_srcWord_rebracket` is the composite of associators between the two bracketings of
the four letters `b, a, b, a` (its docstring).
*(i) (P)*: `stbs_srcNat_eq_botNat_paste_weak`: the conjugated pasting of the two one-block cells is `stbs_srcNat g h f`, by the
associativity of `compNat` up to `α_` (bicategory coherence).
*(ii) (L, the modification axiom of `Ξ` at one level)*: `threeBlockXi_naturality g h f` (`lem_three_block_braiding_modification`:
`(g ⊗ (h ⊗ f)) ◁ Ξ_{X',Y',Z'} ≫ (threeBlockTgtNat g h f).hom = (threeBlockSrcNat g h f).hom ≫ Ξ_{X,Y,Z} ▷ ((f ⊗ g) ⊗ h)`, the
modification axiom of `Ξ : Λ ⇛ Ρ` at the 1-cell `(g, h, f)` of `B³`, Mathlib's `Modification.naturality`), whiskered by `a_{X,Y,Z}`
on the right and pasted with `assocNat f g h` (`whisker_exchange` moves the cell of `a` past `Ξ ▷ ((f ⊗ g) ⊗ h)`), is the landed
`stbs_xiA_naturality`; solved for `srcNat` it is `stbs_srcNat_hom`, inverted it is `stbs_tgtNat_inv`
(`(stbs_tgtNat g h f).inv = (Ξ ▷ a)⁻¹_{X,Y,Z} ▷ _ ≫ (stbs_srcNat g h f).inv ≫ _ ◁ (Ξ ▷ a)_{X',Y',Z'}`) — all three in `CompatCells`,
cited, not re-proved. This is where `Ξ`, hence one component of the syllepsis `ν`, enters the level.
*CONSEQUENCE (the inverted form)*: solve `stbs_tgtNat_inv` for `(stbs_srcNat g h f).inv` (Iso calculus: `Iso.hom_inv_id`,
`Iso.inv_hom_id`, `whiskerLeft`/`whiskerRight` of inverses, `mathlib_category`): `(stbs_srcNat g h f).inv = (Ξ ▷ a)_{X,Y,Z} ▷
(f ⊗ (g ⊗ h)) ≫ (stbs_tgtNat g h f).inv ≫ (g ⊗ (h ⊗ f)) ◁ (Ξ ▷ a)⁻¹_{X',Y',Z'}` — the right side; and invert (P):
`(stbs_srcNat g h f).inv = r⁻¹_{X,Y,Z} ▷ _ ≫ (compNat (stbs_botNat h f g) (stbs_botNat f g h)).inv ≫ _ ◁ r_{X',Y',Z'}`, with
`(compNat n₁ n₂).inv = (α_ t₁ t₂ y).hom ≫ t₁ ◁ n₂.inv ≫ (α_ t₁ y₁ s₂).inv ≫ n₁.inv ▷ s₂ ≫ (α_ x s₁ s₂).hom` (`Iso.trans_inv`,
`whiskerLeftIso_inv`, `whiskerRightIso_inv`, `Iso.symm_inv`) — the left side. In Lean: `rw [stbs_tgtNat_inv, ←
stbs_srcNat_eq_botNat_paste_weak]`, then `simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, compNat,
Category.assoc]` and the cancellation of `Ξ ▷ a` against its inverse (`whiskerRight`/`whiskerLeft` of `Iso.hom_inv_id`). The three
instances: C-level `(C'_P, C'_S, C'_R)`, box level `(Q ⊗ 1_P, N ⊗ 1_S, M ⊗ 1_R)`, E-level `(E'_R, E'_P, E'_S)`, each whiskered by the
prefix word and the suffix word of the intrinsic swaps. ∎ -/
theorem stbs_level_weak :
    (stbs_srcWord_rebracket X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫
        (Bicategory.associator (stbs_botWord Z X Y) (stbs_botWord X Y Z) (f ⊗ₘ (g ⊗ₘ h))).hom ≫
        stbs_botWord Z X Y ◁ (stbs_botNat f g h).inv ≫
        (Bicategory.associator (stbs_botWord Z X Y) (h ⊗ₘ (f ⊗ₘ g)) (stbs_botWord X' Y' Z')).inv ≫
        (stbs_botNat h f g).inv ▷ stbs_botWord X' Y' Z' ≫
        (Bicategory.associator (g ⊗ₘ (h ⊗ₘ f)) (stbs_botWord Z' X' Y') (stbs_botWord X' Y' Z')).hom ≫
        (g ⊗ₘ (h ⊗ₘ f)) ◁ (stbs_srcWord_rebracket X' Y' Z').hom =
      (threeBlockXiIsoA X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h)) ≫ (stbs_tgtNat g h f).inv ≫
        (g ⊗ₘ (h ⊗ₘ f)) ◁ (threeBlockXiIsoA X' Y' Z').inv := by
  rw [stbs_tgtNat_inv, ← stbs_srcNat_eq_botNat_paste_weak]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, compNat, Category.assoc]
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    ← whiskerLeft_comp (g ⊗ₘ (h ⊗ₘ f)) (threeBlockXiIsoA X' Y' Z').hom, Iso.hom_inv_id,
    Bicategory.whiskerLeft_id, Category.comp_id]

end Level

end Cattrace.BraidedMonoidalBicategory
