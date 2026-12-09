import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.Gray
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideTailNat
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCells2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevCells

/-!
# MIRROR — The pentRev pair `pentagonInvPairMirror` is natural: the k15 transports of the evaluation link

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of et's
`PentagonInvPairNatural` (7c8b0dfd), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; KIT MODULE (ThreeBlockCells): `pentagonInvPair ↦ pentagonInvPairMirror`, the slots reversed (natural₁ ↔ natural₄, natural₂ ↔ natural₃ in content; the names keep et's index as `…Mirror_natural_i` = the mirror of his lemma i); declarations whose directional twin et already wrote are cited).
The Lean text is authoritative; the paragraph below is et's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

Toolkit module for `lem_three_block_openings_eval_link` (node `lem_three_block_s2_cells`; design CANONICAL_FORMS.md v3.4 §3 row 3;
rightB's EVAL_LINK_PLAN.md §5a, the lead's order of 2026-11-14): the pentRev cell `pentagonInvPairMirror X Y Z W : U_X ⊗ a_{Y,Z,W} ≅
a_{X,Y⊗Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` (`ShadowRearrangement`; k15 of `kappaMirror`) is **natural in its four
strands**. The two routes of the link read k15 at different arguments — the top route `pentagonInvPairMirror R' R P' P` after the closing word
`blockCloseMirror dS P : (P ⊗ S') ⊗ S ⟶ P` has acted, `topTailShift` at the compound `(P ⊗ S') ⊗ S` (4th slot); the bottom route
`pentagonInvPairMirror R' R S' S` against `botTailShift`'s `pentagonInvPairMirror R' ((R ⊗ P') ⊗ P) S' S` (2nd slot) — so the link needs the
naturality of the cell along a 1-cell in the 4th, resp. 2nd slot, with the unit constraints of `⊗` read in the forms of the chains.

* `pentagonInvPair_isModif f g h k`: the modification axiom of `pentagonInvPairMirror` at any 1-cell `(f, g, h, k)`, from `pentInvSrcNat`
  (`whiskerNatRight f (assocInvNat g h k)`) to `pentInvTgtNat` (the pasting of the four letters' squares) — letter by letter of the
  definition, with `assocUnit_isModif`, `IsModif.mapId/map₂/mapComp` and `pentRev_isModif_weak` (`ModificationAxioms`).
* **4th slot** (`f : W ⟶ W'`): `pentagonInvPair_natural₄`, `(U_X ⊗ (U_{Y⊗Z} ⊗ f)) ◁ pentagonInvPairMirror X Y Z W' ≫ pentTgt₄ = pentSrc₄ ≫
  pentagonInvPairMirror X Y Z W ▷ (U_X ⊗ (U_Y ⊗ (U_Z ⊗ f)))`, with `pentSrc₄` = `tensorLeftComp ≫ U_X ⊗ k16Gen⁻¹ ≫ tensorLeftComp⁻¹` and
  `pentTgt₄` = the letters `assocNatFirst X (Y⊗Z) f` (`a_{X,Y⊗Z,−}` along `f`, with `tensorIdRight`), `(interchanger (assoc X Y Z) f)⁻¹`
  (`U ⊗ f` past `a ⊗ U`), `(k16Gen (X⊗Y) Z f)⁻¹`, `(k16Gen X Y (U_Z ⊗ f))⁻¹`, each whiskered in place (`pentTgt₄_eq`).
* **2nd slot** (`g : V ⟶ V'`): `pentagonInvPair_natural₂`, `(U_X ⊗ ((g ⊗ U_Z) ⊗ U_W)) ◁ pentagonInvPairMirror X V' Z W ≫ pentTgt₂ = pentSrc₂ ≫
  pentagonInvPairMirror X V Z W ▷ (U_X ⊗ (g ⊗ U_{Z⊗W}))`, with `pentSrc₂` = `tensorLeftComp ≫ U_X ⊗ assocInvNatLast g Z W ≫ tensorLeftComp⁻¹` and
  `pentTgt₂` = the letters `(k8MirrorGen X (g ⊗ U_Z) W)⁻¹`, `k8MirrorGenRight X g Z W` (`k8MirrorGen X g Z` under `− ⊗ U_W`), `assocInvNatLast (U_X ⊗ g) Z W`,
  `assocInvNat (𝟙 X) g (𝟙 (Z ⊗ W))` (`pentTgt₂_eq`).
* The unfolding lemmas `pentSrc₄_eq`, `pentTgt₄_eq`, `pentSrc₂_eq`, `pentTgt₂_eq` give the four cells as plain `≫`-chains of their
  component cells; `pentSrc₄_eq_whiskerNatLeft`, `pentSrc₂_eq_whiskerNatLeft`, `k8MirrorGenRight_eq_whiskerNatRight` identify them with the
  naturality squares. The codomain of `pentTgt₄`/`pentTgt₂` is `(a ⊙ (a ⊗ U) ⊙ a ⊙ a) ⊙ (U ⊗ …)`, the shape of a modification square.

Both bricks are the generic axiom at `(U_X, U_Y, U_Z, f)`, resp. `(U_X, g, U_Z, U_W)`, read through the unit constraints of `⊗`:
`assocNat_id_id_id_conj` (the unit axiom of `a` at three identities, `SlotRemovalSteps.assocInvNat_id_id_id` in the weak class),
the naturality of `assocInvNat`/`assocNat` in the unit 2-cells `ι` (`StrongTrans.naturality_naturality_iso`), and the `IsModif`/`compNat`
calculus (`ComponentModification`, `SlotUnitForms`). Binder `MonoidalBicategoryWeak` (`pentagonInvPairMirror`'s; the Struct-level cells under
`MonoidalBicategoryStruct`); no cast, no `sorry`. Namespace `Cattrace.MonoidalBicategory` (the toolkit's). G2 hand et, 2026-11-14.
-/

universe w v u u₂ w₂ v₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

-- the mirror of `assocInvNatLast` is the library's `assocNatFirst`: cited, not re-stated.

-- the mirror of `assocNatFirst` is the library's `assocInvNatLast`: cited, not re-stated.

/-- Mirror of `tensor_map₂Iso_prod_symm_refl` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗` applied to the pair `(e⁻¹, 𝟙 k)` is the inverse of `⊗` applied to `(e, 𝟙 k)`. -/
theorem tensor_map₂Iso_prod_symm_refl_mirror {X X' Y Y' : B} {a a' : X ⟶ X'} (e : a ≅ a') (k : Y ⟶ Y') :
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl k) e : (k ×ₘ a) ≅ (k ×ₘ a'))).symm =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl k) e.symm : (k ×ₘ a') ≅ (k ×ₘ a)) :=
  Iso.ext rfl

/-- Mirror of `k16Gen_symm_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k16Gen` read backwards: the unit constraint `tensorIdRight` undone in front of `a_{X,Y,V'}`, then the naturality of `a`. -/
theorem k16GenMirror_symm_eq (X Y : B) {V V' : B} (E : V ⟶ V') :
    (k6Gen E Y X).symm =
      whiskerRightIso (tensorIdRight E Y X).symm (assocInv V' Y X) ≪≫ assocInvNat E (𝟙 Y) (𝟙 X) := by
  ext
  simp [k6Gen]

/-- Mirror of `k8Gen_symm` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k8MirrorGen` read backwards is the naturality cell of `a` at `(U_Z, f, U_W)` itself. -/
theorem k8GenMirror_symm (Z : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    (k8MirrorGen W f Z).symm =
      assocNat (𝟙 W) f (𝟙 Z) :=
  Iso.symm_symm_eq _

/-- Mirror of `k8GenRight` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k8MirrorGen X g Z` read backwards, under `− ⊗ U_W`: the tensorator `tensorLeftComp`, `a_{(U_X, g, U_Z)} ⊗ 𝟙`, the tensorator back —
`(U_X ⊗ (g ⊗ U_Z)) ⊗ U_W ⊙ (a_{X,V',Z} ⊗ U_W) ≅ (a_{X,V,Z} ⊗ U_W) ⊙ (((U_X ⊗ g) ⊗ U_Z) ⊗ U_W)`. -/
def k8GenRightMirror (X : B) {V V' : B} (g : V ⟶ V') (Z W : B) :
    (𝟙 W ⊗ₘ ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ assoc Z V' X) ≅
      (𝟙 W ⊗ₘ assoc Z V X) ≫ (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ (g ⊗ₘ 𝟙 X))) :=
  tensorLeftComp W ((𝟙 Z ⊗ₘ g) ⊗ₘ 𝟙 X) (assoc Z V' X) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (k8MirrorGen Z g X).symm) ≪≫ (tensorLeftComp W (assoc Z V X) (𝟙 Z ⊗ₘ (g ⊗ₘ 𝟙 X))).symm

/-- Mirror of `k8GenRight_eq_whiskerNatRight` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k8MirrorGenRightMirror` is the naturality square `whiskerNatLeft (assocNat (𝟙 X) g (𝟙 Z)) (𝟙 W)` (`λ_ (𝟙 W) = ρ_ (𝟙 W)`). -/
theorem k8GenRightMirror_eq_whiskerNatRight (X : B) {V V' : B} (g : V ⟶ V') (Z W : B) :
    k8GenRightMirror X g Z W =
      whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z) g (𝟙 X)) := by
  ext
  simp only [k8GenRightMirror, k8MirrorGen, tensorLeftComp, whiskerNatLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Iso.symm_symm_eq]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `pentInvSrcNat` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The naturality square of the source `U_X ⊗ a_{Y,Z,W}` of `pentagonInvPairMirror` at the 1-cell `(f, g, h, k)`: `U ⊗ a` is the
transformation `⊗ ∘ (1 × a)`, so the square is `whiskerNatRight f (assocInvNat g h k)`. -/
abbrev pentInvSrcNatMirror {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    ((k ⊗ₘ (h ⊗ₘ g)) ⊗ₘ f) ≫ (assocInv W' Z' Y' ⊗ₘ 𝟙 X') ≅
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (((k ⊗ₘ h) ⊗ₘ g) ⊗ₘ f) :=
  whiskerNatRight (assocInvNat k h g) f

/-- Mirror of `pentInvTgtNat` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The naturality square of the target `a_{X,Y⊗Z,W} ⊙ (a_{X,Y,Z} ⊗ U_W) ⊙ a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}` of `pentagonInvPairMirror` at
`(f, g, h, k)`: the pasting (`compNat`) of the four letters' squares. -/
abbrev pentInvTgtNatMirror {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    ((k ⊗ₘ (h ⊗ₘ g)) ⊗ₘ f) ≫ (assoc W' (Z' ⊗ Y') X' ≫ (𝟙 W' ⊗ₘ assoc Z' Y' X') ≫ assocInv W' Z' (Y' ⊗ X') ≫ assocInv (W' ⊗ Z') Y' X') ≅
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ≫ (((k ⊗ₘ h) ⊗ₘ g) ⊗ₘ f) :=
  compNat (assocNat k (h ⊗ₘ g) f) (compNat (whiskerNatLeft k (assocNat h g f)) (compNat (assocInvNat k h (g ⊗ₘ f)) (assocInvNat (k ⊗ₘ h) g f)))

/-- The source square of the reversed pentagonator `pentRev X Y Z W` along `(f, g, h, k)`: the naturality of
`(U ⊗ a•) ⊙ a• ⊙ (a• ⊗ U)`, the mirror of Struct's `pentSrcNat` (`pentSrcNat f g h k ↦ pentRevSrcNat k h g f`). An abbreviation, so that
`pentRev_isModif'` (whose squares are written out) applies to statements that name it. Hand-written for the mirror of et's
`PentagonInvPairNatural` (DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes`). -/
abbrev pentRevSrcNat {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    (f ⊗ₘ (g ⊗ₘ (h ⊗ₘ k))) ≫ ((𝟙 X' ⊗ₘ assocInv Y' Z' W') ≫ assocInv X' (Y' ⊗ Z') W' ≫ (assocInv X' Y' Z' ⊗ₘ 𝟙 W')) ≅
      ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W)) ≫ (((f ⊗ₘ g) ⊗ₘ h) ⊗ₘ k) :=
  compNat (whiskerNatLeft f (assocInvNat g h k)) (compNat (assocInvNat f (g ⊗ₘ h) k) (whiskerNatRight (assocInvNat f g h) k))

/-- The target square of the reversed pentagonator `pentRev X Y Z W` along `(f, g, h, k)`: the naturality of `a• ⊙ a•`, the mirror of
Struct's `pentTgtNat` (`pentTgtNat f g h k ↦ pentRevTgtNat k h g f`). An abbreviation, as `pentRevSrcNat`. -/
abbrev pentRevTgtNat {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    (f ⊗ₘ (g ⊗ₘ (h ⊗ₘ k))) ≫ (assocInv X' Y' (Z' ⊗ W') ≫ assocInv (X' ⊗ Y') Z' W') ≅
      (assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W) ≫ (((f ⊗ₘ g) ⊗ₘ h) ⊗ₘ k) :=
  compNat (assocInvNat f g (h ⊗ₘ k)) (assocInvNat (f ⊗ₘ g) h k)

/-- Mirror of `pentagonInvPair_isModif` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **`pentagonInvPairMirror` is an invertible modification**: its components satisfy the modification axiom at every 1-cell
`(f, g, h, k)`, from `pentInvSrcNatMirror` to `pentInvTgtNatMirror`. Letter by letter of its definition: the unitor, the counit `ε_a` at
`(X, Y⊗Z, W)` (`assocUnit_isModif`), the associator, and under `a_{X,Y⊗Z,W}`: the unitor, the unit constraint `ι` of `⊗`
(`IsModif.mapId`), `⊗` applied to `(ε_a⁻¹ at (X,Y,Z), 𝟙)` (`IsModif.map₂` of the product squares), the tensorator
(`IsModif.map₂` of `(𝟙, λ⁻¹)` and `IsModif.mapComp`), the associator, and the pentRev (`pentRev_isModif_weak`). -/
theorem pentagonInvPairMirror_isModif {X X' Y Y' Z Z' W W' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W ⟶ W') :
    IsModif (pentInvSrcNatMirror f g h k) (pentInvTgtNatMirror f g h k) (pentagonInvPairMirror W' Z' Y' X').hom (pentagonInvPairMirror W Z Y X).hom := by
  have qQ : IsModif (compNat (assocInvNat k (h ⊗ₘ g) f) (pentInvSrcNatMirror f g h k)) (compNat (whiskerNatLeft k (assocNat h g f)) (pentRevTgtNat k h g f)) ((λ_ _).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (W', (Z' ⊗ Y') ⊗ X')).symm _ ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W')) (Pseudofunctor.AdjEquiv.unitApp (assocEquiv B) (Z', Y', X')))) _ ≪≫ whiskerRightIso (tensorLeftComp W' (assoc Z' Y' X') (assocInv Z' Y' X')).symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 W' ⊗ₘ assoc Z' Y' X') (pentRev W' Z' Y' X')).hom ((λ_ _).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (W, (Z ⊗ Y) ⊗ X)).symm _ ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (Pseudofunctor.AdjEquiv.unitApp (assocEquiv B) (Z, Y, X)))) _ ≪≫ whiskerRightIso (tensorLeftComp W (assoc Z Y X) (assocInv Z Y X)).symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ assoc Z Y X) (pentRev W Z Y X)).hom := by
    have hm : IsModif (postNat (tensorFun B) (Iso.prod (compNat (idNat k) (idNat k)) (compNat (assocNat h g f) (assocInvNat h g f)) : (k ×ₘ ((h ⊗ₘ g) ⊗ₘ f)) ≫ ((𝟙 W' ≫ 𝟙 W') ×ₘ (assoc Z' Y' X' ≫ assocInv Z' Y' X')) ≅ ((𝟙 W ≫ 𝟙 W) ×ₘ (assoc Z Y X ≫ assocInv Z Y X)) ≫ (k ×ₘ ((h ⊗ₘ g) ⊗ₘ f)))) (compNat (postNat (tensorFun B) (Iso.prod (idNat k) (assocNat h g f) : (k ×ₘ ((h ⊗ₘ g) ⊗ₘ f)) ≫ (𝟙 W' ×ₘ assoc Z' Y' X') ≅ (𝟙 W ×ₘ assoc Z Y X) ≫ (k ×ₘ (h ⊗ₘ (g ⊗ₘ f))))) (postNat (tensorFun B) (Iso.prod (idNat k) (assocInvNat h g f) : (k ×ₘ (h ⊗ₘ (g ⊗ₘ f))) ≫ (𝟙 W' ×ₘ assocInv Z' Y' X') ≅ (𝟙 W ×ₘ assocInv Z Y X) ≫ (k ×ₘ ((h ⊗ₘ g) ⊗ₘ f))))) ((tensorFun B).mapComp (𝟙 W' ×ₘ assoc Z' Y' X') (𝟙 W' ×ₘ assocInv Z' Y' X')).hom ((tensorFun B).mapComp (𝟙 W ×ₘ assoc Z Y X) (𝟙 W ×ₘ assocInv Z Y X)).hom := by
      have :=
      IsModif.mapComp (tensorFun B) (Iso.prod (idNat k) (assocNat h g f) : (k ×ₘ ((h ⊗ₘ g) ⊗ₘ f)) ≫ (𝟙 W' ×ₘ assoc Z' Y' X') ≅ (𝟙 W ×ₘ assoc Z Y X) ≫ (k ×ₘ (h ⊗ₘ (g ⊗ₘ f)))) (Iso.prod (idNat k) (assocInvNat h g f) : (k ×ₘ (h ⊗ₘ (g ⊗ₘ f))) ≫ (𝟙 W' ×ₘ assocInv Z' Y' X') ≅ (𝟙 W ×ₘ assocInv Z Y X) ≫ (k ×ₘ ((h ⊗ₘ g) ⊗ₘ f)))
      rwa [compNat_prod] at this
    refine IsModif.trans (IsModif.leftUnitor_inv _) (IsModif.trans ((IsModif.mapId (tensorFun B) (k ×ₘ ((h ⊗ₘ g) ⊗ₘ f))).symm.whiskerRight _) (IsModif.trans ((IsModif.map₂ (tensorFun B) (IsModif.prod (IsModif.id (idNat k)) (assocUnit_isModif h g f))).whiskerRight _) (IsModif.trans (((IsModif.map₂ (tensorFun B) (IsModif.prod (IsModif.leftUnitor_inv (idNat k)) (IsModif.id (compNat (assocNat h g f) (assocInvNat h g f))))).comp hm).whiskerRight _) (IsModif.trans (IsModif.associator _ _ _) ((pentRev_isModif_weak k h g f).whiskerLeft _)))))
  unfold pentagonInvPairMirror
  exact IsModif.trans (IsModif.leftUnitor_inv _) (IsModif.trans ((assocUnit_isModif k (h ⊗ₘ g) f).whiskerRight _) (IsModif.trans (IsModif.associator _ _ _) (qQ.whiskerLeft _)))

/-! ### Unit bookkeeping for the two bricks -/

-- the mirror of `unitLeftNest` is the library's `unitRightNest`: cited, not re-stated.

-- the mirror of `unitRightNest` is the library's `unitLeftNest`: cited, not re-stated.

-- the mirror of `assocInvNat_id_id_id_conj` is the library's `assocNat_id_id_id_conj`: cited, not re-stated.

/-- Mirror of `interchanger_symm_eq_postNat` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The interchanger `Σ_{g,k}` read backwards is `⊗` applied to the product square `(l_g ; r_g⁻¹, r_k ; l_k⁻¹)`
(`interchanger` is `χ⁻¹ ; ⊗(r ; l⁻¹, l ; r⁻¹) ; χ`). -/
theorem interchanger_symm_eq_postNat_mirror {X X' Y Y' : B} (g : X ⟶ X') (k : Y ⟶ Y') :
    (interchanger k g) =
      postNat (tensorFun B) (Iso.prod (ρ_ k ≪≫ (λ_ k).symm) (λ_ g ≪≫ (ρ_ g).symm) : (k ×ₘ 𝟙 X) ≫ (𝟙 Y' ×ₘ g) ≅ (𝟙 Y ×ₘ g) ≫ (k ×ₘ 𝟙 X')) := by
  ext
  simp only [interchanger, postNat_hom, Iso.symm_hom, Iso.trans_hom, Iso.prod_hom, PrelaxFunctor.map₂Iso_hom]

end Weak

section ProdConj

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Mirror of `prod_conj_fst` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). A product square whose first component is a square conjugated by two isomorphisms `φ`, `φ'` of its upper-left and
lower-right sides is the plain product square conjugated by the pairs `(φ, 𝟙)`, `(φ', 𝟙)`. -/
theorem prod_conj_fst_mirror {P Q R S : C} {x₀ x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y₀ y : S ⟶ R} (φ : x₀ ≅ x) (n : x ≫ s ≅ t ≫ y) (φ' : y₀ ≅ y) {P₂ Q₂ R₂ S₂ : D} {x₂ : P₂ ⟶ Q₂} {s₂ : Q₂ ⟶ R₂} {t₂ : P₂ ⟶ S₂} {y₂ : S₂ ⟶ R₂} (m : x₂ ≫ s₂ ≅ t₂ ≫ y₂) :
    (Iso.prod m (whiskerRightIso φ s ≪≫ n ≪≫ whiskerLeftIso t φ'.symm) : (x₂ ×ₘ x₀) ≫ (s₂ ×ₘ s) ≅ (t₂ ×ₘ t) ≫ (y₂ ×ₘ y₀)) =
      whiskerRightIso (Iso.prod (Iso.refl x₂) φ) (s₂ ×ₘ s) ≪≫ (Iso.prod m n : (x₂ ×ₘ x) ≫ (s₂ ×ₘ s) ≅ (t₂ ×ₘ t) ≫ (y₂ ×ₘ y)) ≪≫ whiskerLeftIso (t₂ ×ₘ t) (Iso.prod (Iso.refl y₂) φ'.symm) := by
  ext <;> simp

-- the mirror of `prodSq_whiskerRight_snd` is the library's `prodSq_whiskerRight_fst`: cited, not re-stated.

/-- Mirror of `prodSq_whiskerLeft_snd` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). A whiskering of a product square by a pair `(𝟙, φ)` on its lower-right side is the whiskering of its second component. -/
theorem prodSq_whiskerLeft_fst {P Q R S : C} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y) {P₂ Q₂ R₂ S₂ : D} {x₂ : P₂ ⟶ Q₂} {s₂ : Q₂ ⟶ R₂} {t₂ : P₂ ⟶ S₂} {y₂ y₂' : S₂ ⟶ R₂} (m : x₂ ≫ s₂ ≅ t₂ ≫ y₂) (φ : y₂ ≅ y₂') :
    (Iso.prod m n : (x₂ ×ₘ x) ≫ (s₂ ×ₘ s) ≅ (t₂ ×ₘ t) ≫ (y₂ ×ₘ y)) ≪≫ whiskerLeftIso (t₂ ×ₘ t) (Iso.prod φ (Iso.refl y)) =
      (Iso.prod (m ≪≫ whiskerLeftIso t₂ φ) n : (x₂ ×ₘ x) ≫ (s₂ ×ₘ s) ≅ (t₂ ×ₘ t) ≫ (y₂' ×ₘ y)) := by
  ext <;> simp

end ProdConj

section WhiskerCancel

variable {C : Type u} [Bicategory.{w, v} C]

-- `whiskerRightIso_self_symm_trans` is its own mirror (no tensor factor in its statement): cited from `PentagonInvPairNatural`, not re-stated.

end WhiskerCancel

section Weak2

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `whiskerNatRight_assocInvNat_id_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a_{(U_X,U_Y,U_Z)} ⊗ U` whiskered by `f` (the second letter of `pentInvTgtNatMirror` at `(U_X, U_Y, U_Z, f)`) is the interchanger
`Σ_{a,f}⁻¹` conjugated by the nested unit constraints tensored with `f`. -/
theorem whiskerNatRightMirror_assocInvNat_id_eq (X Y Z : B) {W W' : B} (f : W ⟶ W') :
    whiskerNatLeft f (assocNat (𝟙 Z) (𝟙 Y) (𝟙 X)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitRightNest Z Y X))) (𝟙 W' ⊗ₘ assoc Z Y X) ≪≫ (interchanger f (assoc Z Y X)) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ assoc Z Y X) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitLeftNest Z Y X).symm)) := by
  rw [whiskerNatLeft_eq_postNat, assocNat_id_id_id_conj, interchanger_symm_eq_postNat_mirror, prod_conj_fst_mirror, ← postNat_whiskerRight, ← postNat_whiskerLeft]

/-! ### The 4th-slot brick -/

section Brick4

variable (X Y Z : B) {W W' : B} (f : W ⟶ W')

/-- Mirror of `assocInvNat_id_unitNest_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a_{(U_X, U_{Y⊗Z}, f)}` through `a_{(U_X, U_Y ⊗ U_Z, f)}`: the naturality of the naturality cell of `a` in the 2-cell
`ι_{Y,Z} : U_Y ⊗ U_Z ≅ U_{Y⊗Z}` of its middle strand (`StrongTrans.naturality_naturality_iso`). -/
theorem assocInvNatMirror_id_unitNest_eq :
    assocNat f (𝟙 (Z ⊗ Y)) (𝟙 X) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight f Z Y).symm (Iso.refl (𝟙 X)))) (assoc W' (Z ⊗ Y) X) ≪≫ assocNat f (𝟙 Z ⊗ₘ 𝟙 Y) (𝟙 X) ≪≫ whiskerLeftIso (assoc W (Z ⊗ Y) X) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (Z, Y)) (Iso.refl (𝟙 X)))))) :=
  (assocEquiv B).hom.naturality_naturality_iso (Iso.prod (Iso.refl f) (Iso.prod ((tensorFun B).mapId (Z, Y)) (Iso.refl (𝟙 X))) : (f ×ₘ ((𝟙 Z ⊗ₘ 𝟙 Y) ×ₘ 𝟙 X)) ≅ (f ×ₘ (𝟙 (Z ⊗ Y) ×ₘ 𝟙 X)))

/-- Mirror of `assocTarget_map₂Iso_mapId_refl_refl` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The unit constraint `ι_{X,Y}` paired with identities, carried through `assocSource = ⊗ ∘ (1 × ⊗)`, is `tensorIdRight X Y (𝟙 Z ⊗ₘ f)`
(`⊗` applied to `(𝟙, 𝟙)` is the identity: `map₂_id`). -/
theorem assocTargetMirror_map₂Iso_mapId_refl_refl :
    (assocSource B (tensorFun B)).map₂Iso (Iso.prod (Iso.refl f) (Iso.prod (Iso.refl (𝟙 Z)) ((tensorFun B).mapId (Y, X))) : (f ×ₘ (𝟙 Z ×ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ≅ (f ×ₘ (𝟙 Z ×ₘ 𝟙 (Y ⊗ X)))) =
      tensorIdRight (f ⊗ₘ 𝟙 Z) Y X := by
  ext
  show (tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 (𝟙 Z) : (f ×ₘ 𝟙 Z) ⟶ (f ×ₘ 𝟙 Z)) ×ₘ ((tensorFun B).mapId (Y, X)).hom) : ((f ⊗ₘ 𝟙 Z) ×ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ⟶ ((f ⊗ₘ 𝟙 Z) ×ₘ 𝟙 (Y ⊗ X))) = _
  rw [← prod_id, PrelaxFunctor.map₂_id]
  rfl

/-- Mirror of `assocNat_unitNest_id_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a_{(U_{X⊗Y}, U_Z, f)}` through `a_{(U_X ⊗ U_Y, U_Z, f)}`: the naturality of the naturality cell of `a` in the 2-cell
`ι_{X,Y}` of its first strand. -/
theorem assocNatMirror_unitNest_id_eq :
    assocInvNat f (𝟙 Z) (𝟙 (Y ⊗ X)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (tensorIdRight (𝟙 Z) Y X))).symm (assocInv W' Z (Y ⊗ X)) ≪≫ assocInvNat f (𝟙 Z) (𝟙 Y ⊗ₘ 𝟙 X) ≪≫ whiskerLeftIso (assocInv W Z (Y ⊗ X)) (tensorIdRight (f ⊗ₘ 𝟙 Z) Y X) := by
  have h :=
      (assocEquiv B).inv.naturality_naturality_iso (Iso.prod (Iso.refl f) (Iso.prod (Iso.refl (𝟙 Z)) ((tensorFun B).mapId (Y, X))) : (f ×ₘ (𝟙 Z ×ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ≅ (f ×ₘ (𝟙 Z ×ₘ 𝟙 (Y ⊗ X))))
  refine h.trans ?_
  rw [assocTargetMirror_map₂Iso_mapId_refl_refl]
  rfl

/-- Mirror of `pentSrc₄` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The source cell of the brick (EVAL_LINK_PLAN.md §5a): `U_X ⊗ (U_{Y⊗Z} ⊗ f)` through `U_X ⊗ a_{Y,Z,−}` — the tensorator
`tensorLeftComp`, `U_X ⊗ k16Gen⁻¹` (the naturality of `a` at `(U_Y, U_Z, f)` with its unit constraint), the tensorator back. -/
def pentSrc₄Mirror :
    ((f ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W' Z Y ⊗ₘ 𝟙 X) ⟶
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) :=
  (tensorRightComp (f ⊗ₘ 𝟙 (Z ⊗ Y)) (assocInv W' Z Y) X).hom ≫ (tensorFun B).map₂ ((k6Gen f Z Y).inv ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp (assocInv W Z Y) ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) X).inv

/-- Mirror of `pentSrc₄_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentSrc₄Mirror` as the plain chain of its three cells. -/
theorem pentSrc₄Mirror_eq :
    pentSrc₄Mirror X Y Z f =
      (tensorRightComp (f ⊗ₘ 𝟙 (Z ⊗ Y)) (assocInv W' Z Y) X).hom ≫ (tensorFun B).map₂ ((k6Gen f Z Y).inv ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp (assocInv W Z Y) ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) X).inv :=
  rfl

/-- Mirror of `pentSrc₄_eq_whiskerNatLeft` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentSrc₄Mirror` is the naturality square `whiskerNatRight (𝟙 X) (k16Gen Y Z f).symm` (`λ_ (𝟙 X) = ρ_ (𝟙 X)`). -/
theorem pentSrc₄Mirror_eq_whiskerNatLeft :
    pentSrc₄Mirror X Y Z f =
      (whiskerNatRight (k6Gen f Z Y).symm (𝟙 X)).hom := by
  simp only [pentSrc₄Mirror, tensorRightComp, whiskerNatRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp [Bicategory.unitors_equal])

/-- Mirror of `pentTgt₄Iso` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target square of the brick: the four letters of `pentagonInvPairMirror`'s target carried past `f` — `a_{X,Y⊗Z,−}` along `f`
in its last slot (`assocNatFirst`), the interchange of `U ⊗ f` with `a_{X,Y,Z} ⊗ U` (`interchanger`), `a_{X⊗Y,Z,−}` and
`a_{X,Y,Z⊗−}` along `f` (`k16Gen`); pasted by `compNat`. -/
def pentTgt₄IsoMirror :
    ((f ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ≫ (assoc W' (Z ⊗ Y) X ≫ (𝟙 W' ⊗ₘ assoc Z Y X) ≫ assocInv W' Z (Y ⊗ X) ≫ assocInv (W' ⊗ Z) Y X) ≅
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ≫ (((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) :=
  compNat (assocNatFirst f (Z ⊗ Y) X) (compNat (interchanger f (assoc Z Y X)) (compNat (k6Gen f Z (Y ⊗ X)).symm (k6Gen (f ⊗ₘ 𝟙 Z) Y X).symm))

/-- Mirror of `pentTgt₄` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target cell of the brick (EVAL_LINK_PLAN.md §5a): `pentTgt₄Iso.hom`. -/
def pentTgt₄Mirror :
    ((f ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ≫ (assoc W' (Z ⊗ Y) X ≫ (𝟙 W' ⊗ₘ assoc Z Y X) ≫ assocInv W' Z (Y ⊗ X) ≫ assocInv (W' ⊗ Z) Y X) ⟶
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ≫ (((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) :=
  (pentTgt₄IsoMirror X Y Z f).hom

/-- Mirror of `pentTgt₄_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentTgt₄Mirror` as the plain chain of its four letters, each whiskered in place (the associators of `B` between them). -/
theorem pentTgt₄Mirror_eq :
    pentTgt₄Mirror X Y Z f =
      (α_ _ _ _).inv ≫ (assocNatFirst f (Z ⊗ Y) X).hom ▷ _ ≫ (α_ _ _ _).hom ≫ assoc W (Z ⊗ Y) X ◁ ((α_ _ _ _).inv ≫ (interchanger f (assoc Z Y X)).hom ▷ _ ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ assoc Z Y X) ◁ ((α_ _ _ _).inv ≫ (k6Gen f Z (Y ⊗ X)).inv ▷ _ ≫ (α_ _ _ _).hom ≫ assocInv W Z (Y ⊗ X) ◁ (k6Gen (f ⊗ₘ 𝟙 Z) Y X).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv :=
  rfl

/-- Mirror of `pentSrc₄Iso_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The source square of the brick: `pentInvSrcNatMirror` at `(U_X, U_Y, U_Z, f)`, with the unit constraint `U_X ⊗ (U_{Y⊗Z} ⊗ f) ≅
U_X ⊗ ((U_Y ⊗ U_Z) ⊗ f)` in front, is `whiskerNatRight (𝟙 X) (k16Gen Y Z f).symm` (whose `hom` is `pentSrc₄Mirror`). -/
theorem pentSrc₄IsoMirror_eq :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight f Z Y).symm (Iso.refl (𝟙 X)))) (assocInv W' Z Y ⊗ₘ 𝟙 X) ≪≫ pentInvSrcNatMirror (𝟙 X) (𝟙 Y) (𝟙 Z) f =
      whiskerNatRight (k6Gen f Z Y).symm (𝟙 X) := by
  dsimp only [pentInvSrcNatMirror]
  rw [k16GenMirror_symm_eq, whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat, ← prodSq_whiskerRight_fst, ← postNat_whiskerRight]

/-- Mirror of `map₂Iso_unitLeftNest_refl` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The nested unit constraint `unitRightNest X Y Z` tensored with `f` splits into its two layers. -/
theorem map₂IsoMirror_unitLeftNest_refl :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitRightNest Z Y X)) =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (Z, Y)) (Iso.refl (𝟙 X))))) ≪≫ tensorIdRight f (Z ⊗ Y) X := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, unitRightNest, tensorIdRight, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- Mirror of `map₂Iso_unitRightNest_refl` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The nested unit constraint `unitLeftNest X Y Z` tensored with `f` splits into its two layers. -/
theorem map₂IsoMirror_unitRightNest_refl :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitLeftNest Z Y X)) =
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (tensorIdRight (𝟙 Z) Y X)) ≪≫ tensorIdRight f Z (Y ⊗ X) := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, unitLeftNest, tensorIdRight, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- Mirror of `map₂Iso_unitRightNest_symm_refl` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse nested unit constraint `unitLeftNest X Y Z` tensored with `f`, split into its two layers. -/
theorem map₂IsoMirror_unitRightNest_symm_refl :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (unitLeftNest Z Y X).symm) =
      (tensorIdRight f Z (Y ⊗ X)).symm ≪≫ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (tensorIdRight (𝟙 Z) Y X))).symm := by
  rw [← tensor_map₂Iso_prod_symm_refl_mirror, map₂IsoMirror_unitRightNest_refl, Iso.trans_symm]

/-- Mirror of `pentTgt₄Iso_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target square of the brick: `pentInvTgtNatMirror` at `(U_X, U_Y, U_Z, f)`, with the same unit constraint in front, is
`pentTgt₄IsoMirror` — the four letters with the unit constraints of `⊗` absorbed (`assocNatFirst`, `interchanger`, `k16Gen`). -/
theorem pentTgt₄IsoMirror_eq :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight f Z Y).symm (Iso.refl (𝟙 X)))) (assoc W' (Z ⊗ Y) X ≫ (𝟙 W' ⊗ₘ assoc Z Y X) ≫ assocInv W' Z (Y ⊗ X) ≫ assocInv (W' ⊗ Z) Y X) ≪≫ pentInvTgtNatMirror (𝟙 X) (𝟙 Y) (𝟙 Z) f =
      pentTgt₄IsoMirror X Y Z f := by
  dsimp only [pentInvTgtNatMirror]
  rw [pentTgt₄IsoMirror, assocNatFirst, assocInvNatMirror_id_unitNest_eq, k16GenMirror_symm_eq, k16GenMirror_symm_eq, assocNatMirror_unitNest_id_eq, whiskerNatRightMirror_assocInvNat_id_eq, map₂IsoMirror_unitLeftNest_refl, map₂IsoMirror_unitRightNest_symm_refl]
  conv_rhs => enter [2, 2, 1]; rw [← Iso.trans_assoc, ← Iso.trans_assoc]
  conv_rhs => enter [2, 2]; rw [compNat_conj_middle, whiskerRightIso_self_symm_trans, Iso.trans_assoc,
    ← compNat_whiskerRight, ← compNat_whiskerRight]
  conv_rhs => enter [2]; rw [← compNat_conj_middle, ← compNat_conj_middle, Iso.trans_assoc, ← whiskerLeftIso_trans']
  conv_rhs => enter [1]; rw [Iso.trans_assoc, Iso.trans_assoc, ← whiskerLeftIso_trans', ← Iso.trans_assoc]
  conv_rhs => rw [compNat_conj_middle]
  conv_rhs => enter [2]; rw [compNat_whiskerRight]
  conv_rhs => rw [← compNat_whiskerRight]

/-- Mirror of `pentagonInvPair_natural₄` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The k15 transport in the 4th slot** (EVAL_LINK_PLAN.md §5a): `pentagonInvPairMirror X Y Z −` is natural along `f : W ⟶ W'` — the
letter `U_X ⊗ (U_{Y⊗Z} ⊗ f)` passes `pentagonInvPairMirror X Y Z W'` by `pentSrc₄Mirror` (through the source `U_X ⊗ a`) and `pentTgt₄Mirror`
(through the four letters of the target). The modification axiom `pentagonInvPairMirror_isModif` at `(U_X, U_Y, U_Z, f)`, its two
squares read with the unit constraints of `⊗` (`pentSrc₄IsoMirror_eq`, `pentTgt₄IsoMirror_eq`). -/
theorem pentagonInvPairMirror_natural₄ :
    ((f ⊗ₘ 𝟙 (Z ⊗ Y)) ⊗ₘ 𝟙 X) ◁ (pentagonInvPairMirror W' Z Y X).hom ≫ pentTgt₄Mirror X Y Z f =
      pentSrc₄Mirror X Y Z f ≫ (pentagonInvPairMirror W Z Y X).hom ▷ (((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) := by
  have H :=
      (pentagonInvPairMirror_isModif (𝟙 X) (𝟙 Y) (𝟙 Z) f).preWhisker ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight f Z Y).symm (Iso.refl (𝟙 X))))
  rw [pentSrc₄IsoMirror_eq, pentTgt₄IsoMirror_eq] at H
  rw [pentSrc₄Mirror_eq_whiskerNatLeft]
  exact H

end Brick4

/-! ### The 2nd-slot brick -/

section Brick2

variable (X : B) {V V' : B} (g : V ⟶ V') (Z W : B)

/-- Mirror of `assocSource_map₂Iso_refl_refl_mapId` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The pair of identities on `(U_X, g)` with the unit constraint `ι_{Z,W}`, carried through `assocTarget = ⊗ ∘ (⊗ × 1)`, is
`tensorIdLeft (𝟙 X ⊗ₘ g) Z W` (`⊗` applied to `(𝟙, 𝟙)` is the identity: `map₂_id`). -/
theorem assocSourceMirror_map₂Iso_refl_refl_mapId :
    (assocTarget B (tensorFun B)).map₂Iso (Iso.prod ((tensorFun B).mapId (W, Z)) (Iso.prod (Iso.refl g) (Iso.refl (𝟙 X))) : ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ (g ×ₘ 𝟙 X)) ≅ (𝟙 (W ⊗ Z) ×ₘ (g ×ₘ 𝟙 X))) =
      tensorIdLeft W Z (g ⊗ₘ 𝟙 X) := by
  ext
  show (tensorFun B).map₂ ((((tensorFun B).mapId (W, Z)).hom ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ 𝟙 (𝟙 X) : (g ×ₘ 𝟙 X) ⟶ (g ×ₘ 𝟙 X))) : ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ (g ⊗ₘ 𝟙 X)) ⟶ (𝟙 (W ⊗ Z) ×ₘ (g ⊗ₘ 𝟙 X))) = _
  rw [← prod_id, PrelaxFunctor.map₂_id]
  rfl

/-- Mirror of `assocNat_id_id_unitNest_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a_{(U_X, g, U_{Z⊗W})}` through `a_{(U_X, g, U_Z ⊗ U_W)}`: the naturality of the naturality cell of `a` in the 2-cell `ι_{Z,W}`
of its last strand. -/
theorem assocNatMirror_id_id_unitNest_eq :
    assocInvNat (𝟙 (W ⊗ Z)) g (𝟙 X) =
      whiskerRightIso (tensorIdLeft W Z (g ⊗ₘ 𝟙 X)).symm (assocInv (W ⊗ Z) V' X) ≪≫ assocInvNat (𝟙 W ⊗ₘ 𝟙 Z) g (𝟙 X) ≪≫ whiskerLeftIso (assocInv (W ⊗ Z) V X) ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft W Z g) (Iso.refl (𝟙 X)))) := by
  have h :=
      (assocEquiv B).inv.naturality_naturality_iso (Iso.prod ((tensorFun B).mapId (W, Z)) (Iso.prod (Iso.refl g) (Iso.refl (𝟙 X))) : ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ (g ×ₘ 𝟙 X)) ≅ (𝟙 (W ⊗ Z) ×ₘ (g ×ₘ 𝟙 X)))
  refine h.trans ?_
  rw [← assocSourceMirror_map₂Iso_refl_refl_mapId]
  rfl

/-- Mirror of `pentSrc₂` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The source cell of the brick (EVAL_LINK_PLAN.md §5a): `U_X ⊗ ((g ⊗ U_Z) ⊗ U_W)` through `U_X ⊗ a_{−,Z,W}` — the tensorator
`tensorLeftComp`, `U_X ⊗ assocInvNatLast` (the naturality of `a` at `(g, U_Z, U_W)` with its unit constraint), the tensorator back. -/
def pentSrc₂Mirror :
    ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ g)) ⊗ₘ 𝟙 X) ≫ (assocInv W Z V' ⊗ₘ 𝟙 X) ⟶
      (assocInv W Z V ⊗ₘ 𝟙 X) ≫ ((𝟙 (W ⊗ Z) ⊗ₘ g) ⊗ₘ 𝟙 X) :=
  (tensorRightComp (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ g)) (assocInv W Z V') X).hom ≫ (tensorFun B).map₂ ((assocInvNatLast W Z g).hom ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp (assocInv W Z V) (𝟙 (W ⊗ Z) ⊗ₘ g) X).inv

/-- Mirror of `pentSrc₂_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentSrc₂Mirror` as the plain chain of its three cells. -/
theorem pentSrc₂Mirror_eq :
    pentSrc₂Mirror X g Z W =
      (tensorRightComp (𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ g)) (assocInv W Z V') X).hom ≫ (tensorFun B).map₂ ((assocInvNatLast W Z g).hom ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp (assocInv W Z V) (𝟙 (W ⊗ Z) ⊗ₘ g) X).inv :=
  rfl

/-- Mirror of `pentSrc₂_eq_whiskerNatLeft` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentSrc₂Mirror` is the naturality square `whiskerNatRight (𝟙 X) (assocInvNatLast g Z W)`. -/
theorem pentSrc₂Mirror_eq_whiskerNatLeft :
    pentSrc₂Mirror X g Z W =
      (whiskerNatRight (assocInvNatLast W Z g) (𝟙 X)).hom := by
  simp only [pentSrc₂Mirror, tensorRightComp, whiskerNatRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp [Bicategory.unitors_equal])

/-- Mirror of `pentSrc₂Iso_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The source square of the brick: `pentInvSrcNatMirror` at `(U_X, g, U_Z, U_W)` followed by the unit constraint
`U_X ⊗ (g ⊗ (U_Z ⊗ U_W)) ≅ U_X ⊗ (g ⊗ U_{Z⊗W})` is `whiskerNatRight (𝟙 X) (assocInvNatLast g Z W)` (whose `hom` is `pentSrc₂Mirror`). -/
theorem pentSrc₂IsoMirror_eq :
    pentInvSrcNatMirror (𝟙 X) g (𝟙 Z) (𝟙 W) ≪≫ whiskerLeftIso (assocInv W Z V ⊗ₘ 𝟙 X) ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft W Z g) (Iso.refl (𝟙 X)))) =
      whiskerNatRight (assocInvNatLast W Z g) (𝟙 X) := by
  dsimp only [pentInvSrcNatMirror]
  rw [assocInvNatLast, whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat, ← prodSq_whiskerLeft_fst, ← postNat_whiskerLeft]

/-- Mirror of `pentTgt₂Iso` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target square of the brick: the four letters of `pentagonInvPairMirror`'s target carried past `g` — `a_{X,−,W}` along `g ⊗ U_Z`
(`k8MirrorGen`), `a_{X,−,Z} ⊗ U_W` along `g` (`k8MirrorGenRightMirror`), `a_{−,Z,W}` along `U_X ⊗ g` (`assocInvNatLast`), `a_{X,−,Z⊗W}` along `g`
(`assocInvNat`); pasted by `compNat`. -/
def pentTgt₂IsoMirror :
    ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ g)) ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ V') X ≫ (𝟙 W ⊗ₘ assoc Z V' X) ≫ assocInv W Z (V' ⊗ X) ≫ assocInv (W ⊗ Z) V' X) ≅
      (assoc W (Z ⊗ V) X ≫ (𝟙 W ⊗ₘ assoc Z V X) ≫ assocInv W Z (V ⊗ X) ≫ assocInv (W ⊗ Z) V X) ≫ ((𝟙 (W ⊗ Z) ⊗ₘ g) ⊗ₘ 𝟙 X) :=
  compNat (k8MirrorGen W (𝟙 Z ⊗ₘ g) X).symm (compNat (k8GenRightMirror X g Z W) (compNat (assocInvNatLast W Z (g ⊗ₘ 𝟙 X)) (assocInvNat (𝟙 (W ⊗ Z)) g (𝟙 X))))

/-- Mirror of `pentTgt₂` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target cell of the brick (EVAL_LINK_PLAN.md §5a): `pentTgt₂Iso.hom`. -/
def pentTgt₂Mirror :
    ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ g)) ⊗ₘ 𝟙 X) ≫ (assoc W (Z ⊗ V') X ≫ (𝟙 W ⊗ₘ assoc Z V' X) ≫ assocInv W Z (V' ⊗ X) ≫ assocInv (W ⊗ Z) V' X) ⟶
      (assoc W (Z ⊗ V) X ≫ (𝟙 W ⊗ₘ assoc Z V X) ≫ assocInv W Z (V ⊗ X) ≫ assocInv (W ⊗ Z) V X) ≫ ((𝟙 (W ⊗ Z) ⊗ₘ g) ⊗ₘ 𝟙 X) :=
  (pentTgt₂IsoMirror X g Z W).hom

/-- Mirror of `pentTgt₂_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentTgt₂Mirror` as the plain chain of its four letters, each whiskered in place (the associators of `B` between them). -/
theorem pentTgt₂Mirror_eq :
    pentTgt₂Mirror X g Z W =
      (α_ _ _ _).inv ≫ (k8MirrorGen W (𝟙 Z ⊗ₘ g) X).inv ▷ _ ≫ (α_ _ _ _).hom ≫ assoc W (Z ⊗ V) X ◁ ((α_ _ _ _).inv ≫ (k8GenRightMirror X g Z W).hom ▷ _ ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ assoc Z V X) ◁ ((α_ _ _ _).inv ≫ (assocInvNatLast W Z (g ⊗ₘ 𝟙 X)).hom ▷ _ ≫ (α_ _ _ _).hom ≫ assocInv W Z (V ⊗ X) ◁ (assocInvNat (𝟙 (W ⊗ Z)) g (𝟙 X)).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv :=
  rfl

/-- Mirror of `pentTgt₂Iso_eq` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target square of the brick: `pentInvTgtNatMirror` at `(U_X, g, U_Z, U_W)` followed by the same unit constraint is `pentTgt₂IsoMirror`
— the four letters with the unit constraints of `⊗` absorbed (`k8MirrorGen`, `k8MirrorGenRightMirror`, `assocInvNatLast`, `assocInvNat`). -/
theorem pentTgt₂IsoMirror_eq :
    pentInvTgtNatMirror (𝟙 X) g (𝟙 Z) (𝟙 W) ≪≫ whiskerLeftIso (assoc W (Z ⊗ V) X ≫ (𝟙 W ⊗ₘ assoc Z V X) ≫ assocInv W Z (V ⊗ X) ≫ assocInv (W ⊗ Z) V X) ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft W Z g) (Iso.refl (𝟙 X)))) =
      pentTgt₂IsoMirror X g Z W := by
  dsimp only [pentInvTgtNatMirror]
  rw [pentTgt₂IsoMirror, k8GenMirror_symm, k8GenRightMirror_eq_whiskerNatRight, assocInvNatLast, assocNatMirror_id_id_unitNest_eq]
  conv_rhs => enter [2, 2]; rw [compNat_conj_middle, whiskerRightIso_self_symm_trans, ← compNat_whiskerLeft]
  conv_rhs => enter [2]; rw [← compNat_whiskerLeft]
  conv_rhs => rw [← compNat_whiskerLeft]

/-- Mirror of `pentagonInvPair_natural₂` (`PentagonInvPairNatural`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The k15 transport in the 2nd slot** (EVAL_LINK_PLAN.md §5a): `pentagonInvPairMirror X − Z W` is natural along `g : V ⟶ V'` — the
letter `U_X ⊗ ((g ⊗ U_Z) ⊗ U_W)` passes `pentagonInvPairMirror X V' Z W` by `pentSrc₂Mirror` (through the source `U_X ⊗ a`) and `pentTgt₂Mirror`
(through the four letters of the target). The modification axiom `pentagonInvPairMirror_isModif` at `(U_X, g, U_Z, U_W)`, its two
squares read with the unit constraint of `⊗` (`pentSrc₂IsoMirror_eq`, `pentTgt₂IsoMirror_eq`). -/
theorem pentagonInvPairMirror_natural₂ :
    ((𝟙 W ⊗ₘ (𝟙 Z ⊗ₘ g)) ⊗ₘ 𝟙 X) ◁ (pentagonInvPairMirror W Z V' X).hom ≫ pentTgt₂Mirror X g Z W =
      pentSrc₂Mirror X g Z W ≫ (pentagonInvPairMirror W Z V X).hom ▷ ((𝟙 (W ⊗ Z) ⊗ₘ g) ⊗ₘ 𝟙 X) := by
  have H :=
      (pentagonInvPairMirror_isModif (𝟙 X) g (𝟙 Z) (𝟙 W)).postWhisker ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft W Z g) (Iso.refl (𝟙 X))))
  rw [pentSrc₂IsoMirror_eq, pentTgt₂IsoMirror_eq] at H
  rw [pentSrc₂Mirror_eq_whiskerNatLeft]
  exact H

end Brick2

end Weak2

end Cattrace.MonoidalBicategory
