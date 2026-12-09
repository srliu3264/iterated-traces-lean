import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairMirrorNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2

/-!
# MIRROR — The k15 transports in the 1st and 3rd slots: `pentagonInvPairMirror` natural along `f : X ⟶ X'` and along `h : Z ⟶ Z'`

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of et's
`PentagonInvPairNatural2` (24987905), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; KIT MODULE (ThreeBlockCells), the mirror of et's part 2 (`k6GenRight ↦ k16GenLeft`, `assocInvNatRight ↦ assocNatLeft`)).
The Lean text is authoritative; the paragraph below is et's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

The companions of `PentagonInvPairNatural` (slots 4 and 2), in the same shape family: `pentSrc₁`/`pentTgt₁`, `pentSrc₃`/`pentTgt₃`
with the letters in place, their `_eq` unfoldings, and `pentagonInvPair_natural₁`, `pentagonInvPair_natural₃` — instances of the
modification axiom `pentagonInvPair_isModif` at `(f, U, U, U)` and `(U, U, h, U)`, the squares read with the unit constraints of `⊗`
(none are needed in the 3rd slot). Consumers: the unit pentagon of the eval link's post-braid sorting (rightB, EVAL_LINK_PLAN.md §5c)
and the Boxes identity (rj; the slot→carried cells natural in the box along `u = Q ⊗ U_{P'}`, slot 1).

Also here: `k16GenLeft` (`k16Gen` in the slot `− ⊗ U_V`) and `assocInvNatRight` (`a`'s naturality under `− ⊗ U_W`), with their
`whiskerNatLeft` readings; the unit axiom `assocInvNat_id_id_id_conj` of `a` at three identities; and the naturality of `a`, `a` in a unit
constraint of `⊗` at one strand (`assocNat_unitNest_last`, `assocInvNat_unitNest_mid`). `a`'s naturality in a 2-cell of its last
strand is su's `assocNat_natural₃_weak` (KappaMirrorGenericCellsNatural). Binders: the weakest class that has the cells.
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section ProdConj

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

-- the mirror of `prodSq_whiskerRight_fst` is the library's `prodSq_whiskerRight_snd`: cited, not re-stated.

end ProdConj

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- Mirror of `tensor_map₂_prod_id_comp` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `⊗` applied to `(𝟙 f, p ≫ q)` splits (`𝟙 f ≫ 𝟙 f = 𝟙 f`). -/
theorem tensor_map₂_prod_id_comp_mirror {X X' Y Y' : B} (f : X ⟶ X') {a b c : Y ⟶ Y'} (p : a ⟶ b) (q : b ⟶ c) :
    (tensorFun B).map₂ ((p ≫ q) ×ₘ 𝟙 f : (a ×ₘ f) ⟶ (c ×ₘ f)) =
      (tensorFun B).map₂ (p ×ₘ 𝟙 f : (a ×ₘ f) ⟶ (b ×ₘ f)) ≫ (tensorFun B).map₂ (q ×ₘ 𝟙 f : (b ×ₘ f) ⟶ (c ×ₘ f)) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- Mirror of `k6GenRight` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k16Gen` in the slot `− ⊗ U_V`: `a_{−,A,A'} ⊗ U_V` along `f` — the tensorator, `⊗` applied to `(k16Gen⁻¹, 𝟙)`, the tensorator back. -/
def k16GenLeft {X X' : B} (f : X ⟶ X') (A A' V : B) :
    (𝟙 V ⊗ₘ (𝟙 (A' ⊗ A) ⊗ₘ f)) ≫ (𝟙 V ⊗ₘ assoc A' A X') ≅
      (𝟙 V ⊗ₘ assoc A' A X) ≫ (𝟙 V ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ f))) :=
  tensorLeftComp V (𝟙 (A' ⊗ A) ⊗ₘ f) (assoc A' A X') ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 V)) (k16Gen A' A f).symm) ≪≫ (tensorLeftComp V (assoc A' A X) (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ f))).symm

/-- Mirror of `k6GenRight_eq_whiskerNatRight` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k16GenLeft` is the naturality square `whiskerNatLeft (k16Gen f A A').symm (𝟙 V)` (`λ_ (𝟙 V) = ρ_ (𝟙 V)`). -/
theorem k6GenRightMirror_eq_whiskerNatRight {X X' : B} (f : X ⟶ X') (A A' V : B) :
    k16GenLeft f A A' V =
      whiskerNatLeft (𝟙 V) (k16Gen A' A f).symm := by
  ext
  simp only [k16GenLeft, tensorLeftComp, whiskerNatLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)

/-- Mirror of `assocInvNatRight` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a_{(f,g,h)} ⊗ U_W`: the naturality of `a` at `(f, g, h)` under `− ⊗ U_W` — the tensorator, `⊗` applied to `(a_{(f,g,h)}, 𝟙)`,
the tensorator back. -/
def assocInvNatRightMirror {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (W : B) :
    (𝟙 W ⊗ₘ ((h ⊗ₘ g) ⊗ₘ f)) ≫ (𝟙 W ⊗ₘ assoc Z' Y' X') ≅
      (𝟙 W ⊗ₘ assoc Z Y X) ≫ (𝟙 W ⊗ₘ (h ⊗ₘ (g ⊗ₘ f))) :=
  tensorLeftComp W ((h ⊗ₘ g) ⊗ₘ f) (assoc Z' Y' X') ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (assocNat h g f)) ≪≫ (tensorLeftComp W (assoc Z Y X) (h ⊗ₘ (g ⊗ₘ f))).symm

/-- Mirror of `assocInvNatRight_eq_whiskerNatRight` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `assocInvNatRightMirror` is the naturality square `whiskerNatLeft (assocNat f g h) (𝟙 W)`. -/
theorem assocInvNatRightMirror_eq_whiskerNatRight {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (W : B) :
    assocInvNatRightMirror f g h W =
      whiskerNatLeft (𝟙 W) (assocNat h g f) := by
  ext
  simp only [assocInvNatRightMirror, tensorLeftComp, whiskerNatLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)

/-- Mirror of `k6Gen_symm_eq` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k16Gen` read backwards: the unit constraint `tensorIdLeft⁻¹` in front of `a`'s naturality at `(g, U_A, U_W)`. -/
theorem k6GenMirror_symm_eq {X Y : B} (g : X ⟶ Y) (A W : B) :
    (k16Gen W A g).symm =
      whiskerRightIso (tensorIdLeft W A g).symm (assoc W A Y) ≪≫ assocNat (𝟙 W) (𝟙 A) g := by
  ext
  simp only [k16Gen, Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom, Iso.symm_inv]

/-- Mirror of `assocSource_map₂Iso_mapId_last` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The pair of identities on `(f, g)` with the unit constraint `ι_{Z,W}`, carried through `assocTarget = ⊗ ∘ (⊗ × 1)`, is
`tensorIdLeft (f ⊗ₘ g) Z W` (`assocSourceMirror_map₂Iso_refl_refl_mapId` with the first strand free). -/
theorem assocSourceMirror_map₂Iso_mapId_last {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') (Z W : B) :
    (assocTarget B (tensorFun B)).map₂Iso (Iso.prod ((tensorFun B).mapId (W, Z)) (Iso.prod (Iso.refl g) (Iso.refl f)) : ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ (g ×ₘ f)) ≅ (𝟙 (W ⊗ Z) ×ₘ (g ×ₘ f))) =
      tensorIdLeft W Z (g ⊗ₘ f) := by
  ext
  show (tensorFun B).map₂ ((((tensorFun B).mapId (W, Z)).hom ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ 𝟙 f : (g ×ₘ f) ⟶ (g ×ₘ f))) : ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ (g ⊗ₘ f)) ⟶ (𝟙 (W ⊗ Z) ×ₘ (g ⊗ₘ f))) = _
  rw [← prod_id, PrelaxFunctor.map₂_id]
  rfl

/-- Mirror of `assocNat_unitNest_last` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a_{(f,g,U_{Z⊗W})}` through `a_{(f,g,U_Z ⊗ U_W)}`: the naturality of the naturality cell of `a` in the unit constraint `ι_{Z,W}` of
its last strand (`assocNatMirror_id_id_unitNest_eq` with the first strand free). -/
theorem assocNatMirror_unitNest_last {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') (Z W : B) :
    assocInvNat (𝟙 (W ⊗ Z)) g f =
      whiskerRightIso (tensorIdLeft W Z (g ⊗ₘ f)).symm (assocInv (W ⊗ Z) Y' X') ≪≫ assocInvNat (𝟙 W ⊗ₘ 𝟙 Z) g f ≪≫ whiskerLeftIso (assocInv (W ⊗ Z) Y X) ((tensorFun B).map₂Iso (Iso.prod (tensorIdLeft W Z g) (Iso.refl f))) := by
  have h :=
      (assocEquiv B).inv.naturality_naturality_iso (Iso.prod ((tensorFun B).mapId (W, Z)) (Iso.prod (Iso.refl g) (Iso.refl f)) : ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ (g ×ₘ f)) ≅ (𝟙 (W ⊗ Z) ×ₘ (g ×ₘ f)))
  refine h.trans ?_
  rw [← assocSourceMirror_map₂Iso_mapId_last]
  rfl

/-- Mirror of `assocInvNat_unitNest_mid` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `a_{(f,U_{Y⊗Z},U_W)}` through `a_{(f,U_Y ⊗ U_Z,U_W)}`: the naturality of the naturality cell of `a` in the unit constraint
`ι_{Y,Z}` of its middle strand. -/
theorem assocInvNatMirror_unitNest_mid {X X' : B} (f : X ⟶ X') (Y Z W : B) :
    assocNat (𝟙 W) (𝟙 (Z ⊗ Y)) f =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight (𝟙 W) Z Y) (Iso.refl f))).symm (assoc W (Z ⊗ Y) X') ≪≫ assocNat (𝟙 W) (𝟙 Z ⊗ₘ 𝟙 Y) f ≪≫ whiskerLeftIso (assoc W (Z ⊗ Y) X) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (tensorIdLeft Z Y f))) := by
  have h :=
      (assocEquiv B).hom.naturality_naturality_iso (Iso.prod (Iso.refl (𝟙 W)) (Iso.prod ((tensorFun B).mapId (Z, Y)) (Iso.refl f)) : (𝟙 W ×ₘ ((𝟙 Z ⊗ₘ 𝟙 Y) ×ₘ f)) ≅ (𝟙 W ×ₘ (𝟙 (Z ⊗ Y) ×ₘ f)))
  refine h.trans ?_
  rfl

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

-- the mirror of `assocNat_id_id_id_conj` is the library's `assocInvNat_id_id_id_conj`: cited, not re-stated.

/-! ### The 1st-slot brick -/

section Brick1

variable {X X' : B} (f : X ⟶ X') (Y Z W : B)

/-- Mirror of `pentSrc₁` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The source cell of the slot-1 brick: `f ⊗ U_{(Y⊗Z)⊗W}` through `U ⊗ a_{Y,Z,W}` — the interchanger `Σ_{f, a}`. -/
def pentSrc₁Mirror :
    (𝟙 (W ⊗ (Z ⊗ Y)) ⊗ₘ f) ≫ (assocInv W Z Y ⊗ₘ 𝟙 X') ⟶
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (𝟙 ((W ⊗ Z) ⊗ Y) ⊗ₘ f) :=
  (interchanger (assocInv W Z Y) f).inv

/-- Mirror of `pentSrc₁_eq` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentSrc₁Mirror` is the interchanger. -/
theorem pentSrc₁Mirror_eq :
    pentSrc₁Mirror f Y Z W =
      (interchanger (assocInv W Z Y) f).inv :=
  rfl

/-- Mirror of `pentSrc₁_eq_chain` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentSrc₁Mirror` as the plain chain of its cells: the inverse compositor, `⊗` applied to `(r ; l⁻¹, l ; r⁻¹)`, the compositor. -/
theorem pentSrc₁Mirror_eq_chain :
    pentSrc₁Mirror f Y Z W =
      ((tensorFun B).mapComp (𝟙 (W ⊗ (Z ⊗ Y)) ×ₘ f) (assocInv W Z Y ×ₘ 𝟙 X')).inv ≫ (tensorFun B).map₂ (((λ_ (assocInv W Z Y)).hom ≫ (ρ_ (assocInv W Z Y)).inv) ×ₘ ((ρ_ f).hom ≫ (λ_ f).inv)) ≫ ((tensorFun B).mapComp (assocInv W Z Y ×ₘ 𝟙 X) (𝟙 ((W ⊗ Z) ⊗ Y) ×ₘ f)).hom := by
  simp only [pentSrc₁Mirror, interchanger, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Category.assoc]

/-- Mirror of `pentSrc₁Iso_eq` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The source square of the brick: `pentInvSrcNatMirror` at `(f, U_Y, U_Z, U_W)` with the nested unit constraints `f ⊗ unitLeftNest⁻¹` in
front and `f ⊗ unitRightNest` behind is the interchanger `Σ_{f, a}`. -/
theorem pentSrc₁IsoMirror_eq :
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest W Z Y).symm (Iso.refl f))) (assocInv W Z Y ⊗ₘ 𝟙 X') ≪≫ pentInvSrcNatMirror f (𝟙 Y) (𝟙 Z) (𝟙 W)) ≪≫ whiskerLeftIso (assocInv W Z Y ⊗ₘ 𝟙 X) ((tensorFun B).map₂Iso (Iso.prod (unitRightNest W Z Y) (Iso.refl f))) =
      (interchanger (assocInv W Z Y) f).symm := by
  dsimp only [pentInvSrcNatMirror]
  rw [whiskerNatRight_eq_postNat, postNat_whiskerRight, postNat_whiskerLeft, prodSq_whiskerRight_fst, prodSq_whiskerLeft_fst, assocInvNat_id_id_id_conj]
  ext
  simp only [postNat_hom, interchanger, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.prod_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv]

/-- Mirror of `pentTgt₁Iso` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target square of the brick: the four letters of `pentagonInvPairMirror`'s target carried past `f` — `a_{−,Y⊗Z,W}` along `f`
(`k16Gen⁻¹`), `a_{−,Y,Z} ⊗ U_W` along `f` (`k16GenLeft`), `a_{−,Z,W}` along `f ⊗ U_Y` (`assocInvNatLast`), `a_{−,Y,Z⊗W}` along `f`
(`assocInvNatLast`); pasted by `compNat`. -/
def pentTgt₁IsoMirror :
    (𝟙 (W ⊗ (Z ⊗ Y)) ⊗ₘ f) ≫ (assoc W (Z ⊗ Y) X' ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X') ≫ assocInv (W ⊗ Z) Y X') ≅
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ≫ (𝟙 ((W ⊗ Z) ⊗ Y) ⊗ₘ f) :=
  compNat (k16Gen W (Z ⊗ Y) f).symm (compNat (k16GenLeft f Y Z W) (compNat (assocInvNatLast W Z (𝟙 Y ⊗ₘ f)) (assocInvNatLast (W ⊗ Z) Y f)))

/-- Mirror of `pentTgt₁` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target cell of the slot-1 brick: `pentTgt₁Iso.hom`. -/
def pentTgt₁Mirror :
    (𝟙 (W ⊗ (Z ⊗ Y)) ⊗ₘ f) ≫ (assoc W (Z ⊗ Y) X' ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X') ≫ assocInv (W ⊗ Z) Y X') ⟶
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ≫ (𝟙 ((W ⊗ Z) ⊗ Y) ⊗ₘ f) :=
  (pentTgt₁IsoMirror f Y Z W).hom

/-- Mirror of `pentTgt₁_eq` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentTgt₁Mirror` as the plain chain of its four letters, each whiskered in place (the associators of `B` between them). -/
theorem pentTgt₁Mirror_eq :
    pentTgt₁Mirror f Y Z W =
      (α_ _ _ _).inv ≫ (k16Gen W (Z ⊗ Y) f).inv ▷ _ ≫ (α_ _ _ _).hom ≫ assoc W (Z ⊗ Y) X ◁ ((α_ _ _ _).inv ≫ (k16GenLeft f Y Z W).hom ▷ _ ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ assoc Z Y X) ◁ ((α_ _ _ _).inv ≫ (assocInvNatLast W Z (𝟙 Y ⊗ₘ f)).hom ▷ _ ≫ (α_ _ _ _).hom ≫ assocInv W Z (Y ⊗ X) ◁ (assocInvNatLast (W ⊗ Z) Y f).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv :=
  rfl

/-- Mirror of `pentTgt₁Iso_eq` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target square of the brick: `pentInvTgtNatMirror` at `(f, U_Y, U_Z, U_W)` with the same nested unit constraints in front and behind
is `pentTgt₁IsoMirror` — the four letters with the unit constraints of `⊗` absorbed. -/
theorem pentTgt₁IsoMirror_eq :
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest W Z Y).symm (Iso.refl f))) (assoc W (Z ⊗ Y) X' ≫ (𝟙 W ⊗ₘ assoc Z Y X') ≫ assocInv W Z (Y ⊗ X') ≫ assocInv (W ⊗ Z) Y X') ≪≫ pentInvTgtNatMirror f (𝟙 Y) (𝟙 Z) (𝟙 W)) ≪≫ whiskerLeftIso (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ((tensorFun B).map₂Iso (Iso.prod (unitRightNest W Z Y) (Iso.refl f))) =
      pentTgt₁IsoMirror f Y Z W := by
  dsimp only [pentInvTgtNatMirror]
  rw [compNat_whiskerRight, compNat_whiskerLeft, compNat_whiskerLeft, compNat_whiskerLeft]
  rw [pentTgt₁IsoMirror, k6GenMirror_symm_eq, assocInvNatMirror_unitNest_mid, k6GenRightMirror_eq_whiskerNatRight, k6GenMirror_symm_eq, assocInvNatLast, assocInvNatLast, assocNatMirror_unitNest_last]
  rw [whiskerNatLeft_eq_postNat (𝟙 W) ((tensorIdLeft Z Y f).symm ▷ᵢ assoc Z Y X' ≪≫ assocNat (𝟙 Z) (𝟙 Y) f), ← prodSq_whiskerRight_snd, ← postNat_whiskerRight]
  erw [← whiskerNatLeft_eq_postNat]
  rw [← tensor_map₂Iso_prod_symm_refl_mirror]
  dsimp only
  simp only [← Iso.trans_assoc]
  rw [compNat_conj_middle, compNat_conj_middle]
  simp only [Iso.trans_assoc]
  rw [compNat_whiskerRight, whiskerRightIso_self_symm_trans, whiskerRightIso_self_symm_trans]
  have hpre : (tensorFun B).map₂Iso (Iso.prod (unitLeftNest W Z Y).symm (Iso.refl f)) = (tensorIdLeft W (Z ⊗ Y) f).symm ≪≫ ((tensorFun B).map₂Iso (Iso.prod (tensorIdRight (𝟙 W) Z Y) (Iso.refl f))).symm := by
    ext
    simp only [unitLeftNest, tensorIdLeft, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext rfl (by simp)
  have hpost : (tensorFun B).map₂Iso (Iso.prod (unitRightNest W Z Y) (Iso.refl f)) = (tensorFun B).map₂Iso (Iso.prod (tensorIdLeft W Z (𝟙 Y)) (Iso.refl f)) ≪≫ tensorIdLeft (W ⊗ Z) Y f := by
    ext
    simp only [unitRightNest, tensorIdLeft, PrelaxFunctor.map₂Iso_hom, Iso.trans_hom, Iso.prod_hom, Iso.refl_hom]
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext rfl (by simp)
  rw [hpre, hpost]
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, comp_whiskerRight, whiskerLeft_comp]

/-- Mirror of `pentagonInvPair_natural₁` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The k15 transport in the 1st slot**: `pentagonInvPairMirror − Y Z W` is natural along `f : X ⟶ X'` — the letter `f ⊗ U_{(Y⊗Z)⊗W}`
passes `pentagonInvPairMirror X' Y Z W` by `pentSrc₁Mirror` (the interchanger with `U ⊗ a`) and `pentTgt₁Mirror` (through the four letters of the
target). The modification axiom `pentagonInvPairMirror_isModif` at `(f, U_Y, U_Z, U_W)`, its two squares read with the nested unit
constraints of `⊗` (`pentSrc₁IsoMirror_eq`, `pentTgt₁IsoMirror_eq`). -/
theorem pentagonInvPairMirror_natural₁ :
    (𝟙 (W ⊗ (Z ⊗ Y)) ⊗ₘ f) ◁ (pentagonInvPairMirror W Z Y X').hom ≫ pentTgt₁Mirror f Y Z W =
      pentSrc₁Mirror f Y Z W ≫ (pentagonInvPairMirror W Z Y X).hom ▷ (𝟙 ((W ⊗ Z) ⊗ Y) ⊗ₘ f) := by
  have H :=
      ((pentagonInvPairMirror_isModif f (𝟙 Y) (𝟙 Z) (𝟙 W)).preWhisker ((tensorFun B).map₂Iso (Iso.prod (unitLeftNest W Z Y).symm (Iso.refl f)))).postWhisker ((tensorFun B).map₂Iso (Iso.prod (unitRightNest W Z Y) (Iso.refl f)))
  rw [pentSrc₁IsoMirror_eq, pentTgt₁IsoMirror_eq] at H
  exact H

end Brick1

/-! ### The 3rd-slot brick -/

section Brick3

variable (X Y : B) {Z Z' : B} (h : Z ⟶ Z') (W : B)

/-- Mirror of `pentSrc₃` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The source cell of the slot-3 brick: `U_X ⊗ ((U_Y ⊗ h) ⊗ U_W)` through `U_X ⊗ a_{Y,−,W}` — the tensorator, `U_X ⊗ (a's naturality
at (U_Y, h, U_W))`, the tensorator back. No unit constraint: the letters are in place. -/
def pentSrc₃Mirror :
    ((𝟙 W ⊗ₘ (h ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X) ≫ (assocInv W Z' Y ⊗ₘ 𝟙 X) ⟶
      (assocInv W Z Y ⊗ₘ 𝟙 X) ≫ (((𝟙 W ⊗ₘ h) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) :=
  (tensorRightComp (𝟙 W ⊗ₘ (h ⊗ₘ 𝟙 Y)) (assocInv W Z' Y) X).hom ≫ (tensorFun B).map₂ ((assocInvNat (𝟙 W) h (𝟙 Y)).hom ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp (assocInv W Z Y) ((𝟙 W ⊗ₘ h) ⊗ₘ 𝟙 Y) X).inv

/-- Mirror of `pentSrc₃_eq` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentSrc₃Mirror` as the plain chain of its three cells. -/
theorem pentSrc₃Mirror_eq :
    pentSrc₃Mirror X Y h W =
      (tensorRightComp (𝟙 W ⊗ₘ (h ⊗ₘ 𝟙 Y)) (assocInv W Z' Y) X).hom ≫ (tensorFun B).map₂ ((assocInvNat (𝟙 W) h (𝟙 Y)).hom ×ₘ 𝟙 (𝟙 X)) ≫ (tensorRightComp (assocInv W Z Y) ((𝟙 W ⊗ₘ h) ⊗ₘ 𝟙 Y) X).inv :=
  rfl

/-- Mirror of `pentSrc₃_eq_whiskerNatLeft` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentSrc₃Mirror` is the naturality square `whiskerNatRight (𝟙 X) (assocInvNat (𝟙 Y) h (𝟙 W))` (`= pentInvSrcNatMirror (𝟙 X) (𝟙 Y) h (𝟙 W)`). -/
theorem pentSrc₃Mirror_eq_whiskerNatLeft :
    pentSrc₃Mirror X Y h W =
      (whiskerNatRight (assocInvNat (𝟙 W) h (𝟙 Y)) (𝟙 X)).hom := by
  simp only [pentSrc₃Mirror, tensorRightComp, whiskerNatRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp [Bicategory.unitors_equal])

/-- Mirror of `pentTgt₃` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The target cell of the slot-3 brick: the four letters of `pentagonInvPairMirror`'s target carried past `h`, `pentInvTgtNatMirror` at
`(U_X, U_Y, h, U_W)` — no unit constraint is needed. -/
def pentTgt₃Mirror :
    ((𝟙 W ⊗ₘ (h ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X) ≫ (assoc W (Z' ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z' Y X) ≫ assocInv W Z' (Y ⊗ X) ≫ assocInv (W ⊗ Z') Y X) ⟶
      (assoc W (Z ⊗ Y) X ≫ (𝟙 W ⊗ₘ assoc Z Y X) ≫ assocInv W Z (Y ⊗ X) ≫ assocInv (W ⊗ Z) Y X) ≫ (((𝟙 W ⊗ₘ h) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) :=
  (pentInvTgtNatMirror (𝟙 X) (𝟙 Y) h (𝟙 W)).hom

/-- Mirror of `pentTgt₃_eq` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentTgt₃Mirror` as the plain chain of its four letters, each whiskered in place: `a_{X,−,W}` along `U_Y ⊗ h`, `a_{X,Y,−} ⊗ U_W` along `h`
(`whiskerNatLeft`), `a_{X⊗Y,−,W}` along `h`, `a_{X,Y,−}` along `h ⊗ U_W`. -/
theorem pentTgt₃Mirror_eq :
    pentTgt₃Mirror X Y h W =
      (α_ _ _ _).inv ≫ (assocNat (𝟙 W) (h ⊗ₘ 𝟙 Y) (𝟙 X)).hom ▷ _ ≫ (α_ _ _ _).hom ≫ assoc W (Z ⊗ Y) X ◁ ((α_ _ _ _).inv ≫ (whiskerNatLeft (𝟙 W) (assocNat h (𝟙 Y) (𝟙 X))).hom ▷ _ ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ assoc Z Y X) ◁ ((α_ _ _ _).inv ≫ (assocInvNat (𝟙 W) h (𝟙 Y ⊗ₘ 𝟙 X)).hom ▷ _ ≫ (α_ _ _ _).hom ≫ assocInv W Z (Y ⊗ X) ◁ (assocInvNat (𝟙 W ⊗ₘ h) (𝟙 Y) (𝟙 X)).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv :=
  rfl

/-- Mirror of `pentTgt₃_eq'` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pentTgt₃Mirror` with the first two letters as the generic cells `k8MirrorGen⁻¹` and `assocInvNatRightMirror` (the tensorator sandwich written out). -/
theorem pentTgt₃Mirror_eq' :
    pentTgt₃Mirror X Y h W =
      (α_ _ _ _).inv ≫ (k8MirrorGen W (h ⊗ₘ 𝟙 Y) X).inv ▷ _ ≫ (α_ _ _ _).hom ≫ assoc W (Z ⊗ Y) X ◁ ((α_ _ _ _).inv ≫ (assocInvNatRightMirror (𝟙 X) (𝟙 Y) h W).hom ▷ _ ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ assoc Z Y X) ◁ ((α_ _ _ _).inv ≫ (assocInvNat (𝟙 W) h (𝟙 Y ⊗ₘ 𝟙 X)).hom ▷ _ ≫ (α_ _ _ _).hom ≫ assocInv W Z (Y ⊗ X) ◁ (assocInvNat (𝟙 W ⊗ₘ h) (𝟙 Y) (𝟙 X)).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv := by
  rw [pentTgt₃Mirror_eq, assocInvNatRightMirror_eq_whiskerNatRight]
  rfl

/-- Mirror of `pentagonInvPair_natural₃` (`PentagonInvPairNatural2`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The k15 transport in the 3rd slot**: `pentagonInvPairMirror X Y − W` is natural along `h : Z ⟶ Z'` — the letter `U_X ⊗ ((U_Y ⊗ h) ⊗ U_W)`
passes `pentagonInvPairMirror X Y Z' W` by `pentSrc₃Mirror` (through the source `U_X ⊗ a`) and `pentTgt₃Mirror` (through the four letters of the
target). The modification axiom `pentagonInvPairMirror_isModif` at `(U_X, U_Y, h, U_W)`, as it stands. -/
theorem pentagonInvPairMirror_natural₃ :
    ((𝟙 W ⊗ₘ (h ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 X) ◁ (pentagonInvPairMirror W Z' Y X).hom ≫ pentTgt₃Mirror X Y h W =
      pentSrc₃Mirror X Y h W ≫ (pentagonInvPairMirror W Z Y X).hom ▷ (((𝟙 W ⊗ₘ h) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) := by
  rw [pentSrc₃Mirror_eq_whiskerNatLeft]
  exact pentagonInvPairMirror_isModif (𝟙 X) (𝟙 Y) h (𝟙 W)

end Brick3

end Weak

end Cattrace.MonoidalBicategory
