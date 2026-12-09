import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosingMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubesMirror
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpSquares
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges

/-!
# MIRROR — The Boxes identity (H-C), part 5a: bridges between the kit's cells and the modification calculus

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of rj's
`SortBotLevelsBoxesBridges` (3bdfc732), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the generic readings (postNat, prodSq, idNat: no tensor factor) are cited from rj's module; the kit readings mirrored).
The Lean text is authoritative; the paragraph below is rj's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand rj). The cubes of `SortBotLevelsBoxesConvCubes` (and cb's
`SortBotLevelsBoxesPentShift`) are modification axioms (`IsModif`, `ComponentModification`) read as 2-cell equations in the kit's cells.
This module has the readings: the squares `postNat ⊗ (Iso.prod _ _)` of the interchange of `a` (`assocNat_interchange₃_weak`) with
unit squares `idNat` in its slots are the kit's `leftStrandLift`, `blockInterchange`, `k16Gen` with the unit constraints `tensorIdLeft`
(`postNat_prod_slot_idNat`, `postNat_prod_idNat_slot`, `postNat_prod_lift_idNat`, `postNat_prod_slot_lift`, `assocNat_eq_k16Gen_symm`,
`assocInvNat_eq_assocInvNatLast`), with the generic pull-outs of 2-isomorphisms through product squares and `postNat` that et's
`prodSq_whiskerRight_fst`, `prodSq_whiskerLeft_fst` and Modif's `postNat_whiskerLeft`, `postNat_whiskerRight` leave open
(`prodSq_whiskerLeft_top_snd`, `prodSq_whiskerRight_bot_snd`, `postNat_whiskerLeft_top`).
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- Mirror of `prodIso_symm` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `Iso.prod` and `symm`. -/
theorem prodIsoMirror_symm {C₀ : Type*} [Category C₀] {D₀ : Type*} [Category D₀] {X X' : C₀} {Y Y' : D₀} (p : X ≅ X') (q : Y ≅ Y') :
    (Iso.prod q p).symm =
      Iso.prod q.symm p.symm :=
  Iso.ext rfl

-- `compNat_inv'` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsBoxesBridges`, not re-stated.

-- `idNat_id_symm` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsBoxesBridges`, not re-stated.

-- `idNat_conj` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsBoxesBridges`, not re-stated.

/-- Mirror of `prodSq_whiskerLeft_top_snd` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). Pull a 2-isomorphism on the top's second letter out of a product square (the `(x₂, ψ)` twin of `prodSq_whiskerRight_fst`). -/
theorem prodSqMirror_whiskerLeft_top_snd {D : Type u₂} [Bicategory.{w₂, v₂} D] {P Q R S : C} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y) {P₂ Q₂ R₂ S₂ : D} {x₂ : P₂ ⟶ Q₂} {s₂₀ s₂ : Q₂ ⟶ R₂} {t₂ : P₂ ⟶ S₂} {y₂ : S₂ ⟶ R₂} (ψ : s₂₀ ≅ s₂) (m : x₂ ≫ s₂ ≅ t₂ ≫ y₂) :
    (Iso.prod (whiskerLeftIso x₂ ψ ≪≫ m) n : (x₂ ×ₘ x) ≫ (s₂₀ ×ₘ s) ≅ (t₂ ×ₘ t) ≫ (y₂ ×ₘ y)) =
      whiskerLeftIso (x₂ ×ₘ x) (Iso.prod ψ (Iso.refl s) : (s₂₀ ×ₘ s) ≅ (s₂ ×ₘ s)) ≪≫ (Iso.prod m n : (x₂ ×ₘ x) ≫ (s₂ ×ₘ s) ≅ (t₂ ×ₘ t) ≫ (y₂ ×ₘ y)) := by
  ext <;> simp

/-- Mirror of `prodSq_whiskerRight_bot_snd` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). Pull a 2-isomorphism on the bottom's first letter out of a product square. -/
theorem prodSqMirror_whiskerRight_bot_snd {D : Type u₂} [Bicategory.{w₂, v₂} D] {P Q R S : C} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y) {P₂ Q₂ R₂ S₂ : D} {x₂ : P₂ ⟶ Q₂} {s₂ : Q₂ ⟶ R₂} {t₂ t₂' : P₂ ⟶ S₂} {y₂ : S₂ ⟶ R₂} (m : x₂ ≫ s₂ ≅ t₂ ≫ y₂) (φ : t₂ ≅ t₂') :
    (Iso.prod (m ≪≫ whiskerRightIso φ y₂) n : (x₂ ×ₘ x) ≫ (s₂ ×ₘ s) ≅ (t₂' ×ₘ t) ≫ (y₂ ×ₘ y)) =
      (Iso.prod m n : (x₂ ×ₘ x) ≫ (s₂ ×ₘ s) ≅ (t₂ ×ₘ t) ≫ (y₂ ×ₘ y)) ≪≫ whiskerRightIso (Iso.prod φ (Iso.refl t)) (y₂ ×ₘ y) := by
  ext <;> simp

-- `postNat_whiskerLeft_top` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsBoxesBridges`, not re-stated.

end Generic

section Bridges

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `rightStrandLift_eq_whiskerNatRight` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `leftStrandLift n W` is the kit's `whiskerNatLeft n (𝟙 W)` (`λ_ (𝟙 W) = ρ_ (𝟙 W)`). -/
theorem leftStrandLift_eq_whiskerNatLeft {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (W : B) :
    leftStrandLift n W =
      whiskerNatLeft (𝟙 W) n := by
  ext
  simp only [leftStrandLift, whiskerNatLeft, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)

/-- Mirror of `blockInterchange_eq_postNat_idNat_weak` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `blockInterchange g f` as a square carried through `⊗` (the statement of `blockInterchange_eq_postNat`, under the weak class). -/
theorem blockInterchangeMirror_eq_postNat_idNat_weak {X X' Y Y' : B} (g : X ⟶ X') (f : Y ⟶ Y') :
    (blockInterchange f g).symm =
      postNat (tensorFun B) (Iso.prod (idNat f) (idNat g).symm) := by
  ext
  simp only [blockInterchange, blockUnitMerge, unitBlockMerge, postNat, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  congr 1
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  rfl

/-- Mirror of `assocInvNat_interchange₃_weak` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `assocInvNat_interchange₃` under the weak class: `a` at a triple of squares. -/
theorem assocNat_interchange₃_weak {Y Y' Z Z' X X' V V' Q Q' O O' : B} {a₁ : Y ⟶ Y'} {R' : Y' ⟶ Z'} {R : Y ⟶ Z} {b₁ : Z ⟶ Z'} (p : a₁ ≫ R' ≅ R ≫ b₁) {a₂ : X ⟶ X'} {W' : X' ⟶ V'} {W : X ⟶ V} {b₂ : V ⟶ V'} (q : a₂ ≫ W' ≅ W ≫ b₂) {a₃ : Q ⟶ Q'} {T' : Q' ⟶ O'} {T : Q ⟶ O} {b₃ : O ⟶ O'} (s : a₃ ≫ T' ≅ T ≫ b₃) :
    IsModif (compNat (postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod s q)) p)) (assocNat b₃ b₂ b₁)) (compNat (assocNat a₃ a₂ a₁) (postNat (tensorFun B) (Iso.prod s (postNat (tensorFun B) (Iso.prod q p))))) (assocNat T' W' R').hom (assocNat T W R).hom := by
  have h :=
      IsModif.interchange (assocEquiv B).hom (Iso.prod s (Iso.prod q p) : (a₃ ×ₘ (a₂ ×ₘ a₁)) ≫ (T' ×ₘ (W' ×ₘ R')) ≅ (T ×ₘ (W ×ₘ R)) ≫ (b₃ ×ₘ (b₂ ×ₘ b₁)))
  rw [postNat_assocTarget, postNat_assocSource] at h
  exact h

/-- Mirror of `postNat_prod_slot_idNat` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot square of `k8MirrorGen_cube`, read: `postNat ⊗` of the interchange square with the unit strand is the lift of
`blockInterchange u s` inverted. -/
theorem postNatMirror_prod_slot_idNat {Bx Bx' X Y : B} (u : Bx ⟶ Bx') (s : X ⟶ Y) (W : B) :
    postNat (tensorFun B) (Iso.prod (idNat (𝟙 W)) (postNat (tensorFun B) (Iso.prod (idNat s).symm (idNat u)))) =
      (leftStrandLift (blockInterchange s u).symm W).symm := by
  rw [leftStrandLift_eq_whiskerNatLeft, whiskerNatLeft_eq_postNat, blockInterchangeMirror_eq_postNat_idNat_weak, postNat_symm']
  congr 1
  ext
  · simp only [Iso.prod_hom, Iso.symm_hom, Iso.prod_inv, Iso.symm_inv, Iso.trans_inv, idNat_hom]
    rw [Bicategory.unitors_inv_equal, Bicategory.unitors_equal]
  · simp only [Iso.prod_hom, Iso.symm_hom, Iso.prod_inv, Iso.symm_inv, Iso.trans_inv, Iso.trans_hom, postNat, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, idNat_hom, idNat_inv, Category.assoc]

/-- Mirror of `rightStrandLift_idNat_symm` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The unit square `idNat s` lifted into the strand `(−) ⊗ U_W` is the unit square of `s ⊗ U_W` with the unit constraints of `⊗`
(`map₂_left_unitor`, `map₂_right_unitor` of `⊗`). -/
theorem leftStrandLift_idNat_symm {X Y : B} (s : X ⟶ Y) (W : B) :
    leftStrandLift (idNat s).symm W =
      whiskerRightIso ((tensorFun B).mapId (W, X)) (𝟙 W ⊗ₘ s) ≪≫ (idNat (𝟙 W ⊗ₘ s)).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ s) ((tensorFun B).mapId (W, Y)).symm := by
  ext
  simp only [leftStrandLift, tensorLeftComp, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  have hl : ((tensorFun B).mapComp (𝟙 W ×ₘ 𝟙 X) (𝟙 W ×ₘ s)).inv ≫ (tensorFun B).map₂ (λ_ (𝟙 W ×ₘ s)).hom = ((tensorFun B).mapId (W, X)).hom ▷ (tensorFun B).map (𝟙 W ×ₘ s) ≫ (λ_ ((tensorFun B).map (𝟙 W ×ₘ s))).hom := by
    show ((tensorFun B).mapComp (𝟙 (W, X)) (𝟙 W ×ₘ s)).inv ≫ _ = _
    rw [(tensorFun B).map₂_left_unitor, Iso.inv_hom_id_assoc]
  have hr : (tensorFun B).map₂ (ρ_ (𝟙 W ×ₘ s)).inv ≫ ((tensorFun B).mapComp (𝟙 W ×ₘ s) (𝟙 W ×ₘ 𝟙 Y)).hom = (ρ_ ((tensorFun B).map (𝟙 W ×ₘ s))).inv ≫ (tensorFun B).map (𝟙 W ×ₘ s) ◁ ((tensorFun B).mapId (W, Y)).inv := by
    show _ ≫ ((tensorFun B).mapComp (𝟙 W ×ₘ s) (𝟙 (W, Y))).hom = _
    rw [← cancel_epi ((tensorFun B).map₂ (ρ_ (𝟙 W ×ₘ s)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id, PrelaxFunctor.map₂_id, Category.id_comp, (tensorFun B).map₂_right_unitor]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have hm : (tensorFun B).map₂ ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (𝟙 X ≫ s)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ s).hom ≫ (ρ_ s).inv) ≫ (tensorFun B).map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 (s ≫ 𝟙 Y)) = (tensorFun B).map₂ (λ_ (𝟙 W ×ₘ s)).hom ≫ (tensorFun B).map₂ (ρ_ (𝟙 W ×ₘ s)).inv := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp [Bicategory.unitors_equal]) (by simp)
  rw [reassoc_of% hm, reassoc_of% hl, hr]

/-- Mirror of `assocInvNat_eq_k6Gen_symm` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `assocNat` at `(u, U_A, U_W)` is `k16Gen u A W` inverted, with the unit constraint `tensorIdLeft` in front (`k16GenMirror_symm_eq`). -/
theorem assocNat_eq_k16Gen_symm {Bx Bx' : B} (u : Bx ⟶ Bx') (A W : B) :
    assocNat (𝟙 W) (𝟙 A) u =
      whiskerRightIso (tensorIdLeft W A u) (assoc W A Bx') ≪≫ (k16Gen W A u).symm := by
  ext
  simp only [k16Gen, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, hom_inv_whiskerRight_assoc]

/-- Mirror of `postNat_prod_idNat_slot` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The slot square of `k8MirrorGen_cube` with the block letter, read: the interchange `blockInterchange u (s ⊗ U_W)` inverted, with the
unit constraints `tensorIdLeft` at the two ends. -/
theorem postNatMirror_prod_idNat_slot {Bx Bx' X Y : B} (u : Bx ⟶ Bx') (s : X ⟶ Y) (W : B) :
    postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod (idNat (𝟙 W)) (idNat s).symm)) (idNat u)) =
      whiskerRightIso (tensorIdLeft W X u) ((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx') ≪≫ (blockInterchange (𝟙 W ⊗ₘ s) u) ≪≫ whiskerLeftIso ((𝟙 W ⊗ₘ s) ⊗ₘ 𝟙 Bx) (tensorIdLeft W Y u).symm := by
  have e : postNat (tensorFun B) (Iso.prod (idNat (𝟙 W)) (idNat s).symm) = whiskerRightIso ((tensorFun B).mapId (W, X)) (𝟙 W ⊗ₘ s) ≪≫ ((idNat (𝟙 W ⊗ₘ s)).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ s) ((tensorFun B).mapId (W, Y)).symm) := by
    rw [← leftStrandLift_idNat_symm, leftStrandLift_eq_whiskerNatLeft, whiskerNatLeft_eq_postNat]
    rfl
  rw [e, ← prodSq_whiskerRight_fst, ← prodSq_whiskerLeft_fst, ← postNat_whiskerRight, ← postNat_whiskerLeft, blockInterchange_eq_postNat_idNat_weak]
  exact Iso.ext rfl

/-- Mirror of `k8Gen_inv` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `(k8MirrorGen Z f W).inv` is the naturality of `a` at `(U_Z, f, U_W)` (by definition). -/
theorem k8MirrorGen_inv (Z : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    (k8MirrorGen W f Z).inv =
      (assocNat (𝟙 W) f (𝟙 Z)).hom :=
  rfl

/-- Mirror of `postNat_prod_lift_idNat` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (B2') The lift-of-lift square of `k16Gen_cube`, read: `postNat ⊗` twice with the unit squares is the double lift of `n` inverted. -/
theorem postNatMirror_prod_lift_idNat {X Y X' Y' : B} {g : X ⟶ Y} {g' : X' ⟶ Y'} {v : X ⟶ X'} {v' : Y ⟶ Y'} (n : g ≫ v' ≅ v ≫ g') (A W : B) :
    postNat (tensorFun B) (Iso.prod (idNat (𝟙 W)) (postNat (tensorFun B) (Iso.prod (idNat (𝟙 A)) n.symm))) =
      (leftStrandLift (leftStrandLift n A) W).symm := by
  rw [leftStrandLift_symm, leftStrandLift_symm, leftStrandLift_eq_whiskerNatLeft, whiskerNatLeft_eq_postNat, leftStrandLift_eq_whiskerNatLeft, whiskerNatLeft_eq_postNat]
  rfl

/-- Mirror of `rightStrandLift_idNat_id` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The square `idNat (𝟙 A)` lifted into the strand `(−) ⊗ U_W`: the unit square of `U_{A⊗W}` with the unit constraint `ι_{A,W}` at all
four letters. -/
theorem leftStrandLift_idNat_id (A W : B) :
    leftStrandLift (idNat (𝟙 A)) W =
      whiskerRightIso ((tensorFun B).mapId (W, A)) (𝟙 W ⊗ₘ 𝟙 A) ≪≫ whiskerLeftIso (𝟙 (W ⊗ A)) ((tensorFun B).mapId (W, A)) ≪≫ (idNat (𝟙 (W ⊗ A))).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (W, A)).symm (𝟙 (W ⊗ A)) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ 𝟙 A) ((tensorFun B).mapId (W, A)).symm := by
  rw [← idNat_id_symm, leftStrandLift_idNat_symm, idNat_conj (k := 𝟙 W ⊗ₘ 𝟙 A) (k' := 𝟙 (W ⊗ A)) ((tensorFun B).mapId (W, A))]
  simp only [Iso.trans_assoc]

/-- Mirror of `postNat_prod_idNat_id` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `postNat ⊗` of a square paired with the unit square of `U_K` is the lift of the square into the strand `(−) ⊗ U_K`
(`leftStrandLift_eq_whiskerNatLeft`, `whiskerNatLeft_eq_postNat`). -/
theorem postNatMirror_prod_idNat_id {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (K : B) :
    postNat (tensorFun B) (Iso.prod (idNat (𝟙 K)) n) =
      leftStrandLift n K := by
  rw [leftStrandLift_eq_whiskerNatLeft, whiskerNatLeft_eq_postNat]
  rfl

/-- Mirror of `postNat_prod_slot_lift` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (B1') The block square of `k16Gen_cube`, read: the lift of `n` into the strand `U_{A⊗W}` inverted, with the unit constraints
`tensorIdLeft` at the four letters. -/
theorem postNatMirror_prod_slot_lift {X Y X' Y' : B} {g : X ⟶ Y} {g' : X' ⟶ Y'} {v : X ⟶ X'} {v' : Y ⟶ Y'} (n : g ≫ v' ≅ v ≫ g') (A W : B) :
    postNat (tensorFun B) (Iso.prod (postNat (tensorFun B) (Iso.prod (idNat (𝟙 W)) (idNat (𝟙 A)))) n.symm) =
      whiskerRightIso (tensorIdLeft W A v) ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g') ≪≫ whiskerLeftIso (𝟙 (W ⊗ A) ⊗ₘ v) (tensorIdLeft W A g') ≪≫ (leftStrandLift n (W ⊗ A)).symm ≪≫ whiskerRightIso (tensorIdLeft W A g).symm (𝟙 (W ⊗ A) ⊗ₘ v') ≪≫ whiskerLeftIso ((𝟙 W ⊗ₘ 𝟙 A) ⊗ₘ g) (tensorIdLeft W A v').symm := by
  have e : postNat (tensorFun B) (Iso.prod (idNat (𝟙 W)) (idNat (𝟙 A))) = whiskerRightIso ((tensorFun B).mapId (W, A)) (𝟙 W ⊗ₘ 𝟙 A) ≪≫ (whiskerLeftIso (𝟙 (W ⊗ A)) ((tensorFun B).mapId (W, A)) ≪≫ (((idNat (𝟙 (W ⊗ A))).symm ≪≫ whiskerRightIso ((tensorFun B).mapId (W, A)).symm (𝟙 (W ⊗ A))) ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ 𝟙 A) ((tensorFun B).mapId (W, A)).symm)) := by
    rw [postNatMirror_prod_idNat_id, leftStrandLift_idNat_id]
    simp only [Iso.trans_assoc]
  rw [e, ← prodSq_whiskerRight_fst, prodSqMirror_whiskerLeft_top_snd]
  erw [← prodSq_whiskerLeft_fst]
  rw [prodSqMirror_whiskerRight_bot_snd, ← postNat_whiskerRight, postNat_whiskerLeft_top]
  erw [← postNat_whiskerLeft]
  rw [postNat_trans_whiskerRight, idNat_id_symm, postNatMirror_prod_idNat_id, ← leftStrandLift_symm]
  simp only [Iso.trans_assoc]
  exact Iso.ext rfl

/-- Mirror of `assocNat_eq_assocNatFirst` (`SortBotLevelsBoxesBridges`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `assocInvNat` at `(u, U_A, U_S)` is `assocInvNatLast u A S` with the unit constraint `tensorIdLeft` undone on the right. -/
theorem assocInvNat_eq_assocInvNatLast {Bx Bx' : B} (u : Bx ⟶ Bx') (A S : B) :
    assocInvNat (𝟙 S) (𝟙 A) u =
      assocInvNatLast S A u ≪≫ whiskerLeftIso (assocInv S A Bx) (tensorIdLeft S A u).symm := by
  ext
  simp only [assocInvNatLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

end Bridges

end Cattrace.MonoidalBicategory
