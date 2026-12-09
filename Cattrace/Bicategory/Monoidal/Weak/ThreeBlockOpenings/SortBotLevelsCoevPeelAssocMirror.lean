import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeelMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPassMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotFormsMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevUnitTensorPentMirror
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevBoxLHSMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEqMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkPreCellsMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTrianglesInv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaGenericCellsComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonCellPentRevMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotCellsComp3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotLiftMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesPentShiftMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridgesMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubesMirror
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# MIRROR — The two-factor front at a prefix extended by `a` (G1, step (E), B2)

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevPeelAssoc` (914e0bdb), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; (B2) `pextF₂_assocInv`: the two-factor front against the associator, on the upper side (DC's 16 private helpers mirrored)).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). The brick (B2) of the core identity, moved out of
`SortBotLevelsCoevPeel` so that the front calculus there lands without it. Its proof needs Stay's `λ` against the pentagon for `L•`
(`SortBotLevelsCoevUnitTensorPent.runitInvTensor_tensor_weak`, (W2)). Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-! ### Helpers for (B2) (G3 hand DC). Private; the two routes of B2′ are reduced to a common form by letter:
`L•`-cells by (α) `lunitInv_front_assocInv_dc`, `C`-cells by (β) `regroup_pass_dc`, the double slot pass by `double_slot_pass_dc`. -/

open scoped CategoryTheory.Pseudofunctor.StrongTrans in
/-- Mirror of `lunitInvNaturalityWeak_id_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (weak twin of SlotUnitForms/Modif `lunitInvNaturality_id`, whose section is quasistrict-bound; the same generic proof) -/
private theorem lunitInvNaturalityWeakMirror_id_dc (X : B) :
    runitInvNaturalityWeak (𝟙 X) =
      unitSwapIso (Iso.refl (𝟙 X)) ((tensorFun B).mapId (X, unitObj B)) (runitInv X) := by
  have h := (runitEquiv B).inv.naturality_id X
  simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
  have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectL B (unitObj B)).mapId X) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (eqToHom rfl) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Iso.refl_hom, id_whiskerRight, Category.id_comp] at h
  ext
  rw [unitSwapIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, ← cancel_mono (runitInv X ◁ ((tensorFun B).mapId (X, unitObj B)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact h

section Alpha

variable (u t T : B)

/-- Mirror of `lunitInv_front_assocInv_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (α) the pure-`L•` identity: the three `L•`-cells of the left route (`runitInvTensor u t` in the strand `T`, `runitInvTensor (u⊗t) T`,
the naturality of `L•` at `a`) equal the `L•`-cells of the right route (`k16Gen (L•_u) t T`, `runitInvTensor u (t⊗T)`) followed by
`prefixRegroupNoFMirror (Bx := I)`'s two `a`-cells inverted. -/
private theorem lunitInvMirror_front_assocInv_dc :
    (𝟙 _ ⊗≫ assoc T t u ◁ ((tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (runitInvTensor t u).hom) ≫ (tensorLeftComp T (runitInv (t ⊗ u)) (assoc t u (unitObj B))).inv) ⊗≫ assoc T t u ◁ ((runitInvTensor T (t ⊗ u)).hom ▷ (𝟙 T ⊗ₘ assoc t u (unitObj B))) ⊗≫ (runitInvNaturalityWeak (assoc T t u)).hom ▷ (assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))) ⊗≫ 𝟙 _ : assoc T t u ≫ (𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u)) ⟶ runitInv ((T ⊗ t) ⊗ u) ≫ (assoc T t u ⊗ₘ 𝟙 (unitObj B)) ≫ assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))) =
      𝟙 _ ⊗≫
      (k16Gen T t (runitInv u)).hom ⊗≫
      (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B) ⊗≫
      runitInv ((T ⊗ t) ⊗ u) ◁ ((assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ◁ (whiskerLeftEquivCounit T (assocCounit t u (unitObj B))).inv) ⊗≫
      runitInv ((T ⊗ t) ⊗ u) ◁ ((pentShiftRight T t u (unitObj B)).inv ▷ (𝟙 T ⊗ₘ assoc t u (unitObj B))) ⊗≫
      𝟙 _ := by
  -- the right triangle of `a ⊣ a•`, solved for `a• ◁ η`
  have hTri : assoc T t u ◁ (assocCounit T t u).inv = (ρ_ _).hom ≫ (λ_ _).inv ≫ (assocUnit T t u).hom ▷ assoc T t u ≫ (α_ _ _ _).hom := by
    -- the mirror of the right triangle is the LEFT triangle `assocUnit_assocCounit_left`, read inverted
    have h := assocUnit_assocCounit_left T t u
    rw [← cancel_mono (assoc T t u ◁ (assocCounit T t u).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom, h, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  -- the naturality of `L•`'s square at the counit, and its value at the identity
  have hNat : (runitInvNaturalityWeak (assoc T t u ≫ assocInv T t u)).hom = (assocUnit T t u).inv ▷ runitInv ((T ⊗ t) ⊗ u) ≫ (runitInvNaturalityWeak (𝟙 ((T ⊗ t) ⊗ u))).hom ≫ runitInv ((T ⊗ t) ⊗ u) ◁ ((tensorFun B).map₂Iso (Iso.prod (assocUnit T t u).symm (Iso.refl (𝟙 (unitObj B))))).inv := by
    rw [← cancel_mono (whiskerLeftIso (runitInv ((T ⊗ t) ⊗ u)) ((tensorFun B).map₂Iso (Iso.prod (assocUnit T t u).symm (Iso.refl (𝟙 (unitObj B)))))).hom]
    simp only [whiskerLeftIso_hom, Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
    exact (runitInvNat_natural_direct (B := B) (assocUnit T t u).inv).symm
  calc _ = 𝟙 _ ⊗≫
        assoc T t u ◁ (𝟙 _ ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (runitInvTensor t u).hom) ⊗≫ (tensorLeftComp T (runitInv (t ⊗ u)) (assoc t u (unitObj B))).inv ⊗≫ (runitInvTensor T (t ⊗ u)).hom ▷ (𝟙 T ⊗ₘ assoc t u (unitObj B)) ⊗≫ 𝟙 _ : 𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u) ⟶ runitInv (T ⊗ (t ⊗ u)) ≫ assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))) ⊗≫
        (runitInvNaturalityWeak (assoc T t u)).hom ▷ (assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          assoc T t u ◁ (𝟙 _ ⊗≫ (assocCounit T t u).inv ▷ (𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u)) ⊗≫ assocInv T t u ◁ (assocNat (𝟙 T) (𝟙 t) (runitInv u)).inv ⊗≫ assocInv T t u ◁ ((tensorIdLeft T t (runitInv u)).hom ▷ assoc T t (u ⊗ unitObj B)) ⊗≫ assocInv T t u ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B)) ⊗≫ (runitInvNaturalityWeak (assocInv T t u)).hom ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫ runitInv (T ⊗ (t ⊗ u)) ◁ (lunitPentCellMirror u t T).hom ⊗≫ 𝟙 _) ⊗≫
          (runitInvNaturalityWeak (assoc T t u)).hom ▷ (assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [lunitInvTensorMirror_tensor_weak]
    _ = 𝟙 _ ⊗≫
          (assoc T t u ◁ (assocCounit T t u).inv) ▷ (𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u)) ⊗≫
          (assoc T t u ≫ assocInv T t u) ◁ (k16Gen T t (runitInv u)).hom ⊗≫
          (assoc T t u ≫ assocInv T t u) ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B)) ⊗≫
          assoc T t u ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B))) ⊗≫
          assoc T t u ◁ (runitInv (T ⊗ (t ⊗ u)) ◁ (lunitPentCellMirror u t T).hom) ⊗≫
          (runitInvNaturalityWeak (assoc T t u)).hom ▷ (assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))) ⊗≫
          𝟙 _ := by
        simp only [k16Gen, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫
          ((assocUnit T t u).hom ▷ (assoc T t u ≫ (𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u))) ≫ (assoc T t u ≫ assocInv T t u) ◁ ((k16Gen T t (runitInv u)).hom ≫ (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B))) ⊗≫
          assoc T t u ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B))) ⊗≫
          assoc T t u ◁ (runitInv (T ⊗ (t ⊗ u)) ◁ (lunitPentCellMirror u t T).hom) ⊗≫
          (runitInvNaturalityWeak (assoc T t u)).hom ▷ (assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [hTri]
        bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 _ ◁ ((k16Gen T t (runitInv u)).hom ≫ (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B)) ≫ (assocUnit T t u).hom ▷ ((runitInv ((T ⊗ t) ⊗ u) ≫ assoc (T ⊗ t) u (unitObj B)) ≫ assoc T t (u ⊗ unitObj B))) ⊗≫
          assoc T t u ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B))) ⊗≫
          assoc T t u ◁ (runitInv (T ⊗ (t ⊗ u)) ◁ (lunitPentCellMirror u t T).hom) ⊗≫
          (runitInvNaturalityWeak (assoc T t u)).hom ▷ (assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫
          (k16Gen T t (runitInv u)).hom ⊗≫
          (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B) ⊗≫
          (assocUnit T t u).hom ▷ (runitInv ((T ⊗ t) ⊗ u) ≫ assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫
          assoc T t u ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B))) ⊗≫
          ((assoc T t u ≫ runitInv (T ⊗ (t ⊗ u))) ◁ (lunitPentCellMirror u t T).hom ≫ (runitInvNaturalityWeak (assoc T t u)).hom ▷ (assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B)))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (k16Gen T t (runitInv u)).hom ⊗≫
          (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B) ⊗≫
          (assocUnit T t u).hom ▷ (runitInv ((T ⊗ t) ⊗ u) ≫ assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫
          assoc T t u ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B))) ⊗≫
          ((runitInvNaturalityWeak (assoc T t u)).hom ▷ ((assocInv T t u ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ≫ (runitInv ((T ⊗ t) ⊗ u) ≫ (assoc T t u ⊗ₘ 𝟙 (unitObj B))) ◁ (lunitPentCellMirror u t T).hom) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          (k16Gen T t (runitInv u)).hom ⊗≫
          (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B) ⊗≫
          (assocUnit T t u).hom ▷ (runitInv ((T ⊗ t) ⊗ u) ≫ assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫
          (assoc T t u ◁ (runitInvNaturalityWeak (assocInv T t u)).hom ≫ (α_ _ _ _).inv ≫ (runitInvNaturalityWeak (assoc T t u)).hom ▷ (assocInv T t u ⊗ₘ 𝟙 (unitObj B))) ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫
          (runitInv ((T ⊗ t) ⊗ u) ≫ (assoc T t u ⊗ₘ 𝟙 (unitObj B))) ◁ (lunitPentCellMirror u t T).hom ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (k16Gen T t (runitInv u)).hom ⊗≫
          (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B) ⊗≫
          (assocUnit T t u).hom ▷ (runitInv ((T ⊗ t) ⊗ u) ≫ assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫
          ((α_ (assoc T t u) (assocInv T t u) (runitInv ((T ⊗ t) ⊗ u))).inv ≫ (runitInvNaturalityWeak (assoc T t u ≫ assocInv T t u)).hom ≫ runitInv ((T ⊗ t) ⊗ u) ◁ (tensorRightComp (assoc T t u) (assocInv T t u) (unitObj B)).inv ≫ (α_ _ _ _).inv) ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫
          (runitInv ((T ⊗ t) ⊗ u) ≫ (assoc T t u ⊗ₘ 𝟙 (unitObj B))) ◁ (lunitPentCellMirror u t T).hom ⊗≫
          𝟙 _ := by
        rw [runitInvNaturalityWeak_comp]
    _ = 𝟙 _ ⊗≫
          (k16Gen T t (runitInv u)).hom ⊗≫
          (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B) ⊗≫
          ((assocUnit T t u).hom ≫ (assocUnit T t u).inv) ▷ (runitInv ((T ⊗ t) ⊗ u) ≫ assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫
          runitInv ((T ⊗ t) ⊗ u) ◁ ((((tensorFun B).mapId ((T ⊗ t) ⊗ u, unitObj B)).inv ≫ ((tensorFun B).map₂Iso (Iso.prod (assocUnit T t u).symm (Iso.refl (𝟙 (unitObj B))))).inv ≫ (tensorRightComp (assoc T t u) (assocInv T t u) (unitObj B)).inv) ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B))) ⊗≫
          (runitInv ((T ⊗ t) ⊗ u) ≫ (assoc T t u ⊗ₘ 𝟙 (unitObj B))) ◁ (lunitPentCellMirror u t T).hom ⊗≫
          𝟙 _ := by
        rw [hNat, lunitInvNaturalityWeakMirror_id_dc, unitSwapIso_hom]
        simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
        bicategory
    _ = 𝟙 _ ⊗≫
          (k16Gen T t (runitInv u)).hom ⊗≫
          (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B) ⊗≫
          runitInv ((T ⊗ t) ⊗ u) ◁ ((whiskerRightEquivCounit (assocUnit T t u).symm (unitObj B)).inv ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B))) ⊗≫
          (runitInv ((T ⊗ t) ⊗ u) ≫ (assoc T t u ⊗ₘ 𝟙 (unitObj B))) ◁ (lunitPentCellMirror u t T).hom ⊗≫
          𝟙 _ := by
        rw [Iso.hom_inv_id]; rw [id_whiskerRight]
        simp only [whiskerRightEquivCounit, Iso.trans_inv, Category.assoc]
        bicategory
    _ = 𝟙 _ ⊗≫
          (k16Gen T t (runitInv u)).hom ⊗≫
          (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B) ⊗≫
          runitInv ((T ⊗ t) ⊗ u) ◁ (𝟙 _ ⊗≫ (whiskerRightEquivCounit (assocUnit T t u).symm (unitObj B)).inv ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫ (assoc T t u ⊗ₘ 𝟙 (unitObj B)) ◁ ((pentagonCellMirror T t u (unitObj B)).inv ▷ assoc T t (u ⊗ unitObj B)) ⊗≫ (assoc T t u ⊗ₘ 𝟙 (unitObj B)) ◁ (assoc T (t ⊗ u) (unitObj B) ◁ ((𝟙 T ⊗ₘ assoc t u (unitObj B)) ◁ (assocCounit T t (u ⊗ unitObj B)).hom)) ⊗≫ 𝟙 _ : assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B) ⟶ (assoc T t u ⊗ₘ 𝟙 (unitObj B)) ≫ assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))) ⊗≫
          𝟙 _ := by
        simp only [lunitPentCellMirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
        bicategory
    _ = 𝟙 _ ⊗≫
          (k16Gen T t (runitInv u)).hom ⊗≫
          (runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B) ⊗≫
          runitInv ((T ⊗ t) ⊗ u) ◁ (𝟙 _ ⊗≫ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ◁ (whiskerLeftEquivCounit T (assocCounit t u (unitObj B))).inv ⊗≫ (pentShiftRight T t u (unitObj B)).inv ▷ (𝟙 T ⊗ₘ assoc t u (unitObj B)) ⊗≫ 𝟙 _) ⊗≫
          𝟙 _ := by
        rw [pentagonCellMirror_shift_eq_pentShiftRight_inv]
    _ = _ := by bicategory

end Alpha


section LemA

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A)

private theorem map₂_id_fst_dc_mirror (Q : B) {X Z : B} (f : X ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 Q) ×ₘ 𝟙 f) =
      𝟙 (𝟙 Q ⊗ₘ f) := by
  rw [show (𝟙 (𝟙 Q) ×ₘ 𝟙 f : (𝟙 Q, f) ⟶ (𝟙 Q, f)) = 𝟙 _ from rfl, PrelaxFunctor.map₂_id]

/-- Mirror of `double_slot_pass_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (A) the double-slot pass: `frontMergeMirror C Y A₁` lifted into `((−) ⊗ U_{A₂}) ⊗ U_W` (the first four cells of `frontConv₂Mirror`), then
`a_{Y⊗A₁,A₂,W}` past the three merged letters (`k16Gen`), equals `a` past the two unmerged letters (`k12MirrorGen` ×2), then `frontMergeMirror C Y A₁`
lifted into `(−) ⊗ U_{A₂⊗W}` (`frontStepMirror`): `k16Gen_natural` at `frontMergeMirror` and `k16Gen_comp` on both composite letters. -/
private theorem double_slot_pass_dc_mirror :
    (𝟙 _ ⊗≫ assoc W A₂ (A₁ ⊗ Y) ◁ ((tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (frontStepMirror C (K := A₁) (W := A₂)).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) ((𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))).inv ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y))) ◁ (tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))).inv) ⊗≫ (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ ((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).hom) ⊗≫ 𝟙 _ : assoc W A₂ (A₁ ⊗ Y) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ assoc A₁ Y (A' ⊗ A)) ≫ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) =
      𝟙 _ ⊗≫
      (k12MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
      (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (k12MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ⊗≫
      (frontStepMirror (K := A₁) (W := W ⊗ A₂) C).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
      𝟙 _ := by
  have hk1 : (k12MirrorGen W A₂ A₁ (runitInv Y)).hom = (k16Gen W A₂ (𝟙 A₁ ⊗ₘ runitInv Y)).hom := rfl
  have hk2 : (k12MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom = (k16Gen W A₂ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom := rfl
  have hN := k16Gen_natural W A₂ (frontMergeMirror C Y A₁).hom
  have hcE := k16Gen_comp W A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))
  have hcE' := k16Gen_comp W A₂ (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))
  have hcg := k16Gen_comp W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))
  -- the slot-lifted `frontStepMirror (K := A₁) (W := A₂)` split into its cells (stated, not rewritten in place: DS's lesson C1a)
  have hsplit : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorLeftComp A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A₂) ×ₘ (frontMergeMirror C Y A₁).hom) ≫ (tensorLeftComp A₂ (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).inv ≫ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ (tensorLeftComp A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).inv) : 𝟙 W ×ₘ ((𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ≫ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ 𝟙 W ×ₘ ((𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) ≫ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) = (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A₂) ×ₘ (frontMergeMirror C Y A₁).hom)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).inv) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A)))).inv ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y))) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).inv) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) ((𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))).hom := by
    rw [map₂_comp_fst_id_mirror, map₂_comp_fst_id_mirror, map₂_comp_fst_id_mirror, tensorLeft_map₂_whiskerLeft_weak]
  rw [hk1, hk2, frontStepMirror_hom_eq, frontStepMirror_hom_eq]
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv]
  rw [hsplit]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← cancel_mono ((𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ (α_ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) (𝟙 (W ⊗ A₂) ⊗ₘ assoc A₁ Y (A' ⊗ A)) (assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))))).inv ≫ (α_ (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ assoc A₁ Y (A' ⊗ A))) (assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))))).inv ≫ (((𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ (tensorLeftComp (W ⊗ A₂) (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).hom ≫ (tensorLeftComp (W ⊗ A₂) (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).hom) ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))))]
  calc _ = 𝟙 _ ⊗≫
        assoc W A₂ (A₁ ⊗ Y) ◁ ((tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom)) ⊗≫
        assoc W A₂ (A₁ ⊗ Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A₂) ×ₘ (frontMergeMirror C Y A₁).hom)) ⊗≫
        assoc W A₂ (A₁ ⊗ Y) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).inv) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A)))).inv) ⊗≫
        ((assoc W A₂ (A₁ ⊗ Y) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).inv) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))).inv) ≫ (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))))) ⊗≫
        (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
        (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ ((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).hom) ⊗≫
        (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ ((tensorLeftComp (W ⊗ A₂) (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
        (tensorLeftComp (W ⊗ A₂) (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          assoc W A₂ (A₁ ⊗ Y) ◁ ((tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom)) ⊗≫
          assoc W A₂ (A₁ ⊗ Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A₂) ×ₘ (frontMergeMirror C Y A₁).hom)) ⊗≫
          assoc W A₂ (A₁ ⊗ Y) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).inv) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) (𝟙 A₂ ⊗ₘ ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A)))).inv) ⊗≫
          ((k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A)))) ≫ ((𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ≫ assoc W A₂ ((A₁ ⊗ Y) ⊗ unitObj B)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).inv) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))).inv)) ⊗≫
          (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
          (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ ((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).hom) ⊗≫
          (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ ((tensorLeftComp (W ⊗ A₂) (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
          (tensorLeftComp (W ⊗ A₂) (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          assoc W A₂ (A₁ ⊗ Y) ◁ ((tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom)) ⊗≫
          (assoc W A₂ (A₁ ⊗ Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A₂) ×ₘ (frontMergeMirror C Y A₁).hom)) ≫ (k16Gen W A₂ (runitInv (A₁ ⊗ Y) ≫ (𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).hom) ⊗≫
          𝟙 _ := by
        rw [hcE', hcg]
        bicategory
    _ = 𝟙 _ ⊗≫
          assoc W A₂ (A₁ ⊗ Y) ◁ ((tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom)) ⊗≫
          ((k16Gen W A₂ ((𝟙 A₁ ⊗ₘ runitInv Y) ≫ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ A₂)) ×ₘ (frontMergeMirror C Y A₁).hom) ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [hN]
    _ = 𝟙 _ ⊗≫
          assoc W A₂ (A₁ ⊗ Y) ◁ (((tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom)) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).inv) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).inv)) ⊗≫
          (k16Gen W A₂ (𝟙 A₁ ⊗ₘ runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (k16Gen W A₂ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ⊗≫
          (tensorLeftComp (W ⊗ A₂) (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
          (tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ A₂)) ×ₘ (frontMergeMirror C Y A₁).hom) ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
          𝟙 _ := by
        rw [hcE]
        bicategory
    _ = 𝟙 _ ⊗≫
          (k16Gen W A₂ (𝟙 A₁ ⊗ₘ runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (k16Gen W A₂ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ⊗≫
          (tensorLeftComp (W ⊗ A₂) (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
          (tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ A₂)) ×ₘ (frontMergeMirror C Y A₁).hom) ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
          𝟙 _ := by
        rw [show ((tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom)) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (tensorLeftComp A₂ (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).inv) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).inv) = 𝟙 _ from by
          rw [Category.assoc, ← Category.assoc ((tensorFun B).map₂ _), ← map₂_comp_fst_id_mirror, Iso.hom_inv_id, map₂_id_fst_dc_mirror, Category.id_comp, Iso.hom_inv_id]]
        rw [whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫
          (k16Gen W A₂ (𝟙 A₁ ⊗ₘ runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
          (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (k16Gen W A₂ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ⊗≫
          (tensorLeftComp (W ⊗ A₂) (𝟙 A₁ ⊗ₘ runitInv Y) (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
          (tensorFun B).map₂ (𝟙 (𝟙 (W ⊗ A₂)) ×ₘ (frontMergeMirror C Y A₁).hom) ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
          (((tensorLeftComp (W ⊗ A₂) (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).inv ≫ (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ (tensorLeftComp (W ⊗ A₂) (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).inv) ≫ ((𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ (tensorLeftComp (W ⊗ A₂) (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).hom ≫ (tensorLeftComp (W ⊗ A₂) (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).hom)) ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
          𝟙 _ := by
        rw [show ((tensorLeftComp (W ⊗ A₂) (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).inv ≫ (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ (tensorLeftComp (W ⊗ A₂) (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).inv) ≫ ((𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ (tensorLeftComp (W ⊗ A₂) (𝟙 (A₁ ⊗ Y) ⊗ₘ C) (assoc A₁ Y (A' ⊗ A))).hom ≫ (tensorLeftComp (W ⊗ A₂) (runitInv (A₁ ⊗ Y)) ((𝟙 (A₁ ⊗ Y) ⊗ₘ C) ≫ assoc A₁ Y (A' ⊗ A))).hom) = 𝟙 _ from by
          simp only [Category.assoc]; rw [whiskerLeft_inv_hom_assoc]; rw [Iso.inv_hom_id]]
        rw [id_whiskerRight]
        bicategory
    _ = _ := by bicategory

end LemA


section Beta

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `wREU_eq_wREC_symm_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). the whiskered unit of `a ⊗ U_W` is the inverse of `prefixRegroupNoFMirror`'s middle cell (the whiskered counit of `(a, a)`). -/
private theorem wREUMirror_eq_wREC_symm_dc (Bx : B) :
    whiskerLeftEquivUnit W (assocCounit A₂ (A₁ ⊗ Y) Bx).symm =
      (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) Bx)).symm := by
  ext
  simp only [whiskerLeftEquivUnit, whiskerLeftEquivCounit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]

/-- Mirror of `compNat_assocNatFirst_k6Gen_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). the two `a`-squares at `(C, U, U)` with the unit constraints absorbed (`assocInvNatLast`, `k16Gen`) paste as the raw ones. -/
private theorem compNatMirror_assocNatFirst_k6Gen_dc :
    compNat (assocInvNatLast A₂ (A₁ ⊗ Y) C) (k16Gen A₂ (A₁ ⊗ Y) C).symm =
      compNat (assocInvNat (𝟙 A₂) (𝟙 (A₁ ⊗ Y)) C) (assocNat (𝟙 A₂) (𝟙 (A₁ ⊗ Y)) C) := by
  have hk : (k16Gen A₂ (A₁ ⊗ Y) C).symm = whiskerRightIso (tensorIdLeft A₂ (A₁ ⊗ Y) C).symm (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≪≫ assocNat (𝟙 A₂) (𝟙 (A₁ ⊗ Y)) C := by
    ext; simp [k16Gen]
  rw [hk, assocInvNatLast, compNat_conj_middle]
  congr 1
  ext; simp

/-- Mirror of `insert_natural_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (N) the whiskered unit `(a ⊗ U_W) ⊙ (a ⊗ U_W)` inserted is natural along `C`: the modification axiom of `assocCounit` at `(C, U, U)`
lifted into the strand `W` (`whiskerLeftEquivUnit_isModif`), with the kit's letters `leftStrandLift (assocInvNatLast …)`,
`leftStrandLift (k16Gen …)`. -/
private theorem insert_natural_dc_mirror :
    IsModif (idNat (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) (compNat (leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W) (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).symm) (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (unitObj B))).inv := by
  have h : IsModif (idNat (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) (compNat (assocInvNatLast A₂ (A₁ ⊗ Y) C) (k16Gen A₂ (A₁ ⊗ Y) C).symm) (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A)).symm.hom (assocCounit A₂ (A₁ ⊗ Y) (unitObj B)).symm.hom := by
    rw [compNatMirror_assocNatFirst_k6Gen_dc]
    exact (assocCounit_isModif (𝟙 A₂) (𝟙 (A₁ ⊗ Y)) C).symm
  have hN := whiskerLeftEquivUnit_isModif h W
  rw [← leftStrandLift_eq_whiskerNatLeft, ← leftStrandLift_eq_whiskerNatLeft, ← leftStrandLift_symm, wREUMirror_eq_wREC_symm_dc, wREUMirror_eq_wREC_symm_dc] at hN
  simpa only [Iso.symm_hom] using hN

/-- Mirror of `regroup_pass_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (β) `C` passes the regrouping `prefixRegroupNoFMirror` (its `pentShiftRight` and the `(a ⊗ U)(a ⊗ U)` insert) : the regrouping at `I` followed
by `C` passing the three letters `U_I ⊗ a`, `a_{I,Z₁⊗A₂,W}`, `a_{I,Z₁,A₂} ⊗ U_W` (`blockInterchange`, `k16Gen`, slot `k16Gen`) equals `C` passing
the two letters `a_{I,Z₁,A₂⊗W}`, `a_{I⊗Z₁,A₂,W}` (`k16Gen`, `k12MirrorGen`) followed by the regrouping at `A ⊗ A'`
(`pentShiftRight_isModif_weak` at `C`, and `insert_natural_dc_mirror`). -/
private theorem regroup_pass_dc_mirror :
    (𝟙 _ ⊗≫ ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B) ≫ assoc W A₂ ((A₁ ⊗ Y) ⊗ unitObj B)) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (unitObj B))).inv) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ⊗≫ ((pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)).inv ▷ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B))) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ⊗≫ ((assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) ◁ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ⊗≫ (assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ⊗≫ (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ⊗≫ 𝟙 _ : assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B) ≫ assoc W A₂ ((A₁ ⊗ Y) ⊗ unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ⟶ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) =
      𝟙 _ ⊗≫
      assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B) ◁ (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ⊗≫
      (k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)) ⊗≫
      (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A) ≫ assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv) ⊗≫
      (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ⊗≫
      𝟙 _ := by
  -- the pentagon letter passes `C` (`pentShiftRight_isModif_weak` at `C`, read with the inverse squares: `C` moving left)
  have hP0 : (whiskerLeftIso (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) (pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A))).hom ≫ (compNat (k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).symm (compNat (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).symm (leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W))).hom = (compNat (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C) (k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).symm).hom ≫ (whiskerRightIso (pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)) (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C))).hom := by
    simpa only [whiskerLeftIso_hom, whiskerRightIso_hom] using (pentShiftRight_isModif_weak (u := C) (A₁ ⊗ Y) A₂ W).eq
  have hP1 : (whiskerRightIso (pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)) (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C))).inv ≫ (compNat (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C) (k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).symm).inv = (compNat (k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).symm (compNat (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).symm (leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W))).inv ≫ (whiskerLeftIso (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) (pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hP0
  have hP' : (pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)).inv ▷ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ ((α_ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C))).hom ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ≫ (α_ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) (𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A))).inv ≫ (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (α_ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A))).hom) = ((α_ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B)))) (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C))).hom ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ◁ ((α_ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B))) (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C))).hom ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ◁ (leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W).inv ≫ (α_ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A)))).inv ≫ (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (α_ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A)))).hom) ≫ (α_ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))))).inv ≫ (k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ≫ (α_ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))))).hom) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ (pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv := by
    simpa only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] using hP1
  -- the insert passes `C` (`insert_natural_dc_mirror`, solved for the insert at `I` followed by `C` passing `a•_{I,Z₁,A₂} ⊗ U`)
  have hN := (insert_natural_dc_mirror C (A₁ := A₁) (A₂ := A₂) (W := W) (Y := Y)).eq
  simp only [compNat_hom, idNat_hom, Iso.symm_hom, Category.assoc] at hN
  have hN' : (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (unitObj B))).inv ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (α_ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B))) (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))).hom ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B))) ◁ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom = (λ_ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))).hom ≫ (ρ_ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))).inv ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv ≫ (α_ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))) (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))).inv ≫ (leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (α_ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B))) (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))).hom := by
    rw [← cancel_mono ((𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B))) ◁ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).inv ≫ (α_ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B))) (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))).inv)]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc]
    rw [hN]
    simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫
        ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B)))) ◁ ((whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (unitObj B))).inv ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ⊗≫
        ((pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)).inv ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B))) ◁ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom) ⊗≫
        ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
        (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B)))) ◁ ((whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (unitObj B))).inv ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ⊗≫
          (((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B)))) ◁ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ≫ (pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)).inv ▷ ((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))))) ⊗≫
          ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫
          ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B)))) ◁ ((whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (unitObj B))).inv ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (α_ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B))) (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))).hom ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B))) ◁ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom) ⊗≫
          (pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)).inv ▷ ((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B)))) ◁ ((λ_ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))).hom ≫ (ρ_ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))).inv ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv ≫ (α_ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))) (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))).inv ≫ (leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (α_ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B))) (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))).hom) ⊗≫
          (pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)).inv ▷ ((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [hN']
    _ = 𝟙 _ ⊗≫
          ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B)))) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv) ⊗≫
          ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B)))) ◁ ((leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          ((pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)).inv ▷ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ ((α_ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C))).hom ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ◁ (k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ≫ (α_ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) (𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A))).inv ≫ (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (α_ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A))).hom)) ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B)))) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv) ⊗≫
          ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B)))) ◁ ((leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          (((α_ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B)))) (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C))).hom ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ◁ ((α_ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (unitObj B))) (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C))).hom ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ◁ (leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W).inv ≫ (α_ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A)))).inv ≫ (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (α_ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A)))).hom) ≫ (α_ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))))).inv ≫ (k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ≫ (α_ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))))).hom) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ (pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv) ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ⊗≫
          𝟙 _ := by
        rw [hP']
    _ = 𝟙 _ ⊗≫
          ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B)))) ◁ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv) ⊗≫
          ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B)))) ◁ (((leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W).hom ≫ (leftStrandLift (assocInvNatLast A₂ (A₁ ⊗ Y) C) W).inv) ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ ((𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))))) ⊗≫
          (k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv ≫ ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ◁ (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom) ▷ ((𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))))) ⊗≫
          (k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [Iso.hom_inv_id]; rw [id_whiskerRight]; rw [whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫
          (((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ◁ (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom) ▷ 𝟙 _ ≫ ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv) ⊗≫
          (k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ◁ (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ⊗≫
          ((((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv ≫ ((k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ▷ ((𝟙 W ⊗ₘ (assocInv A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))))) ⊗≫
          (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ◁ (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ⊗≫
          (((k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ▷ 𝟙 _ ≫ (((𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A))) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv) ⊗≫
          (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end Beta


section Core

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `frontStep_hom_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `frontStepMirror` in the two kit letters: the slot `runitInvTensor` and the strand lift of `k16Gen`. -/
private theorem frontStepMirror_hom_dc {K : B} :
    (frontStepMirror (W := W) (Y := Y) (K := K) C).hom =
      (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor K Y).hom) ≫ (tensorLeftComp W (runitInv (K ⊗ Y)) (assoc K Y (unitObj B))).inv) ▷ (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≫ (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ runitInv (K ⊗ Y)) ◁ (leftStrandLift (k16Gen K Y C) W).hom := by
  simp only [frontStepMirror, leftStrandLift, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- Mirror of `pRNF_inv_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `prefixRegroupNoFMirror⁻¹` as a chain: `k16Gen a⁻¹`, the insert `(a ⊗ U)(a ⊗ U)` (the whiskered counit of `(a, a)` inverted), `pentShiftRight⁻¹`. -/
private theorem pRNFMirror_inv_dc :
    (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv =
      𝟙 _ ⊗≫
      (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).inv ⊗≫
      (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ◁ ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ◁ ((whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
      (pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
      𝟙 _ := by
  simp only [prefixRegroupNoFMirror, whiskerLeftEquivCounit, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]
  bicategory

/-- Mirror of `core_rhs_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (core, right route) the right side of B2″ brought to the common form after (β). -/
private theorem core_rhs_dc_mirror :
    (𝟙 _ ⊗≫ (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ◁ ((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).hom) ⊗≫ (frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((𝟙 (W ⊗ A₂) ⊗ₘ (assoc A₁ Y (A' ⊗ A))) ≫ (assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))))) ⊗≫ ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ : (assoc W A₂ (A₁ ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (runitInv (A₁ ⊗ Y)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))) ⟶ (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) =
      𝟙 _ ⊗≫
      (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
      (runitInvTensor (W ⊗ A₂) (A₁ ⊗ Y)).hom ▷ (((assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
      (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 _ ⊗≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ◁ (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ⊗≫ (k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ⊗≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ (((assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv) ⊗≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫ 𝟙 _ : (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ⟶ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
      𝟙 _ := by
  rw [pRNFMirror_inv_dc]
  calc _ = 𝟙 _ ⊗≫
        (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
        (𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
        (((𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).hom ≫ (frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((𝟙 (W ⊗ A₂) ⊗ₘ (assoc A₁ Y (A' ⊗ A))) ≫ (assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))))) ⊗≫
        ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A))) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).inv ⊗≫
        ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ◁ ((whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
        ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          (𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          ((frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ≫ ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A))) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).hom) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A))) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).inv ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ◁ ((whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          (𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          (frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A))) ◁ ((k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).hom ≫ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).inv) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ◁ ((whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          ((𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ≫ (runitInvTensor (W ⊗ A₂) (A₁ ⊗ Y)).hom ▷ (((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ◁ ((whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          𝟙 _ := by
        rw [Iso.hom_inv_id]; rw [whiskerLeft_id]; rw [frontMergeMirror_hom]
        bicategory
    _ = 𝟙 _ ⊗≫
          (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          ((runitInvTensor (W ⊗ A₂) (A₁ ⊗ Y)).hom ▷ (((assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ≫ ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B))) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ ((assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ◁ ((whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- Mirror of `core_lhs_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (core, left route) the left side of B2″ brought to the common form: reorder the `C`-cells behind the `L•`-cells, then (α) and (β). -/
private theorem core_lhs_dc_mirror :
    (𝟙 _ ⊗≫ (assoc W A₂ (A₁ ⊗ Y)) ◁ ((frontStepMirror (Y := A₁ ⊗ Y) (K := A₂) (W := W) C).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (passFrontMirror C (assoc W A₂ (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ 𝟙 _ : (assoc W A₂ (A₁ ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (runitInv (A₁ ⊗ Y)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))) ⟶ (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) =
      𝟙 _ ⊗≫
      (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
      (runitInvTensor (W ⊗ A₂) (A₁ ⊗ Y)).hom ▷ (((assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
      (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 _ ⊗≫ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ◁ (k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ⊗≫ (k16Gen (W ⊗ A₂) (A₁ ⊗ Y) C).hom ▷ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A))) ⊗≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ (((assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (A' ⊗ A)))) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (A' ⊗ A))).inv) ⊗≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (A' ⊗ A)).inv ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫ 𝟙 _ : (assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B)) ≫ (assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ⟶ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
      𝟙 _ := by
  rw [frontStepMirror_hom_dc, passFrontMirror_hom, frontMergeMirror_hom, passCoreMirror_hom]
  calc _ = 𝟙 _ ⊗≫
        (assoc W A₂ (A₁ ⊗ Y)) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor A₂ (A₁ ⊗ Y)).hom) ≫ (tensorLeftComp W (runitInv (A₂ ⊗ (A₁ ⊗ Y))) (assoc A₂ (A₁ ⊗ Y) (unitObj B))).inv) ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
        (assoc W A₂ (A₁ ⊗ Y)) ◁ ((𝟙 W ⊗ₘ (runitInv (A₂ ⊗ (A₁ ⊗ Y)))) ◁ ((leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ≫ (runitInvTensor W (A₂ ⊗ (A₁ ⊗ Y))).hom ▷ (((𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
        ((assoc W A₂ (A₁ ⊗ Y)) ≫ (runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))))) ◁ ((k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
        (runitInvNaturalityWeak (assoc W A₂ (A₁ ⊗ Y))).hom ▷ ((𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
        (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (assoc W A₂ (A₁ ⊗ Y)) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor A₂ (A₁ ⊗ Y)).hom) ≫ (tensorLeftComp W (runitInv (A₂ ⊗ (A₁ ⊗ Y))) (assoc A₂ (A₁ ⊗ Y) (unitObj B))).inv) ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          (assoc W A₂ (A₁ ⊗ Y)) ◁ ((runitInvTensor W (A₂ ⊗ (A₁ ⊗ Y))).hom ▷ (((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ≫ ((runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y)))) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B))) ◁ ((leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          ((assoc W A₂ (A₁ ⊗ Y)) ≫ (runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))))) ◁ ((k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          (runitInvNaturalityWeak (assoc W A₂ (A₁ ⊗ Y))).hom ▷ ((𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          (assoc W A₂ (A₁ ⊗ Y)) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor A₂ (A₁ ⊗ Y)).hom) ≫ (tensorLeftComp W (runitInv (A₂ ⊗ (A₁ ⊗ Y))) (assoc A₂ (A₁ ⊗ Y) (unitObj B))).inv) ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          (assoc W A₂ (A₁ ⊗ Y)) ◁ ((runitInvTensor W (A₂ ⊗ (A₁ ⊗ Y))).hom ▷ (((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          (((assoc W A₂ (A₁ ⊗ Y)) ≫ (runitInv (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))))) ◁ (𝟙 _ ⊗≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) ◁ ((leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ 𝟙 _ : (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) ≫ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))) ⟶ ((𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A))) ≫ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ≫ (runitInvNaturalityWeak (assoc W A₂ (A₁ ⊗ Y))).hom ▷ (((𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A))) ≫ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))))) ⊗≫
          (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (assoc W A₂ (A₁ ⊗ Y)) ◁ (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor A₂ (A₁ ⊗ Y)).hom) ≫ (tensorLeftComp W (runitInv (A₂ ⊗ (A₁ ⊗ Y))) (assoc A₂ (A₁ ⊗ Y) (unitObj B))).inv) ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          (assoc W A₂ (A₁ ⊗ Y)) ◁ ((runitInvTensor W (A₂ ⊗ (A₁ ⊗ Y))).hom ▷ (((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          ((runitInvNaturalityWeak (assoc W A₂ (A₁ ⊗ Y))).hom ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) ≫ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ≫ ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B))) ◁ (𝟙 _ ⊗≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) ◁ ((leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ 𝟙 _ : (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) ≫ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))) ⟶ ((𝟙 (W ⊗ (A₂ ⊗ (A₁ ⊗ Y))) ⊗ₘ C) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A))) ≫ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))))) ⊗≫
          (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          (𝟙 _ ⊗≫ assoc W A₂ (A₁ ⊗ Y) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (runitInvTensor A₂ (A₁ ⊗ Y)).hom) ≫ (tensorLeftComp W (runitInv (A₂ ⊗ (A₁ ⊗ Y))) (assoc A₂ (A₁ ⊗ Y) (unitObj B))).inv) ⊗≫ assoc W A₂ (A₁ ⊗ Y) ◁ ((runitInvTensor W (A₂ ⊗ (A₁ ⊗ Y))).hom ▷ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B))) ⊗≫ (runitInvNaturalityWeak (assoc W A₂ (A₁ ⊗ Y))).hom ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B))) ⊗≫ 𝟙 _ : assoc W A₂ (A₁ ⊗ Y) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y))) ⟶ runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ≫ (assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B))) ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 _ ⊗≫ (((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B))) ◁ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ⊗≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫ (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫ 𝟙 _ : ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ⟶ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 _ ⊗≫ (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ⊗≫ (runitInvTensor (W ⊗ A₂) (A₁ ⊗ Y)).hom ▷ assoc W A₂ ((A₁ ⊗ Y) ⊗ unitObj B) ⊗≫ runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ◁ ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B) ≫ assoc W A₂ ((A₁ ⊗ Y) ⊗ unitObj B)) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (unitObj B))).inv) ⊗≫ runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ◁ ((pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)).inv ▷ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B))) ⊗≫ 𝟙 _ : assoc W A₂ (A₁ ⊗ Y) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y))) ⟶ runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ≫ (assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B))) ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 _ ⊗≫ (((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B))) ◁ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ⊗≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫ (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ ((assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ⊗≫ 𝟙 _ : ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ⟶ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)))) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          𝟙 _ := by
        rw [lunitInvMirror_front_assocInv_dc]
    _ = 𝟙 _ ⊗≫
          (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          (runitInvTensor (W ⊗ A₂) (A₁ ⊗ Y)).hom ▷ (((assoc W A₂ ((A₁ ⊗ Y) ⊗ (unitObj B))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ◁ ((𝟙 _ ⊗≫ ((assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B) ≫ assoc W A₂ ((A₁ ⊗ Y) ⊗ unitObj B)) ◁ (whiskerLeftEquivCounit W (assocCounit A₂ (A₁ ⊗ Y) (unitObj B))).inv) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ⊗≫ ((pentShiftRight W A₂ (A₁ ⊗ Y) (unitObj B)).inv ▷ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (unitObj B))) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ⊗≫ ((assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (unitObj B)) ◁ (leftStrandLift (k16Gen A₂ (A₁ ⊗ Y) C) W).hom ⊗≫ (assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (unitObj B)) ◁ ((k16Gen W (A₂ ⊗ (A₁ ⊗ Y)) C).hom ▷ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ⊗≫ (blockInterchange (assoc W A₂ (A₁ ⊗ Y)) C).inv ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ⊗≫ 𝟙 _ : assoc (W ⊗ A₂) (A₁ ⊗ Y) (unitObj B) ≫ assoc W A₂ ((A₁ ⊗ Y) ⊗ unitObj B) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ⟶ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = _ := by
        rw [regroup_pass_dc_mirror]

/-- Mirror of `b2_core_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). B2″: the left route equals the right route after the double-slot pass. -/
private theorem b2_core_dc_mirror :
    (𝟙 _ ⊗≫ (assoc W A₂ (A₁ ⊗ Y)) ◁ ((frontStepMirror (Y := A₁ ⊗ Y) (K := A₂) (W := W) C).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (passFrontMirror C (assoc W A₂ (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ 𝟙 _ : (assoc W A₂ (A₁ ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (runitInv (A₁ ⊗ Y)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))) ⟶ (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) =
      (𝟙 _ ⊗≫ (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ◁ ((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).hom) ⊗≫ (frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((𝟙 (W ⊗ A₂) ⊗ₘ (assoc A₁ Y (A' ⊗ A))) ≫ (assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))))) ⊗≫ ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ : (assoc W A₂ (A₁ ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (runitInv (A₁ ⊗ Y)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))) ⟶ (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) := by
  rw [core_lhs_dc_mirror, core_rhs_dc_mirror]

end Core

section B2Helpers

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A) (Φ₂ : unitObj B ⟶ (W ⊗ A₂) ⊗ (A₁ ⊗ Y))

/-- Mirror of `b2_lhs_hom_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (S1-L) the left side of B2, with the front identity's left side `B2′ₗ` isolated under `Φ₂` and the common tail
`passCoreMirror C Φ₂ ▷ _ ⊗≫ L• ◁ (C ⊗ U) ◁ (tensorLeftComp ▷ _)` behind it. -/
private theorem b2_lhs_hom_dc_mirror :
    (pextF₂Mirror C (Φ₂ ≫ assoc W A₂ (A₁ ⊗ Y))).hom =
      𝟙 _ ⊗≫
      Φ₂ ◁ (𝟙 _ ⊗≫ assoc W A₂ (A₁ ⊗ Y) ◁ (frontConv₂Mirror C).hom ⊗≫ (passFrontMirror C (assoc W A₂ (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫ 𝟙 _ : assoc W A₂ (A₁ ⊗ Y) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
      (passCoreMirror C Φ₂).hom ▷ ((assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorRightComp Φ₂ (assoc W A₂ (A₁ ⊗ Y)) (A' ⊗ A)).hom ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))))) ⊗≫
      𝟙 _ := by
  simp only [pextF₂Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id]
  rw [pext_hom_eq_passFront_mirror, passFrontMirror_comp]
  bicategory

/-- Mirror of `b2_rhs_hom_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (S1-R) the right side of B2: `pextF₁Mirror` and `passFrontMirror` unfolded, `prefixRegroupNoFMirror⁻¹` exchanged with `passCoreMirror C Φ₂ ▷ _` (disjoint
letters), the front identity's right side `B2′ᵣ` isolated under `Φ₂`, the same common tail behind it. -/
private theorem b2_rhs_hom_dc_mirror :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso Φ₂ (whiskerRightIso (k12MirrorGen W A₂ A₁ (runitInv Y)) (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))))) ≪⊗≫ whiskerLeftIso Φ₂ (whiskerLeftIso (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (k12MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C))) ≪⊗≫ whiskerRightIso (pextF₁Mirror C Φ₂) (assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ C) (whiskerLeftIso (Φ₂ ⊗ₘ 𝟙 (A' ⊗ A)) (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).symm)) ≪⊗≫ whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ C) (whiskerRightIso (tensorRightComp Φ₂ (assoc W A₂ (A₁ ⊗ Y)) (A' ⊗ A)) (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))))) ≪⊗≫ Iso.refl _ : (Φ₂ ≫ assoc W A₂ (A₁ ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≅ runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ C) ≫ ((Φ₂ ≫ assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))).hom =
      𝟙 _ ⊗≫
      Φ₂ ◁ (𝟙 _ ⊗≫ (k12MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (k12MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ⊗≫ (frontStepMirror (K := A₁) (W := W ⊗ A₂) C).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫ (frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((𝟙 (W ⊗ A₂) ⊗ₘ assoc A₁ Y (A' ⊗ A)) ≫ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫ (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ : assoc W A₂ (A₁ ⊗ Y) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
      (passCoreMirror C Φ₂).hom ▷ ((assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
      runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorRightComp Φ₂ (assoc W A₂ (A₁ ⊗ Y)) (A' ⊗ A)).hom ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))))) ⊗≫
      𝟙 _ := by
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id]
  rw [pextF₁Mirror_hom_passFront, passFrontMirror_hom]
  calc _ = 𝟙 _ ⊗≫
        Φ₂ ◁ ((k12MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))))) ⊗≫
        Φ₂ ◁ ((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (k12MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom) ⊗≫
        Φ₂ ◁ ((frontStepMirror (K := A₁) (W := W ⊗ A₂) C).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
        Φ₂ ◁ ((frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((𝟙 (W ⊗ A₂) ⊗ₘ assoc A₁ Y (A' ⊗ A)) ≫ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))))) ⊗≫
        ((passCoreMirror C Φ₂).hom ▷ (assoc (W ⊗ A₂) (A₁ ⊗ Y) (A' ⊗ A) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ assoc A₁ Y (A' ⊗ A)) ≫ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ≫ (runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ C) ≫ (Φ₂ ⊗ₘ 𝟙 (A' ⊗ A))) ◁ (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv) ⊗≫
        runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorRightComp Φ₂ (assoc W A₂ (A₁ ⊗ Y)) (A' ⊗ A)).hom ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          Φ₂ ◁ ((k12MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))))) ⊗≫
          Φ₂ ◁ ((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (k12MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom) ⊗≫
          Φ₂ ◁ ((frontStepMirror (K := A₁) (W := W ⊗ A₂) C).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
          Φ₂ ◁ ((frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((𝟙 (W ⊗ A₂) ⊗ₘ assoc A₁ Y (A' ⊗ A)) ≫ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))))) ⊗≫
          ((Φ₂ ≫ runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ≫ (passCoreMirror C Φ₂).hom ▷ ((assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))))) ⊗≫
          runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorRightComp Φ₂ (assoc W A₂ (A₁ ⊗ Y)) (A' ⊗ A)).hom ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- Mirror of `b2_front_dc` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (B2′) the front identity, `Φ₂` whiskered away. -/
private theorem b2_front_dc_mirror :
    (𝟙 _ ⊗≫ assoc W A₂ (A₁ ⊗ Y) ◁ (frontConv₂Mirror C).hom ⊗≫ (passFrontMirror C (assoc W A₂ (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫ 𝟙 _ : assoc W A₂ (A₁ ⊗ Y) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ (assoc W A₂ (A₁ ⊗ Y) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) =
      𝟙 _ ⊗≫
      (k12MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫
      (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (k12MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ⊗≫
      (frontStepMirror (K := A₁) (W := W ⊗ A₂) C).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫
      (frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((𝟙 (W ⊗ A₂) ⊗ₘ assoc A₁ Y (A' ⊗ A)) ≫ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
      (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫
      𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫
        (assoc W A₂ (A₁ ⊗ Y)) ◁ ((tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (frontStepMirror C (K := A₁) (W := A₂)).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) ((𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))).inv ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y))) ◁ (tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))).inv) ⊗≫
        (𝟙 _ ⊗≫ (assoc W A₂ (A₁ ⊗ Y)) ◁ ((frontStepMirror (Y := A₁ ⊗ Y) (K := A₂) (W := W) C).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (passFrontMirror C (assoc W A₂ (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ 𝟙 _ : (assoc W A₂ (A₁ ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (runitInv (A₁ ⊗ Y)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))) ⟶ (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
        𝟙 _ := by
        simp only [frontConv₂Mirror, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
        bicategory
    _ = 𝟙 _ ⊗≫
          (assoc W A₂ (A₁ ⊗ Y)) ◁ ((tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (frontStepMirror C (K := A₁) (W := A₂)).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) ((𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))).inv ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y))) ◁ (tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))).inv) ⊗≫
          (𝟙 _ ⊗≫ (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ (runitInv (A₁ ⊗ Y))) ◁ ((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).hom) ⊗≫ (frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((𝟙 (W ⊗ A₂) ⊗ₘ (assoc A₁ Y (A' ⊗ A))) ≫ (assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))))) ⊗≫ ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫ 𝟙 _ : (assoc W A₂ (A₁ ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (runitInv (A₁ ⊗ Y)))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A)))) ⟶ (runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C) ≫ ((assoc W A₂ (A₁ ⊗ Y)) ⊗ₘ 𝟙 (A' ⊗ A)) ≫ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (assoc A₂ (A₁ ⊗ Y) (A' ⊗ A))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (assoc A₁ Y (A' ⊗ A))))) ⊗≫
          𝟙 _ := by
        rw [b2_core_dc_mirror]
    _ = 𝟙 _ ⊗≫
          (𝟙 _ ⊗≫ assoc W A₂ (A₁ ⊗ Y) ◁ ((tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (frontStepMirror C (K := A₁) (W := A₂)).hom) ≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) ((𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))).inv ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y))) ◁ (tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))).inv) ⊗≫ (k16Gen W A₂ (runitInv (A₁ ⊗ Y))).hom ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ ((k16Gen W A₂ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ◁ ((𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ◁ (k16Gen W A₂ (assoc A₁ Y (A' ⊗ A))).hom) ⊗≫ 𝟙 _ : assoc W A₂ (A₁ ⊗ Y) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ assoc A₁ Y (A' ⊗ A)) ≫ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
          (frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((𝟙 (W ⊗ A₂) ⊗ₘ (assoc A₁ Y (A' ⊗ A))) ≫ (assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))))) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 _ ⊗≫ (k12MirrorGen W A₂ A₁ (runitInv Y)).hom ▷ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⊗≫ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) ◁ (k12MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C)).hom ⊗≫ (frontStepMirror (K := A₁) (W := W ⊗ A₂) C).hom ▷ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))) ⊗≫ 𝟙 _ : assoc W A₂ (A₁ ⊗ Y) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ⟶ (𝟙 (W ⊗ A₂) ⊗ₘ runitInv (A₁ ⊗ Y)) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 (W ⊗ A₂) ⊗ₘ assoc A₁ Y (A' ⊗ A)) ≫ assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ⊗≫
          (frontMergeMirror C (A₁ ⊗ Y) (W ⊗ A₂)).hom ▷ ((𝟙 (W ⊗ A₂) ⊗ₘ (assoc A₁ Y (A' ⊗ A))) ≫ (assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A))))) ⊗≫
          ((runitInv ((W ⊗ A₂) ⊗ (A₁ ⊗ Y))) ≫ (𝟙 ((W ⊗ A₂) ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ◁ (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).inv ⊗≫
          𝟙 _ := by
        rw [double_slot_pass_dc_mirror]
    _ = _ := by bicategory

end B2Helpers

section AssocInv

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A) (Φ₂ : unitObj B ⟶ (W ⊗ A₂) ⊗ (A₁ ⊗ Y))

/-- Mirror of `pextF₂_assocInv` (`SortBotLevelsCoevPeelAssoc`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(B2) The two-factor front at a prefix extended by `a`.** The two front pieces pass `a_{Y⊗A₁,A₂,W}` (`k12MirrorGen` at `L•_Y`, at `C ⊗ U_Y`),
the one-factor front at the shorter prefix (`pextF₁Mirror`, strand `A₂ ⊗ W`), and `a` is read back in the slot (`prefixRegroupNoFMirror⁻¹`) and merged
into the prefix (`tensorLeftComp`).
PROOF PLAN (lv; both sides are isomorphisms `Φ₂ ⊙ a ⊙ ((L•_Y ⊗ U) ⊗ U) ⊗ U ⊙ (((C ⊗ U) ⊗ U) ⊗ U) ⊗ U ≅ R•_I ⊙ (C ⊗ U) ⊙ (U_A ⊗ (Φ₂ ⊙ a)) ⊙
a ⊙ (a ⊗ U) ⊙ ((a ⊗ U) ⊗ U)`; prove `Iso.ext` on `.hom`):
(a) Left: `pextF₂Mirror` is `frontConv₂Mirror` then `pextMirror` (`SortBotLevelsCoevPeel.pextF₂`, `frontConv₂Mirror`); `pext_hom_eq_passFront_mirror` and `passFrontMirror_comp`
(`SortBotLevelsCoevPass`) at `Φ₂ ≫ a` give `Φ₂ ◁ passFrontMirror C a`, `passCoreMirror C Φ₂ ▷ _`, `tensorLeftComp (A ⊗ A') Φ₂ a`.
(b) Right: `pextF₁Mirror C Φ₂ = Φ₂ ◁ frontStepMirror ⊗≫ passFrontMirror C Φ₂ ▷ (a ⊗ U)` (`pextF₁Mirror_hom_passFront`, CoevBoxLHS, or unfold `pextF₁Mirror` +
`pext_hom_eq_passFront_mirror`), `passFrontMirror_hom`: `passFrontMirror C Φ₂ = Φ₂ ◁ frontMergeMirror C (Y ⊗ A₁) (A₂ ⊗ W) ≫ passCoreMirror C Φ₂ ▷ a`. Move
`prefixRegroupNoFMirror⁻¹` (acting after `U_A ⊗ Φ₂`) before `passCoreMirror C Φ₂ ▷ _` by `whisker_exchange` (disjoint letters). Both sides now end with
`passCoreMirror C Φ₂ ▷ _ ≫ L• ◁ (C ⊗ U) ◁ (tensorLeftComp … ▷ _)`; cancel them (`cancel_mono`/`Iso.cancel_iso_hom_right`).
(c) What remains is the front identity B2′ (Φ₂ whiskered away):
`a ◁ (frontConv₂Mirror C).hom ≫ (passFrontMirror C a_{Y⊗A₁,A₂,W}).hom ▷ ((a_{A,Y⊗A₁,A₂} ⊗ U_W) ≫ ((a_{A,Y,A₁} ⊗ U_{A₂}) ⊗ U_W))
 = (k12MirrorGen A₁ A₂ (runitInv Y) W).hom ▷ _ ≫ ((L•_Y ⊗ U_{A₁}) ⊗ U_{A₂⊗W}) ◁ (k12MirrorGen A₁ A₂ (C ⊗ U_Y) W).hom ≫
   (frontStepMirror C (K := A₁) (W := A₂ ⊗ W)).hom ▷ a_{(A⊗Y)⊗A₁,A₂,W} ≫ (frontMergeMirror C (Y ⊗ A₁) (A₂ ⊗ W)).hom ▷ _ ≫
   L• ◁ ((C ⊗ U) ◁ (prefixRegroupNoFMirror …).inv)`  (up to the associators of `B`).
(d) B2′ splits by letter. `L•`-cells: left `runitInvTensor Y A₁ ⊗ U ⊗ U`, `runitInvTensor (Y⊗A₁) A₂ ⊗ U_W`, `runitInvTensor ((Y⊗A₁)⊗A₂) W`
(inside `frontConv₂Mirror`, `frontMergeMirror`; `frontStepMirror_hom_eq`, `frontMergeMirror_hom`), `runitInvNaturalityWeak a` (inside `passCoreMirror_hom`); right
`k12MirrorGen` at `L•_Y ⊗ U_{A₁}` (= `assocNat (L•_Y ⊗ U) U U` with `tensorIdLeft`), `runitInvTensor Y A₁ ⊗ U_{A₂⊗W}`,
`runitInvTensor (Y⊗A₁) (A₂⊗W)`, the pentagon in `prefixRegroupNoFMirror` (`pentShiftRight`). (W2) `runitInvTensorMirror_tensor_weak (u t T := Y⊗A₁, A₂, W)`
(CoevUnitTensorPent) turns the two left `runitInvTensor`s at the merged block into `assocCounit`, `assocNat (L•_{Y⊗A₁}) U U`, `tensorIdLeft`,
`runitInvTensor (Y⊗A₁) (A₂⊗W)`, `runitInvNaturalityWeak (assocInv …)` and `lunitPentCellMirror`; `assocNat (L•_{Y⊗A₁}) U U` against `k12MirrorGen (L•_Y ⊗ U)`
is the pasting of `a`'s naturality at `L•_Y ⊗ U_{A₁} = (L•_{Y⊗A₁} ⊙ a_{I,Y,A₁})` (`assocInvNat_comp`, SlotRemovalSteps, with `runitInvTensor Y A₁`
and the naturality of `a` at `a`: `pentagonCellMirror`/`pentShiftRight`). `C`-cells: left `k16Gen C Y A₁ ⊗ U ⊗ U`, `k16Gen C (Y⊗A₁) A₂ ⊗ U`,
`k16Gen C ((Y⊗A₁)⊗A₂) W`, `blockInterchange C a`; right `k12MirrorGen (C ⊗ U_Y)`, `k16Gen C Y A₁ ⊗ U`, `k16Gen C (Y⊗A₁) (A₂⊗W)`: again
`assocInvNat_comp` at `(C, U, U)` factorisations with the pentagon. The `a`-letters: `lunitPentCellMirror` ↔ `pentShiftRight` (both are `π` for `a`;
`pentagonCellMirror`, `pentVar₂`, `assocCounit`/`assocUnit`).
Source: Campbell–Ponto, proof of Proposition 6.11. -/
theorem pextF₂Mirror_assocInv :
    pextF₂Mirror C (Φ₂ ≫ assoc W A₂ (A₁ ⊗ Y)) =
      Iso.refl _ ≪⊗≫
      whiskerLeftIso Φ₂ (whiskerRightIso (k12MirrorGen W A₂ A₁ (runitInv Y)) (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))))) ≪⊗≫
      whiskerLeftIso Φ₂ (whiskerLeftIso (𝟙 (W ⊗ A₂) ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (k12MirrorGen W A₂ A₁ (𝟙 Y ⊗ₘ C))) ≪⊗≫
      whiskerRightIso (pextF₁Mirror C Φ₂) (assoc W A₂ (A₁ ⊗ (Y ⊗ (A' ⊗ A)))) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ C) (whiskerLeftIso (Φ₂ ⊗ₘ 𝟙 (A' ⊗ A)) (prefixRegroupNoFMirror (Bx := A' ⊗ A) (P := Y) (S := A₂) (S' := A₁) (R' := W)).symm)) ≪⊗≫
      whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ C) (whiskerRightIso (tensorRightComp Φ₂ (assoc W A₂ (A₁ ⊗ Y)) (A' ⊗ A)) (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))))) ≪⊗≫
      Iso.refl _ := by
  ext
  rw [b2_lhs_hom_dc_mirror, b2_rhs_hom_dc_mirror, b2_front_dc_mirror]

end AssocInv

end Cattrace.MonoidalBicategory
