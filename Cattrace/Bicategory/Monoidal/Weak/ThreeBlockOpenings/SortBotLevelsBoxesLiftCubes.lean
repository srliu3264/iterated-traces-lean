import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosing
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-!
# The Boxes identity (H-C), part 5b: the three lifted cubes of the slot conversion

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand cb, for hand rj's `SortBotLevelsBoxesConvCubes`). The three cells of
`slotToCarriedGen` that are the kit's modification facts lifted into the strand `(−) ⊗ U_{R'}` by `tensorRightComp` splits — the
pentagonator pair (`pentLiftCell`), `k16Gen` (`k16LiftCell`) and the right 2-unitor (`rtuLiftCell`) — and their cubes: each cell at `Bx`,
then `u : Bx ⟶ Bx'` passing its target letters, equals `u` passing its source letters, then the cell at `Bx'`. The cells and the
statements are rj's, verbatim (rj's `SortBotLevelsBoxesConvCubes.lean` l. 26–52 and l. 103–152); the proofs are here.

Method (one route for the three): each cube is a modification axiom in `B` carried through the pseudofunctor `− ⊗ U_{R'}`.
`rightStrandLift n R'` is `postNat (tensorRight R') n` (`rightStrandLift_eq_postNat`, the same term), so `IsModif.map₂`, `IsModif.mapComp`
(`ComponentModification`) lift the fact in `B` to the strand, with the cell's `tensorRightComp` splits as the compositors of `− ⊗ U_{R'}`;
`IsModif.inv_eq` reads the lifted axiom with the inverse squares, which is the cube's shape, and `bicategory` closes the glue. The facts
in `B`: `pentagonInvPair_natural₁` (et) for the pentagonator; `rightTwoUnitor_isModif` (ModificationAxioms) for the triangle, its target
square read in the kit's letters (`rightTwoUnitorTgtNat_id_eq`: the unit axiom of `R` and the interchange, `rightTwoUnitor_isModif_first`);
`IsModif.interchange` of `a` at `(u, U_P, E'_S)` with the unit constraints of `⊗` absorbed for `k16Gen` (`k16Gen_isModif_first`, the weak twin of
Hex25Unit's `assocNat_interchange_isModif'`). The quasistrict kit's bridging facts this needs are re-proved under `MonoidalBicategoryWeak`,
two as `_weak` twins (section `WeakTwins`) and the rest as local `have`s (their proofs use no normalization).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Cells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The pentagonator cell of `slotToCarriedGen`: `pentagonInvPair Bx P S' S` under `(−) ⊗ U_{R'}`, split into its four letters. -/
def pentLiftCell (Bx P S' S R' : B) :
    ((𝟙 Bx ⊗ₘ assoc P S' S) ⊗ₘ 𝟙 R') ≅
      (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R') ≫
        (assoc Bx P (S' ⊗ S) ⊗ₘ 𝟙 R') :=
  (tensorFun B).map₂Iso (Iso.prod (pentagonInvPair Bx P S' S) (Iso.refl (𝟙 R'))) ≪≫
    (tensorRightComp (assocInv Bx (P ⊗ S') S)
      ((assocInv Bx P S' ⊗ₘ 𝟙 S) ≫ assoc (Bx ⊗ P) S' S ≫ assoc Bx P (S' ⊗ S)) R').symm ≪≫
    whiskerLeftIso (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R')
      ((tensorRightComp (assocInv Bx P S' ⊗ₘ 𝟙 S) (assoc (Bx ⊗ P) S' S ≫ assoc Bx P (S' ⊗ S)) R').symm ≪≫
        whiskerLeftIso ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')
          (tensorRightComp (assoc (Bx ⊗ P) S' S) (assoc Bx P (S' ⊗ S)) R').symm)

/-- The `k16Gen` cell of `slotToCarriedGen`: `a_{Bx,P,S'⊗S} ⊙ (U_{Bx} ⊗ (U_P ⊗ E'_S))` read as `(U_{Bx⊗P} ⊗ E'_S) ⊙ a_{Bx,P,I}`, under
`(−) ⊗ U_{R'}`. -/
def k16LiftCell (Bx P : B) {S S' : B} (eS : S' ⊗ S ⟶ unitObj B) (R' : B) :
    (assoc Bx P (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≅
      ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') :=
  tensorRightComp (assoc Bx P (S' ⊗ S)) (𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) R' ≪≫
    (tensorFun B).map₂Iso (Iso.prod (k16Gen Bx P eS) (Iso.refl (𝟙 R'))) ≪≫
    (tensorRightComp (𝟙 (Bx ⊗ P) ⊗ₘ eS) (assoc Bx P (unitObj B)) R').symm

/-- The triangle cell of `slotToCarriedGen`: `a_{Bx,P,I} ⊙ (U_{Bx} ⊗ R_P)` is `R_{Bx⊗P}`, under `(−) ⊗ U_{R'}`. -/
def rtuLiftCell (Bx P R' : B) :
    (assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≅ runit (Bx ⊗ P) ⊗ₘ 𝟙 R' :=
  tensorRightComp (assoc Bx P (unitObj B)) (𝟙 Bx ⊗ₘ runit P) R' ≪≫
    (tensorFun B).map₂Iso (Iso.prod (rightTwoUnitor Bx P).symm (Iso.refl (𝟙 R')))

end Cells

/-! ### The modification axiom read with the inverse squares -/

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- The equation of a modification `IsModif n n' θ θ'` (`x ◁ θ ≫ n' = n ≫ θ' ▷ y`) read with the inverse squares:
`θ' ▷ y ≫ n'⁻¹ = n⁻¹ ≫ x ◁ θ` — the shape of the cubes below ("the cell at `Bx`, then `u` passing its target letters,
equals `u` passing its source letters, then the cell at `Bx'`"). -/
theorem IsModif.inv_eq {P Q R S : C} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') :
    θ' ▷ y ≫ n'.inv = n.inv ≫ x ◁ θ := by
  rw [← cancel_mono n'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h.eq, Iso.inv_hom_id_assoc]

end Generic

/-! ### The strand lift `rightStrandLift` is the square carried through the pseudofunctor `− ⊗ W` -/

section Lift

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `rightStrandLift n W` is the square `n` carried through the pseudofunctor `− ⊗ W` (`postNat (tensorRight W) n`), as the same
term (`tensorRight_mapComp_eq`). -/
theorem rightStrandLift_eq_postNat {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    (n : f ≫ g ≅ f' ≫ g') (W : B) : rightStrandLift n W = postNat (tensorRight W) n :=
  Iso.ext rfl

/-- The inverse of a strand lift is the strand lift of the inverse square. -/
theorem rightStrandLift_symm {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    (n : f ≫ g ≅ f' ≫ g') (W : B) : (rightStrandLift n W).symm = rightStrandLift n.symm W := by
  ext
  simp only [rightStrandLift, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]

/-- `rightStrandLift_symm` at the level of 2-cells. -/
theorem rightStrandLift_inv {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    (n : f ≫ g ≅ f' ≫ g') (W : B) : (rightStrandLift n W).inv = (rightStrandLift n.symm W).hom := by
  rw [← rightStrandLift_symm]; rfl

/-- `k6GenRight` is the strand lift of `k6Gen⁻¹` (as the same term). -/
theorem k6GenRight_eq_lift {X X' : B} (f : X ⟶ X') (A A' V : B) :
    k6GenRight f A A' V = rightStrandLift (k6Gen f A A').symm V := rfl

end Lift

/-! ### The bridging facts of the quasistrict kit, under the weak class

`blockInterchange_symm_eq_interchanger` (NecklaceSigma.Tensorator) and `whiskerNatRight_idNat_isModif` (SlotUnitForms.Hex25Unit) are landed
under `[MonoidalBicategory B]` with proofs that use none of the quasistrict normalizations; here under `MonoidalBicategoryWeak`, the binder
of the cubes, as `_weak` twins (the proofs are theirs). The other bridging facts the cubes need — `blockInterchange_eq_postNat`,
`runitNat_id`, `whiskerNatLeft_runitNat_id`, `tensorIdRight_isModif` (SlotRemovalSteps, FuseLift, Modif) — are local `have`s inside the proofs
below: G3's `Weak.UnitLoopWeak` lands their weak twins first, under the names `blockInterchange_eq_postNat_weak`, `runitNat_id_weak`,
`whiskerNatLeft_runitNat_id_weak` (the lead's ruling of 2026-11-14 20:3xZ). -/

section WeakTwins

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `blockInterchange f g` read backwards is Gray.lean's `interchanger f g` (the weak twin of
`NecklaceSigma.Tensorator.blockInterchange_symm_eq_interchanger`): both are the pair of unit swaps carried through `⊗`
(`interchanger_symm_eq_postNat`). -/
theorem blockInterchange_symm_eq_interchanger_weak {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockInterchange f g).symm = interchanger f g := by
  -- `blockInterchange_eq_postNat` under the weak class (local: `UnitLoopWeak.blockInterchange_eq_postNat_weak`)
  have hP : blockInterchange f g = postNat (tensorFun B) (Iso.prod (λ_ f ≪≫ (ρ_ f).symm) (ρ_ g ≪≫ (λ_ g).symm)) := by
    ext
    simp only [blockInterchange, unitBlockMerge, blockUnitMerge, postNat, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
  rw [hP, ← interchanger_symm_eq_postNat, Iso.symm_symm_eq]

/-- `whiskerNatRight (idNat f) (𝟙 Y)` is `idNat (f ⊗ U_Y)` conjugated by the unit constraint (`IsModif.mapId` of `− ⊗ Y`; the weak
twin of `Hex25Unit.whiskerNatRight_idNat_isModif`). -/
theorem whiskerNatRight_idNat_isModif_weak {X X' : B} (f : X ⟶ X') (Y : B) :
    IsModif (whiskerNatRight (idNat f) (𝟙 Y)) (idNat (f ⊗ₘ 𝟙 Y))
      ((tensorFun B).mapId (X', Y)).hom ((tensorFun B).mapId (X, Y)).hom := by
  have h := IsModif.mapId (tensorRight Y) f
  rw [postNat_tensorRight] at h
  simp only [tensorRight_map, tensorRight_mapId] at h
  exact h

end WeakTwins

/-! ### The two modification facts along the block, in the shape of the cubes -/

section ModifFirst

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The target square of `ρ`'s naturality at `(u, U_P)` in the kit's letters: `a_{−,P,I}` passes `u` by `assocNatFirst`, then
`U ⊗ R_P` passes `u` by `blockInterchange⁻¹`. Through the unit axiom of `R` at `P` (`R_{(U_P)}` is `ι_{P,I}` in front of `R_P` and the
unitors `l ; r⁻¹`: Mathlib's `StrongTrans.naturality_id` of `(runitEquiv B).hom`) and the interchange read as `whiskerNatLeft`
(`prodSq_whiskerRight_snd`, `postNat_whiskerRight`, `compNat_conj_middle`). -/
theorem rightTwoUnitorTgtNat_id_eq {X X' : B} (u : X ⟶ X') (P : B) :
    rightTwoUnitorTgtNat u (𝟙 P) =
      compNat (assocNatFirst u P (unitObj B)) (blockInterchange u (runit P)).symm := by
  -- the unit axiom of `R` at `P` (local: `UnitLoopWeak.runitNat_id_weak`, with the unit swap written out)
  have hR : runitNat (𝟙 P) =
      whiskerRightIso ((tensorFun B).mapId (P, unitObj B)) (runit P) ≪≫ (λ_ (runit P) ≪≫ (ρ_ (runit P)).symm) := by
    have h := (runitEquiv B).hom.naturality_id P
    simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
    have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectL B (unitObj B)).mapId P) = Iso.refl _ := by
      ext
      show (tensorFun B).map₂ (eqToHom rfl) = _
      rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
    rw [e] at h
    erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, whiskerLeft_id, Category.comp_id] at h
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
    exact h
  -- `U_{X'} ⊗ R_{(U_P)}` is `tensorIdRight u P I` in front of the interchange of `u` with `R_P` (local:
  -- `UnitLoopWeak.whiskerNatLeft_runitNat_id_weak`)
  have hW : whiskerNatLeft u (runitNat (𝟙 P)) =
      whiskerRightIso (tensorIdRight u P (unitObj B)) (𝟙 X' ⊗ₘ runit P) ≪≫ (blockInterchange u (runit P)).symm := by
    rw [blockInterchange_symm_eq_interchanger_weak, whiskerNatLeft_eq_postNat, hR,
      ← prodSq_whiskerRight_snd, ← postNat_whiskerRight]
    rfl
  rw [rightTwoUnitorTgtNat, hW, assocNatFirst, compNat_conj_middle]

/-- **`ρ⁻¹` is a modification along the block**: `(rightTwoUnitor − P)⁻¹ : a_{−,P,I} ⊙ (U ⊗ R_P) ≅ R_{−⊗P}` satisfies the
modification axiom at `u : X ⟶ X'` from the kit's passes of its two source letters to the pass `R_{(u ⊗ U_P)}` of its target letter
(`rightTwoUnitor_isModif` at `(u, U_P)`, inverted, its target square read by `rightTwoUnitorTgtNat_id_eq`). -/
theorem rightTwoUnitor_isModif_first {X X' : B} (u : X ⟶ X') (P : B) :
    IsModif (compNat (assocNatFirst u P (unitObj B)) (blockInterchange u (runit P)).symm) (runitNat (u ⊗ₘ 𝟙 P))
      (rightTwoUnitor X' P).inv (rightTwoUnitor X P).inv := by
  have h := IsModif.symm (θ := rightTwoUnitor X' P) (θ' := rightTwoUnitor X P) (rightTwoUnitor_isModif u (𝟙 P))
  rw [rightTwoUnitorTgtNat_id_eq] at h
  exact h

/-- **`k16Gen` is a modification along the block** (the associator against the interchange of an event `u` on the first strand with
an event `S` on the last): `k16Gen − P S : a_{−,P,Z} ⊙ (U ⊗ (U_P ⊗ S)) ≅ (U_{−⊗P} ⊗ S) ⊙ a_{−,P,W}` satisfies the modification axiom at
`u : X ⟶ X'` from `compNat (assocNatFirst u P Z) (blockInterchange u (U_P ⊗ S))⁻¹` to `compNat (blockInterchange (u ⊗ U_P) S)⁻¹
(assocNatFirst u P W)`. `IsModif.interchange` of `a` at the product square `(idNat u, idNat U_P, (idNat S)⁻¹)` with the unit constraints
`tensorIdRight` on the `u`-side (`IsModif.mapId` of `⊗` at `(U_P, S)`, the local `hT`, Modif's `tensorIdRight_isModif` re-bound) and
`tensorIdLeft` on the `S`-side (`whiskerNatRight_idNat_isModif_weak`) absorbed; the weak twin of `Hex25Unit.assocNat_interchange_isModif'`,
in the kit's names. -/
theorem k16Gen_isModif_first {X X' : B} (u : X ⟶ X') (P : B) {Z W : B} (S : Z ⟶ W) :
    IsModif (compNat (assocNatFirst u P Z) (blockInterchange u (𝟙 P ⊗ₘ S)).symm)
      (compNat (blockInterchange (u ⊗ₘ 𝟙 P) S).symm (assocNatFirst u P W))
      (k16Gen X' P S).hom (k16Gen X P S).hom := by
  -- `blockInterchange_eq_postNat` under the weak class, at the two interchanges of the squares (local:
  -- `UnitLoopWeak.blockInterchange_eq_postNat_weak`)
  have hP : ∀ {X X' Y Y' : B} (g : X ⟶ X') (f : Y ⟶ Y'),
      blockInterchange g f = postNat (tensorFun B) (Iso.prod (λ_ g ≪≫ (ρ_ g).symm) (ρ_ f ≪≫ (λ_ f).symm)) := by
    intro X X' Y Y' g f
    ext
    simp only [blockInterchange, unitBlockMerge, blockUnitMerge, postNat, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
  -- the unit constraint `tensorIdRight u P −` is natural along `S` (local: Modif's `tensorIdRight_isModif` re-bound)
  have hT : IsModif (postNat (tensorFun B) (Iso.prod (λ_ u ≪≫ (ρ_ u).symm) (whiskerNatLeft (𝟙 P) (idNat S))))
      (blockInterchange u (𝟙 P ⊗ₘ S)) (tensorIdRight u P W).hom (tensorIdRight u P Z).hom := by
    have h := IsModif.map₂ (tensorFun B)
      ((IsModif.id (λ_ u ≪≫ (ρ_ u).symm)).prod (IsModif.mapId (tensorFun B) (𝟙 P ×ₘ S)))
    rw [idNat_prod] at h
    rw [hP, whiskerNatLeft_eq_postNat]
    exact h
  have eK : postNat (tensorFun B) (Iso.prod (idNat (𝟙 P)) (idNat S).symm) =
      (whiskerNatLeft (𝟙 P) (idNat S)).symm := by
    rw [whiskerNatLeft_eq_postNat, postNat_symm']
    congr 1
    ext <;> simp only [Iso.prod_hom, Iso.prod_inv, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      Bicategory.unitors_equal, Bicategory.unitors_inv_equal]
  have hA : IsModif
      (compNat (postNat (tensorFun B)
          (Iso.prod (postNat (tensorFun B) (Iso.prod (idNat u) (idNat (𝟙 P)))) (idNat S).symm))
        (assocNat u (𝟙 P) (𝟙 W)))
      (compNat (assocNat u (𝟙 P) (𝟙 Z))
        (postNat (tensorFun B) (Iso.prod (idNat u) (whiskerNatLeft (𝟙 P) (idNat S)).symm)))
      (assocNat (𝟙 X') (𝟙 P) S).hom (assocNat (𝟙 X) (𝟙 P) S).hom := by
    have h := IsModif.interchange (assocEquiv B).hom
      (Iso.prod (idNat u) (Iso.prod (idNat (𝟙 P)) (idNat S).symm) :
        (u ×ₘ (𝟙 P ×ₘ 𝟙 Z)) ≫ (𝟙 X' ×ₘ (𝟙 P ×ₘ S)) ≅ (𝟙 X ×ₘ (𝟙 P ×ₘ S)) ≫ (u ×ₘ (𝟙 P ×ₘ 𝟙 W)))
    rw [postNat_assocSource, postNat_assocTarget, eK] at h
    exact h
  have eT := IsModif.symm_iso_eq (θ := tensorIdRight u P W) (θ' := tensorIdRight u P Z) hT
  have eT' : whiskerRightIso (tensorIdRight u P Z) (𝟙 X' ⊗ₘ (𝟙 P ⊗ₘ S)) ≪≫ (blockInterchange u (𝟙 P ⊗ₘ S)).symm =
      postNat (tensorFun B) (Iso.prod (idNat u) (whiskerNatLeft (𝟙 P) (idNat S)).symm) ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 P ⊗ₘ S)) (tensorIdRight u P W) := by
    rw [postNat_symm'] at eT
    exact eT
  have hH := IsModif.map₂ (tensorFun B) ((whiskerNatRight_idNat_isModif_weak u P).prod (IsModif.id (idNat S).symm))
  have eH : postNat (tensorFun B) (Iso.prod (idNat (u ⊗ₘ 𝟙 P)) (idNat S).symm) =
      (blockInterchange (u ⊗ₘ 𝟙 P) S).symm := by
    rw [hP, postNat_symm']; rfl
  rw [eH] at hH
  have h2 := (IsModif.symm (θ := assocNat (𝟙 X') (𝟙 P) S) (θ' := assocNat (𝟙 X) (𝟙 P) S) hA).postWhisker
    (tensorIdRight u P W)
  rw [compNat_whiskerLeft, compNat_whiskerLeft, ← eT', ← compNat_conj_middle] at h2
  exact IsModif.trans (A := (assocNat (𝟙 X') (𝟙 P) S).symm) (A' := (assocNat (𝟙 X) (𝟙 P) S).symm)
    (B := whiskerRightIso (tensorIdLeft X' P S) (assoc X' P W)) (B' := whiskerRightIso (tensorIdLeft X P S) (assoc X P W))
    h2 (hH.whiskerRight (assocNatFirst u P W))

end ModifFirst

section Cubes

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx Bx' : B} (u : Bx ⟶ Bx')

variable (P S S' R' : B) (eS : S' ⊗ S ⟶ unitObj B)

/-- **The triangle cube** (`rightTwoUnitor_naturality`, lifted): `rtuLiftCell` is natural in `Bx` along `u`. -/
theorem rtuLiftCell_cube :
    𝟙 ((assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (rtuLiftCell Bx P R').hom ▷ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ⊗≫
      (k9Gen (u ⊗ₘ 𝟙 P) R').hom ⊗≫
      𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) =
    𝟙 ((assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫
      (assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ◁ (rightStrandLift (blockInterchange u (runit P)) R').hom ⊗≫
      (rightStrandLift (assocNatFirst u P (unitObj B)).symm R').hom ▷ ((𝟙 Bx' ⊗ₘ runit P) ⊗ₘ 𝟙 R') ⊗≫
      (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ (rtuLiftCell Bx' P R').hom ⊗≫
      𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) := by
  have hL := (IsModif.symm (θ := (tensorRight R').mapComp (assoc Bx' P (unitObj B)) (𝟙 Bx' ⊗ₘ runit P))
      (θ' := (tensorRight R').mapComp (assoc Bx P (unitObj B)) (𝟙 Bx ⊗ₘ runit P))
      (IsModif.mapComp (tensorRight R') (assocNatFirst u P (unitObj B)) (blockInterchange u (runit P)).symm)).comp
    (IsModif.map₂ (tensorRight R') (rightTwoUnitor_isModif_first u P))
  have E : (rtuLiftCell Bx P R').hom ▷ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ≫ (rightStrandLift (runitNat (u ⊗ₘ 𝟙 P)) R').inv =
      (compNat (rightStrandLift (assocNatFirst u P (unitObj B)) R')
        (rightStrandLift (blockInterchange u (runit P)).symm R')).inv ≫
        (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ◁ (rtuLiftCell Bx' P R').hom := IsModif.inv_eq hL
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
    rightStrandLift_inv, Iso.symm_symm_eq] at E
  rw [← k9Gen_eq_lift] at E
  refine Eq.trans ?_ (Eq.trans (congrArg (fun (t : ((assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R')) ≫
      ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R') ⟶ (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R')) =>
      𝟙 ((assoc Bx P (unitObj B) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ runit P) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ⊗≫ t ⊗≫
        𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 R') ≫ (runit (Bx' ⊗ P) ⊗ₘ 𝟙 R'))) E) ?_)
  · bicategory
  · bicategory

/-- **The `k16Gen` cube**: `k16LiftCell` is natural in `Bx` along `u`. -/
theorem k16LiftCell_cube :
    𝟙 ((assoc Bx P (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 (P ⊗ unitObj B)) ⊗ₘ 𝟙 R')) ⊗≫
      (k16LiftCell Bx P eS R').hom ▷ ((u ⊗ₘ 𝟙 (P ⊗ unitObj B)) ⊗ₘ 𝟙 R') ⊗≫
      ((𝟙 (Bx ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ◁ (rightStrandLift (assocNatFirst u P (unitObj B)).symm R').hom ⊗≫
      (rightStrandLift (blockInterchange (u ⊗ₘ 𝟙 P) eS) R').hom ▷ (assoc Bx' P (unitObj B) ⊗ₘ 𝟙 R') ⊗≫
      𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (assoc Bx' P (unitObj B) ⊗ₘ 𝟙 R')) =
    𝟙 ((assoc Bx P (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 (P ⊗ unitObj B)) ⊗ₘ 𝟙 R')) ⊗≫
      (assoc Bx P (S' ⊗ S) ⊗ₘ 𝟙 R') ◁ (rightStrandLift (blockInterchange u (𝟙 P ⊗ₘ eS)) R').hom ⊗≫
      (rightStrandLift (assocNatFirst u P (S' ⊗ S)).symm R').hom ▷ ((𝟙 Bx' ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ⊗≫
      (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ (k16LiftCell Bx' P eS R').hom ⊗≫
      𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (assoc Bx' P (unitObj B) ⊗ₘ 𝟙 R')) := by
  have hL := (IsModif.symm (θ := (tensorRight R').mapComp (assoc Bx' P (S' ⊗ S)) (𝟙 Bx' ⊗ₘ (𝟙 P ⊗ₘ eS)))
      (θ' := (tensorRight R').mapComp (assoc Bx P (S' ⊗ S)) (𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)))
      (IsModif.mapComp (tensorRight R') (assocNatFirst u P (S' ⊗ S)) (blockInterchange u (𝟙 P ⊗ₘ eS)).symm)).comp
    ((IsModif.map₂ (tensorRight R') (k16Gen_isModif_first u P eS)).comp
      (IsModif.mapComp (tensorRight R') (blockInterchange (u ⊗ₘ 𝟙 P) eS).symm (assocNatFirst u P (unitObj B))))
  have E : (k16LiftCell Bx P eS R').hom ▷ ((u ⊗ₘ 𝟙 (P ⊗ unitObj B)) ⊗ₘ 𝟙 R') ≫
        (compNat (rightStrandLift (blockInterchange (u ⊗ₘ 𝟙 P) eS).symm R')
          (rightStrandLift (assocNatFirst u P (unitObj B)) R')).inv =
      (compNat (rightStrandLift (assocNatFirst u P (S' ⊗ S)) R')
        (rightStrandLift (blockInterchange u (𝟙 P ⊗ₘ eS)).symm R')).inv ≫
        (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ◁ (k16LiftCell Bx' P eS R').hom := IsModif.inv_eq hL
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
    rightStrandLift_inv, Iso.symm_symm_eq] at E
  refine Eq.trans ?_ (Eq.trans (congrArg (fun (t : ((assoc Bx P (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R')) ≫
      ((u ⊗ₘ 𝟙 (P ⊗ unitObj B)) ⊗ₘ 𝟙 R') ⟶
      (((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (assoc Bx' P (unitObj B) ⊗ₘ 𝟙 R')) =>
      𝟙 ((assoc Bx P (S' ⊗ S) ⊗ₘ 𝟙 R') ≫ ((𝟙 Bx ⊗ₘ (𝟙 P ⊗ₘ eS)) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 (P ⊗ unitObj B)) ⊗ₘ 𝟙 R')) ⊗≫ t ⊗≫
        𝟙 ((((u ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (S' ⊗ S)) ⊗ₘ 𝟙 R') ≫ ((𝟙 (Bx' ⊗ P) ⊗ₘ eS) ⊗ₘ 𝟙 R') ≫ (assoc Bx' P (unitObj B) ⊗ₘ 𝟙 R'))) E) ?_)
  · bicategory
  · bicategory

/-- **The pentagonator cube** (et's `pentagonInvPair_natural₁`, lifted into `(−) ⊗ U_{R'}`): `pentLiftCell` is natural in `Bx` along `u`. -/
theorem pentLiftCell_cube :
    𝟙 (((𝟙 Bx ⊗ₘ assoc P S' S) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 (P ⊗ (S' ⊗ S))) ⊗ₘ 𝟙 R')) ⊗≫
      (pentLiftCell Bx P S' S R').hom ▷ ((u ⊗ₘ 𝟙 (P ⊗ (S' ⊗ S))) ⊗ₘ 𝟙 R') ⊗≫
      ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx ⊗ P) S' S ⊗ₘ 𝟙 R')) ◁
        (rightStrandLift (assocNatFirst u P (S' ⊗ S)).symm R').hom ⊗≫
      ((assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ◁
        ((rightStrandLift (assocNatFirst (u ⊗ₘ 𝟙 P) S' S).symm R').hom ▷ (assoc Bx' P (S' ⊗ S) ⊗ₘ 𝟙 R')) ⊗≫
      (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁
        ((rightStrandLift (rightStrandLift (k6Gen u P S') S) R').hom ▷
          ((assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ (assoc Bx' P (S' ⊗ S) ⊗ₘ 𝟙 R'))) ⊗≫
      (rightStrandLift (k6Gen u (P ⊗ S') S) R').hom ▷
        (((assocInv Bx' P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫ (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ (assoc Bx' P (S' ⊗ S) ⊗ₘ 𝟙 R')) ⊗≫
      𝟙 (((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assocInv Bx' (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx' P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫
        (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ (assoc Bx' P (S' ⊗ S) ⊗ₘ 𝟙 R')) =
    𝟙 (((𝟙 Bx ⊗ₘ assoc P S' S) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 (P ⊗ (S' ⊗ S))) ⊗ₘ 𝟙 R')) ⊗≫
      (rightStrandLift (blockInterchange u (assoc P S' S)) R').hom ⊗≫
      ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ S)) ⊗ₘ 𝟙 R') ◁ (pentLiftCell Bx' P S' S R').hom ⊗≫
      𝟙 (((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assocInv Bx' (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx' P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫
        (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ (assoc Bx' P (S' ⊗ S) ⊗ₘ 𝟙 R')) := by
  have hB : IsModif (interchanger u (assoc P S' S))
      (compNat (k6Gen u (P ⊗ S') S).symm (compNat (k6GenRight u P S' S)
        (compNat (assocNatFirst (u ⊗ₘ 𝟙 P) S' S) (assocNatFirst u P (S' ⊗ S)))))
      (pentagonInvPair Bx' P S' S).hom (pentagonInvPair Bx P S' S).hom := pentagonInvPair_natural₁ u P S' S
  rw [← blockInterchange_symm_eq_interchanger_weak] at hB
  have hL := (IsModif.map₂ (tensorRight R') hB).comp
    ((IsModif.mapComp (tensorRight R') (k6Gen u (P ⊗ S') S).symm
        (compNat (k6GenRight u P S' S) (compNat (assocNatFirst (u ⊗ₘ 𝟙 P) S' S) (assocNatFirst u P (S' ⊗ S))))).comp
      (((IsModif.mapComp (tensorRight R') (k6GenRight u P S' S)
          (compNat (assocNatFirst (u ⊗ₘ 𝟙 P) S' S) (assocNatFirst u P (S' ⊗ S)))).whiskerLeft
            (postNat (tensorRight R') (k6Gen u (P ⊗ S') S).symm)).comp
        (((IsModif.mapComp (tensorRight R') (assocNatFirst (u ⊗ₘ 𝟙 P) S' S) (assocNatFirst u P (S' ⊗ S))).whiskerLeft
            (postNat (tensorRight R') (k6GenRight u P S' S))).whiskerLeft
          (postNat (tensorRight R') (k6Gen u (P ⊗ S') S).symm))))
  have E : ((tensorFun B).map₂ ((pentagonInvPair Bx P S' S).hom ×ₘ 𝟙 (𝟙 R')) ≫
        (tensorRightComp (assocInv Bx (P ⊗ S') S)
          ((assocInv Bx P S' ⊗ₘ 𝟙 S) ≫ assoc (Bx ⊗ P) S' S ≫ assoc Bx P (S' ⊗ S)) R').inv ≫
        (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁
          (tensorRightComp (assocInv Bx P S' ⊗ₘ 𝟙 S) (assoc (Bx ⊗ P) S' S ≫ assoc Bx P (S' ⊗ S)) R').inv ≫
        (assocInv Bx (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁
          (tensorRightComp (assoc (Bx ⊗ P) S' S) (assoc Bx P (S' ⊗ S)) R').inv)) ▷
          ((u ⊗ₘ 𝟙 (P ⊗ (S' ⊗ S))) ⊗ₘ 𝟙 R') ≫
        (compNat (rightStrandLift (k6Gen u (P ⊗ S') S).symm R')
          (compNat (rightStrandLift (k6GenRight u P S' S) R')
            (compNat (rightStrandLift (assocNatFirst (u ⊗ₘ 𝟙 P) S' S) R')
              (rightStrandLift (assocNatFirst u P (S' ⊗ S)) R')))).inv =
      (rightStrandLift (blockInterchange u (assoc P S' S)).symm R').inv ≫
        ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ S)) ⊗ₘ 𝟙 R') ◁ ((tensorFun B).map₂ ((pentagonInvPair Bx' P S' S).hom ×ₘ 𝟙 (𝟙 R')) ≫
          (tensorRightComp (assocInv Bx' (P ⊗ S') S)
            ((assocInv Bx' P S' ⊗ₘ 𝟙 S) ≫ assoc (Bx' ⊗ P) S' S ≫ assoc Bx' P (S' ⊗ S)) R').inv ≫
          (assocInv Bx' (P ⊗ S') S ⊗ₘ 𝟙 R') ◁
            (tensorRightComp (assocInv Bx' P S' ⊗ₘ 𝟙 S) (assoc (Bx' ⊗ P) S' S ≫ assoc Bx' P (S' ⊗ S)) R').inv ≫
          (assocInv Bx' (P ⊗ S') S ⊗ₘ 𝟙 R') ◁ (((assocInv Bx' P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ◁
            (tensorRightComp (assoc (Bx' ⊗ P) S' S) (assoc Bx' P (S' ⊗ S)) R').inv)) := IsModif.inv_eq hL
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc,
    rightStrandLift_inv, k6GenRight_eq_lift, rightStrandLift_symm, Iso.symm_symm_eq] at E
  simp only [pentLiftCell, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun (t : (((𝟙 Bx ⊗ₘ assoc P S' S) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 (P ⊗ (S' ⊗ S))) ⊗ₘ 𝟙 R')) ⟶
      ((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assocInv Bx' (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx' P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫
        (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ (assoc Bx' P (S' ⊗ S) ⊗ₘ 𝟙 R')) =>
      𝟙 (((𝟙 Bx ⊗ₘ assoc P S' S) ⊗ₘ 𝟙 R') ≫ ((u ⊗ₘ 𝟙 (P ⊗ (S' ⊗ S))) ⊗ₘ 𝟙 R')) ⊗≫ t ⊗≫
        𝟙 (((u ⊗ₘ 𝟙 ((P ⊗ S') ⊗ S)) ⊗ₘ 𝟙 R') ≫ (assocInv Bx' (P ⊗ S') S ⊗ₘ 𝟙 R') ≫ ((assocInv Bx' P S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R') ≫
          (assoc (Bx' ⊗ P) S' S ⊗ₘ 𝟙 R') ≫ (assoc Bx' P (S' ⊗ S) ⊗ₘ 𝟙 R'))) E) ?_)
  · bicategory
  · bicategory

end Cubes

end Cattrace.MonoidalBicategory
