import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesClosingMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairMirrorNatural2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairMirrorNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShiftTensorRight
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesLiftCubes

/-!
# MIRROR — The Boxes identity (H-C), part 5b: the three lifted cubes of the slot conversion

DAG node `lem_three_block_openings_sort_bot_upper_levels_boxes` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of cb's
`SortBotLevelsBoxesLiftCubes` (b468a952), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the lifts into the strand `U_{R'} ⊗ (−)`: `rightStrandLift ↦ leftStrandLift` (ClosingMirror), `k16Gen ↦ k6Gen`, the 2-unitor and pentagon facts read for the left slot).
The Lean text is authoritative; the paragraph below is cb's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). PREPARED 2026-11-14 for the batch after G1's green.

DAG node `lem_three_block_openings_sort_bot_levels_boxes` (G2 hand cb, for hand rj's `SortBotLevelsBoxesConvCubes`). The three cells of
`slotToCarriedGenMirror` that are the kit's modification facts lifted into the strand `(−) ⊗ U_{R'}` by `tensorLeftComp` splits — the
pentRev pair (`pentLiftCell`), `k16Gen` (`k16LiftCell`) and the right 2-unitor (`rtuLiftCell`) — and their cubes: each cell at `Bx`,
then `u : Bx ⟶ Bx'` passing its target letters, equals `u` passing its source letters, then the cell at `Bx'`. The cells and the
statements are rj's, verbatim (rj's `SortBotLevelsBoxesConvCubes.lean` l. 26–52 and l. 103–152); the proofs are here.

Method (one route for the three): each cube is a modification axiom in `B` carried through the pseudofunctor `− ⊗ U_{R'}`.
`leftStrandLift n R'` is `postNat (tensorLeft R') n` (`leftStrandLift_eq_postNat`, the same term), so `IsModif.map₂`, `IsModif.mapComp`
(`ComponentModification`) lift the fact in `B` to the strand, with the cell's `tensorLeftComp` splits as the compositors of `− ⊗ U_{R'}`;
`IsModif.inv_eq` reads the lifted axiom with the inverse squares, which is the cube's shape, and `bicategory` closes the glue. The facts
in `B`: `pentagonInvPair_natural₁` (et) for the pentRev; `rightTwoUnitor_isModif` (ModificationAxioms) for the triangle, its target
square read in the kit's letters (`rightTwoUnitorTgtNat_id_eq`: the unit axiom of `R` and the interchange, `rightTwoUnitor_isModif_first`);
`IsModif.interchange` of `a` at `(u, U_P, E'_S)` with the unit constraints of `⊗` absorbed for `k16Gen` (`k16Gen_isModif_last`, the weak twin of
Hex25Unit's `assocNat_interchange_isModif'`). The quasistrict kit's bridging facts this needs are re-proved under `MonoidalBicategoryWeak`,
two as `_weak` twins (section `WeakTwins`) and the rest as local `have`s (their proofs use no normalization).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Cells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `pentLiftCell` (`SortBotLevelsBoxesLiftCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The pentRev cell of `slotToCarriedGenMirror`: `pentagonInvPairMirror Bx P S' S` under `(−) ⊗ U_{R'}`, split into its four letters. -/
def pentLiftCellMirror (Bx P S' S R' : B) :
    (𝟙 R' ⊗ₘ (assocInv S S' P ⊗ₘ 𝟙 Bx)) ≅
      (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx)) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx)) ≫ (𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R')) (pentagonInvPairMirror S S' P Bx)) ≪≫ (tensorLeftComp R' (assoc S (S' ⊗ P) Bx) ((𝟙 S ⊗ₘ assoc S' P Bx) ≫ assocInv S S' (P ⊗ Bx) ≫ assocInv (S ⊗ S') P Bx)).symm ≪≫ whiskerLeftIso (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx) ((tensorLeftComp R' (𝟙 S ⊗ₘ assoc S' P Bx) (assocInv S S' (P ⊗ Bx) ≫ assocInv (S ⊗ S') P Bx)).symm ≪≫ whiskerLeftIso (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx)) (tensorLeftComp R' (assocInv S S' (P ⊗ Bx)) (assocInv (S ⊗ S') P Bx)).symm)

/-- Mirror of `k16LiftCell` (`SortBotLevelsBoxesLiftCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The `k16Gen` cell of `slotToCarriedGenMirror`: `a_{Bx,P,S'⊗S} ⊙ (U_{Bx} ⊗ (E'_S ⊗ U_P))` read as `(U_{Bx⊗P} ⊗ E'_S) ⊙ a_{Bx,P,I}`, under
`(−) ⊗ U_{R'}`. -/
def k16LiftCellMirror (Bx P : B) {S S' : B} (eS : S ⊗ S' ⟶ unitObj B) (R' : B) :
    (𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx)) ≅
      (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ Bx))) ≫ (𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx) :=
  tensorLeftComp R' (assocInv (S ⊗ S') P Bx) ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R')) (k6Gen eS P Bx)) ≪≫ (tensorLeftComp R' (eS ⊗ₘ 𝟙 (P ⊗ Bx)) (assocInv (unitObj B) P Bx)).symm

/-- Mirror of `rtuLiftCell` (`SortBotLevelsBoxesLiftCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The triangle cell of `slotToCarriedGenMirror`: `a_{Bx,P,I} ⊙ (U_{Bx} ⊗ L_P)` is `R_{Bx⊗P}`, under `(−) ⊗ U_{R'}`. -/
def rtuLiftCellMirror (Bx P R' : B) :
    (𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx) ≫ (𝟙 R' ⊗ₘ (lunit P ⊗ₘ 𝟙 Bx)) ≅
      𝟙 R' ⊗ₘ lunit (P ⊗ Bx) :=
  tensorLeftComp R' (assocInv (unitObj B) P Bx) (lunit P ⊗ₘ 𝟙 Bx) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R')) (leftTwoUnitorAssocInv P Bx))

end Cells

/-! ### The modification axiom read with the inverse squares -/

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

-- `IsModif.inv_eq` is its own mirror (no tensor factor in its statement): cited from `SortBotLevelsBoxesLiftCubes`, not re-stated.

end Generic

/-! ### The strand lift `rightStrandLift` is the square carried through the pseudofunctor `− ⊗ W` -/

section Lift

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

-- the mirror of `rightStrandLift_eq_postNat` is `SortBotLevelsBoxesClosingMirror.leftStrandLift_eq_postNat`: cited, not re-stated.

/-- Mirror of `rightStrandLift_symm` (`SortBotLevelsBoxesLiftCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The inverse of a strand lift is the strand lift of the inverse square. -/
theorem leftStrandLift_symm {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (W : B) :
    (leftStrandLift n W).symm =
      leftStrandLift n.symm W := by
  ext
  simp only [leftStrandLift, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]

/-- Mirror of `rightStrandLift_inv` (`SortBotLevelsBoxesLiftCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `leftStrandLift_symm` at the level of 2-cells. -/
theorem leftStrandLift_inv {X Y Y' Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (n : f ≫ g ≅ f' ≫ g') (W : B) :
    (leftStrandLift n W).inv =
      (leftStrandLift n.symm W).hom := by
  rw [← leftStrandLift_symm]; rfl

/-- Mirror of `k6GenRight_eq_lift` (`SortBotLevelsBoxesLiftCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `k16GenLeft` is the strand lift of `k16Gen⁻¹` (as the same term). -/
theorem k16GenLeft_eq_lift {X X' : B} (f : X ⟶ X') (A A' V : B) :
    k16GenLeft f A A' V =
      leftStrandLift (k16Gen A' A f).symm V :=
  rfl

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

-- the mirror of `blockInterchange_symm_eq_interchanger_weak` is `EvalGenShiftTensorRight.blockInterchange_eq_interchanger_symm_weak (et)`: cited, not re-stated.

/-- Mirror of `whiskerNatRight_idNat_isModif_weak` (`SortBotLevelsBoxesLiftCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `whiskerNatLeft (idNat f) (𝟙 Y)` is `idNat (f ⊗ U_Y)` conjugated by the unit constraint (`IsModif.mapId` of `− ⊗ Y`; the weak
twin of `Hex25Unit.whiskerNatRight_idNat_isModif`). -/
theorem whiskerNatLeft_idNat_isModif_weak {X X' : B} (f : X ⟶ X') (Y : B) :
    IsModif (whiskerNatLeft (𝟙 Y) (idNat f)) (idNat (𝟙 Y ⊗ₘ f)) ((tensorFun B).mapId (Y, X')).hom ((tensorFun B).mapId (Y, X)).hom := by
  have h := IsModif.mapId (tensorLeft Y) f
  rw [postNat_tensorLeft] at h
  simp only [tensorLeft_map, tensorLeft_mapId] at h
  exact h

end WeakTwins

/-! ### The two modification facts along the block, in the shape of the cubes -/

section ModifFirst

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The weak twin of `SlotUnitForms.UpperTriangle.leftTwoUnitorAssocInv_isModif` (stated there under `[MonoidalBicategory B]`; its proof
uses nothing beyond the weak class, so it is repeated here under `[MonoidalBicategoryWeak B]`): Stay's `λ` for `a•` is natural in the
strands. Along `G : R ⟶ R'`, `leftTwoUnitorAssocInv X R : a•_{I,X,R} ⊙ (L_X ⊗ U_R) ≅ L_{X⊗R}` satisfies the axiom from
`compNat (assocInvNat (𝟙 I) (𝟙 X) G) (whiskerNatRight (lunitNat (𝟙 X)) G)` to `lunitNat (𝟙 X ⊗ₘ G)` (`leftTwoUnitor_isModif (𝟙 X) G`
under `a•`, the counit of `a` at `(U, U, G)`, the unitor). Hand-written for the mirror of `SortBotLevelsBoxesLiftCubes` (DAG node
`lem_three_block_openings_sort_bot_upper_levels_boxes`): the lower side uses the class axiom `rightTwoUnitor_isModif`, whose partner under
the design's dictionary (CANONICAL_FORMS.md v3.4 §5, `rightTwoUnitor X P ↦ (leftTwoUnitorAssocInv P X).symm`) is this lemma. -/
theorem leftTwoUnitorAssocInv_isModif_weak (X : B) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (assocInvNat (𝟙 (unitObj B)) (𝟙 X) G) (whiskerNatRight (lunitNat (𝟙 X)) G))
      (lunitNat (𝟙 X ⊗ₘ G)) (leftTwoUnitorAssocInv X R').hom (leftTwoUnitorAssocInv X R).hom := by
  have h := leftTwoUnitor_isModif (𝟙 X) G
  unfold leftTwoUnitorSrcNat leftTwoUnitorTgtNat at h
  unfold leftTwoUnitorAssocInv
  exact (h.whiskerLeft (assocInvNat (𝟙 (unitObj B)) (𝟙 X) G)).comp
    ((IsModif.associator_inv _ _ _).comp
      (((assocCounit_isModif (𝟙 (unitObj B)) (𝟙 X) G).whiskerRight _).comp (IsModif.leftUnitor _)))

/-- Mirror of `rightTwoUnitorTgtNat_id_eq` (`SortBotLevelsBoxesLiftCubes`), hand-written where the token mirror has no partner: the lower
side's `rightTwoUnitorTgtNat u (𝟙 P)` (the target square of `ρ`'s naturality at `(u, U_P)`) mirrors to the source square of
`leftTwoUnitorAssocInv_isModif_weak P u`, `compNat (assocInvNat (𝟙 I) (𝟙 P) u) (whiskerNatRight (lunitNat (𝟙 P)) u)`, written out; the
rest is the token mirror of cb's proof. In the kit's letters: `a•_{I,P,−}` passes `u` by `assocInvNatLast`, then `L_P ⊗ U` passes `u` by
`blockInterchange`. Through the unit axiom of `L` at `P` (`L_{(U_P)}` is `ι_{I,P}` in front of `L_P` and the unitors `l ; r⁻¹`: Mathlib's
`StrongTrans.naturality_id` of `(lunitEquiv B).hom`) and the interchange read as `whiskerNatRight` (et's
`blockInterchange_eq_interchanger_symm_weak` and `interchanger_symm_eq_postNat`, `prodSq_whiskerRight_fst`, `postNat_whiskerRight`,
`compNat_conj_middle`). -/
theorem leftTwoUnitorAssocInvTgtNat_id_eq {X X' : B} (u : X ⟶ X') (P : B) :
    compNat (assocInvNat (𝟙 (unitObj B)) (𝟙 P) u) (whiskerNatRight (lunitNat (𝟙 P)) u) =
      compNat (assocInvNatLast (unitObj B) P u) (blockInterchange (lunit P) u) := by
  -- the unit axiom of `L` at `P` (the mirror of cb's `hR`; `leftUnitSource` is `sectR I B` then `⊗`)
  have hL : lunitNat (𝟙 P) =
      whiskerRightIso ((tensorFun B).mapId (unitObj B, P)) (lunit P) ≪≫ (λ_ (lunit P) ≪≫ (ρ_ (lunit P)).symm) := by
    have h := (lunitEquiv B).hom.naturality_id P
    simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
    have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectR (unitObj B) B).mapId P) = Iso.refl _ := by
      ext
      show (tensorFun B).map₂ (eqToHom rfl) = _
      rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
    rw [e] at h
    erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, whiskerLeft_id, Category.comp_id] at h
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
    exact h
  -- `L_{(U_P)} ⊗ U_{X'}` is `tensorIdLeft I P u` in front of the interchange of `L_P` with `u` (the mirror of cb's `hW`)
  have hW : whiskerNatRight (lunitNat (𝟙 P)) u =
      whiskerRightIso (tensorIdLeft (unitObj B) P u) (lunit P ⊗ₘ 𝟙 X') ≪≫ blockInterchange (lunit P) u := by
    rw [blockInterchange_eq_interchanger_symm_weak, interchanger_symm_eq_postNat, whiskerNatRight_eq_postNat, hL,
      ← prodSq_whiskerRight_fst, ← postNat_whiskerRight]
    rfl
  rw [hW, assocInvNatLast, compNat_conj_middle]

/-- Mirror of `rightTwoUnitor_isModif_first` (`SortBotLevelsBoxesLiftCubes`), hand-written where the token mirror has no partner (the lower
side inverts the class axiom `rightTwoUnitor_isModif`; here the partner `leftTwoUnitorAssocInv_isModif_weak` is already in the needed
direction). **`λ` for `a•` is a modification along the block**: `leftTwoUnitorAssocInv P − : a•_{I,P,−} ⊙ (L_P ⊗ U) ≅ L_{P⊗−}` satisfies the
modification axiom at `u : X ⟶ X'` from the kit's passes of its two source letters (`assocInvNatLast`, `blockInterchange`) to the pass
`L_{(U_P ⊗ u)}` of its target letter (its source square read by `leftTwoUnitorAssocInvTgtNat_id_eq`). -/
theorem leftTwoUnitorAssocInv_isModif_last {X X' : B} (u : X ⟶ X') (P : B) :
    IsModif (compNat (assocInvNatLast (unitObj B) P u) (blockInterchange (lunit P) u)) (lunitNat (𝟙 P ⊗ₘ u))
      (leftTwoUnitorAssocInv P X').hom (leftTwoUnitorAssocInv P X).hom := by
  have h := leftTwoUnitorAssocInv_isModif_weak P u
  rw [leftTwoUnitorAssocInvTgtNat_id_eq] at h
  exact h

/-- Mirror of `k16Gen_isModif_first` (`SortBotLevelsBoxesLiftCubes`): **`k6Gen` is a modification along the block** (the associator
`a•` against the interchange of an event `S` on the first strand with an event `u` on the last): `k6Gen S P − : a•_{Z,P,−} ⊙ ((S ⊗ U_P) ⊗ U)
≅ (S ⊗ U_{P⊗−}) ⊙ a•_{W,P,−}` satisfies the modification axiom at `u : X ⟶ X'` from `compNat (assocInvNatLast Z P u)
(blockInterchange (S ⊗ U_P) u)` to `compNat (blockInterchange S (U_P ⊗ u)) (assocInvNatLast W P u)`. `IsModif.interchange` of `a•` at
the product square `((idNat S)⁻¹, idNat U_P, idNat u)` with the unit constraints `tensorIdLeft` on the `u`-side (`IsModif.mapId` of `⊗` at
`(S, U_P)`, the local `hT`) and `tensorIdRight` on the `S`-side (`whiskerNatLeft_idNat_isModif_weak`) absorbed; cb's proof read through the
dictionary, with `blockInterchange` written as `postNat` by et's `blockInterchange_eq_interchanger_symm_weak` and
`interchanger_symm_eq_postNat`. Statement: su (the token mirror); proof: G1's hand EE (2026-11-15), pasted byte-exact. -/
theorem k6Gen_isModif_last {X X' : B} (u : X ⟶ X') (P : B) {Z W : B} (S : Z ⟶ W) :
    IsModif (compNat (assocInvNatLast Z P u) (blockInterchange (S ⊗ₘ 𝟙 P) u)) (compNat (blockInterchange S (𝟙 P ⊗ₘ u)) (assocInvNatLast W P u)) (k6Gen S P X').hom (k6Gen S P X).hom := by
  -- `blockInterchange_eq_postNat` under the weak class, cb's generic (unmirrored) statement: et's
  -- `blockInterchange_eq_interchanger_symm_weak` with `interchanger_symm_eq_postNat`
  have hP : ∀ {X X' Y Y' : B} (g : X ⟶ X') (f : Y ⟶ Y'),
      blockInterchange g f = postNat (tensorFun B) (Iso.prod (λ_ g ≪≫ (ρ_ g).symm) (ρ_ f ≪≫ (λ_ f).symm)) := by
    intro X X' Y Y' g f
    rw [blockInterchange_eq_interchanger_symm_weak, interchanger_symm_eq_postNat]
  -- the same, inverted (the shape the squares of `hT` have)
  have hP' : ∀ {X X' Y Y' : B} (g : X ⟶ X') (f : Y ⟶ Y'),
      (blockInterchange f g).symm = postNat (tensorFun B) (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm)) := by
    intro X X' Y Y' g f
    rw [hP, postNat_symm']; rfl
  -- the unit constraint `tensorIdLeft − P u` is natural along `S` (local: Modif's `tensorIdLeft_isModif` re-bound)
  have hT : IsModif (postNat (tensorFun B) (Iso.prod (whiskerNatRight (idNat S) (𝟙 P)) (λ_ u ≪≫ (ρ_ u).symm)))
      (blockInterchange (S ⊗ₘ 𝟙 P) u).symm (tensorIdLeft W P u).hom (tensorIdLeft Z P u).hom := by
    have h :=
      IsModif.map₂ (tensorFun B) ((IsModif.mapId (tensorFun B) (S ×ₘ 𝟙 P)).prod (IsModif.id (λ_ u ≪≫ (ρ_ u).symm)))
    rw [idNat_prod] at h
    rw [hP', whiskerNatRight_eq_postNat]
    exact h
  have eK : postNat (tensorFun B) (Iso.prod (idNat S).symm (idNat (𝟙 P))) = (whiskerNatRight (idNat S) (𝟙 P)).symm := by
    rw [whiskerNatRight_eq_postNat, postNat_symm']
    congr 1
    ext <;> simp only [Iso.prod_hom, Iso.prod_inv, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      Bicategory.unitors_equal, Bicategory.unitors_inv_equal]
  have hA : IsModif
      (compNat (postNat (tensorFun B)
          (Iso.prod (idNat S).symm (postNat (tensorFun B) (Iso.prod (idNat (𝟙 P)) (idNat u)))))
        (assocInvNat (𝟙 W) (𝟙 P) u))
      (compNat (assocInvNat (𝟙 Z) (𝟙 P) u)
        (postNat (tensorFun B) (Iso.prod (whiskerNatRight (idNat S) (𝟙 P)).symm (idNat u))))
      (assocInvNat S (𝟙 P) (𝟙 X')).hom (assocInvNat S (𝟙 P) (𝟙 X)).hom := by
    have h :=
      IsModif.interchange (assocEquiv B).inv
        (Iso.prod (idNat S).symm (Iso.prod (idNat (𝟙 P)) (idNat u)) :
          (𝟙 Z ×ₘ (𝟙 P ×ₘ u)) ≫ (S ×ₘ (𝟙 P ×ₘ 𝟙 X')) ≅ (S ×ₘ (𝟙 P ×ₘ 𝟙 X)) ≫ (𝟙 W ×ₘ (𝟙 P ×ₘ u)))
    rw [postNat_assocTarget, postNat_assocSource, eK] at h
    exact h
  have eT := IsModif.symm_iso_eq (θ := tensorIdLeft W P u) (θ' := tensorIdLeft Z P u) hT
  have eT' : whiskerRightIso (tensorIdLeft Z P u) ((S ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 X') ≪≫ blockInterchange (S ⊗ₘ 𝟙 P) u =
      postNat (tensorFun B) (Iso.prod (whiskerNatRight (idNat S) (𝟙 P)).symm (idNat u)) ≪≫
        whiskerLeftIso ((S ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 X) (tensorIdLeft W P u) := by
    rw [postNat_symm'] at eT
    exact eT
  have hH := IsModif.map₂ (tensorFun B) ((IsModif.id (idNat S).symm).prod (whiskerNatLeft_idNat_isModif_weak u P))
  have eH : postNat (tensorFun B) (Iso.prod (idNat S).symm (idNat (𝟙 P ⊗ₘ u))) = blockInterchange S (𝟙 P ⊗ₘ u) := by
    rw [hP]; rfl
  rw [eH] at hH
  have h2 :=
    (IsModif.symm (θ := assocInvNat S (𝟙 P) (𝟙 X')) (θ' := assocInvNat S (𝟙 P) (𝟙 X)) hA).postWhisker (tensorIdLeft W P u)
  rw [compNat_whiskerLeft, compNat_whiskerLeft, ← eT', ← compNat_conj_middle] at h2
  exact IsModif.trans (A := (assocInvNat S (𝟙 P) (𝟙 X')).symm) (A' := (assocInvNat S (𝟙 P) (𝟙 X)).symm)
    (B := whiskerRightIso (tensorIdRight S P X') (assocInv W P X')) (B' := whiskerRightIso (tensorIdRight S P X) (assocInv W P X))
    h2 (hH.whiskerRight (assocInvNatLast W P u))

end ModifFirst

section Cubes

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {Bx Bx' : B} (u : Bx ⟶ Bx')

variable (P S S' R' : B) (eS : S ⊗ S' ⟶ unitObj B)

/-- Mirror of `rtuLiftCell_cube` (`SortBotLevelsBoxesLiftCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The triangle cube** (`rightTwoUnitor_naturality`, lifted): `rtuLiftCellMirror` is natural in `Bx` along `u`. -/
theorem rtuLiftCellMirror_cube :
    𝟙 ((𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx) ≫ (𝟙 R' ⊗ₘ (lunit P ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ u))) ⊗≫ (rtuLiftCellMirror Bx P R').hom ▷ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ u)) ⊗≫ (k9MirrorGen R' (𝟙 P ⊗ₘ u)).hom ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 P ⊗ₘ u))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ Bx'))) =
      𝟙 ((𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx) ≫ (𝟙 R' ⊗ₘ (lunit P ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ u))) ⊗≫
      (𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx) ◁ (leftStrandLift (blockInterchange (lunit P) u).symm R').hom ⊗≫
      (leftStrandLift (assocInvNatLast (unitObj B) P u).symm R').hom ▷ (𝟙 R' ⊗ₘ (lunit P ⊗ₘ 𝟙 Bx')) ⊗≫
      (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 P ⊗ₘ u))) ◁ (rtuLiftCellMirror Bx' P R').hom ⊗≫
      𝟙 ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 P ⊗ₘ u))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ Bx'))) := by
  have hL :=
      (IsModif.symm (θ := (tensorLeft R').mapComp (assocInv (unitObj B) P Bx') (lunit P ⊗ₘ 𝟙 Bx')) (θ' := (tensorLeft R').mapComp (assocInv (unitObj B) P Bx) (lunit P ⊗ₘ 𝟙 Bx)) (IsModif.mapComp (tensorLeft R') (assocInvNatLast (unitObj B) P u) (blockInterchange (lunit P) u))).comp (IsModif.map₂ (tensorLeft R') (leftTwoUnitorAssocInv_isModif_last u P))
  have E : (rtuLiftCellMirror Bx P R').hom ▷ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ u)) ≫ (leftStrandLift (lunitNat (𝟙 P ⊗ₘ u)) R').inv = (compNat (leftStrandLift (assocInvNatLast (unitObj B) P u) R') (leftStrandLift (blockInterchange (lunit P) u) R')).inv ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 P ⊗ₘ u))) ◁ (rtuLiftCellMirror Bx' P R').hom := by
    have E0 := IsModif.inv_eq hL
    simp only [tensorLeft_mapComp_eq, Iso.symm_inv, tensorLeft_map₂, tensorLeft_map] at E0
    simp only [leftStrandLift_eq_postNat, rtuLiftCellMirror, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom]
    exact E0
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc, leftStrandLift_inv] at E
  rw [← k9MirrorGen_eq_lift] at E
  refine Eq.trans ?_ (Eq.trans (congrArg (fun (t : ((𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx) ≫ (𝟙 R' ⊗ₘ (lunit P ⊗ₘ 𝟙 Bx))) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ u)) ⟶ (𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 P ⊗ₘ u))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ Bx'))) => 𝟙 ((𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx) ≫ (𝟙 R' ⊗ₘ (lunit P ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (𝟙 P ⊗ₘ u))) ⊗≫ t ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ (𝟙 (unitObj B) ⊗ₘ (𝟙 P ⊗ₘ u))) ≫ (𝟙 R' ⊗ₘ lunit (P ⊗ Bx')))) E) ?_)
  ·  bicategory
  ·  bicategory

/-- Mirror of `k16LiftCell_cube` (`SortBotLevelsBoxesLiftCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The `k16Gen` cube**: `k16LiftCellMirror` is natural in `Bx` along `u`. -/
theorem k16LiftCellMirror_cube :
    𝟙 ((𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B ⊗ P) ⊗ₘ u))) ⊗≫ (k16LiftCellMirror Bx P eS R').hom ▷ (𝟙 R' ⊗ₘ (𝟙 (unitObj B ⊗ P) ⊗ₘ u)) ⊗≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ Bx))) ◁ (leftStrandLift (assocInvNatLast (unitObj B) P u).symm R').hom ⊗≫ (leftStrandLift (blockInterchange eS (𝟙 P ⊗ₘ u)).symm R').hom ▷ (𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx') ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (𝟙 P ⊗ₘ u))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ Bx'))) ≫ (𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx')) =
      𝟙 ((𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B ⊗ P) ⊗ₘ u))) ⊗≫
      (𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx) ◁ (leftStrandLift (blockInterchange (eS ⊗ₘ 𝟙 P) u).symm R').hom ⊗≫
      (leftStrandLift (assocInvNatLast (S ⊗ S') P u).symm R').hom ▷ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx')) ⊗≫
      (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (𝟙 P ⊗ₘ u))) ◁ (k16LiftCellMirror Bx' P eS R').hom ⊗≫
      𝟙 ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (𝟙 P ⊗ₘ u))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ Bx'))) ≫ (𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx')) := by
  have hL :=
      (IsModif.symm (θ := (tensorLeft R').mapComp (assocInv (S ⊗ S') P Bx') ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx')) (θ' := (tensorLeft R').mapComp (assocInv (S ⊗ S') P Bx) ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx)) (IsModif.mapComp (tensorLeft R') (assocInvNatLast (S ⊗ S') P u) (blockInterchange (eS ⊗ₘ 𝟙 P) u))).comp ((IsModif.map₂ (tensorLeft R') (k6Gen_isModif_last u P eS)).comp (IsModif.mapComp (tensorLeft R') (blockInterchange eS (𝟙 P ⊗ₘ u)) (assocInvNatLast (unitObj B) P u)))
  have E : (k16LiftCellMirror Bx P eS R').hom ▷ (𝟙 R' ⊗ₘ (𝟙 (unitObj B ⊗ P) ⊗ₘ u)) ≫ (compNat (leftStrandLift (blockInterchange eS (𝟙 P ⊗ₘ u)) R') (leftStrandLift (assocInvNatLast (unitObj B) P u) R')).inv = (compNat (leftStrandLift (assocInvNatLast (S ⊗ S') P u) R') (leftStrandLift (blockInterchange (eS ⊗ₘ 𝟙 P) u) R')).inv ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (𝟙 P ⊗ₘ u))) ◁ (k16LiftCellMirror Bx' P eS R').hom := by
    have E0 := IsModif.inv_eq hL
    simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv, tensorLeft_map₂, tensorLeft_map] at E0
    simp only [leftStrandLift_eq_postNat, k16LiftCellMirror, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom]
    exact E0
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc, leftStrandLift_inv] at E
  refine Eq.trans ?_ (Eq.trans (congrArg (fun (t : ((𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx))) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B ⊗ P) ⊗ₘ u)) ⟶ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (𝟙 P ⊗ₘ u))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ Bx'))) ≫ (𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx')) => 𝟙 ((𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx) ≫ (𝟙 R' ⊗ₘ ((eS ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (𝟙 (unitObj B ⊗ P) ⊗ₘ u))) ⊗≫ t ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ S') ⊗ₘ (𝟙 P ⊗ₘ u))) ≫ (𝟙 R' ⊗ₘ (eS ⊗ₘ 𝟙 (P ⊗ Bx'))) ≫ (𝟙 R' ⊗ₘ assocInv (unitObj B) P Bx'))) E) ?_)
  ·  bicategory
  ·  bicategory

/-- Mirror of `pentLiftCell_cube` (`SortBotLevelsBoxesLiftCubes`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The pentRev cube** (et's `pentagonInvPairMirror_natural₁`, lifted into `(−) ⊗ U_{R'}`): `pentLiftCellMirror` is natural in `Bx` along `u`. -/
theorem pentLiftCellMirror_cube :
    𝟙 ((𝟙 R' ⊗ₘ (assocInv S S' P ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (𝟙 ((S ⊗ S') ⊗ P) ⊗ₘ u))) ⊗≫ (pentLiftCellMirror Bx P S' S R').hom ▷ (𝟙 R' ⊗ₘ (𝟙 ((S ⊗ S') ⊗ P) ⊗ₘ u)) ⊗≫ ((𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx)) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx))) ◁ (leftStrandLift (assocInvNatLast (S ⊗ S') P u).symm R').hom ⊗≫ ((𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx))) ◁ ((leftStrandLift (assocInvNatLast S S' (𝟙 P ⊗ₘ u)).symm R').hom ▷ (𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx')) ⊗≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx) ◁ ((leftStrandLift (leftStrandLift (k16Gen S' P u) S) R').hom ▷ ((𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx')) ≫ (𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx'))) ⊗≫ (leftStrandLift (k16Gen S (S' ⊗ P) u) R').hom ▷ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx')) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx')) ≫ (𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx')) ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ (S' ⊗ P)) ⊗ₘ u)) ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx')) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx')) ≫ (𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx')) =
      𝟙 ((𝟙 R' ⊗ₘ (assocInv S S' P ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (𝟙 ((S ⊗ S') ⊗ P) ⊗ₘ u))) ⊗≫
      (leftStrandLift (blockInterchange (assocInv S S' P) u).symm R').hom ⊗≫
      (𝟙 R' ⊗ₘ (𝟙 (S ⊗ (S' ⊗ P)) ⊗ₘ u)) ◁ (pentLiftCellMirror Bx' P S' S R').hom ⊗≫
      𝟙 ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ (S' ⊗ P)) ⊗ₘ u)) ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx')) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx')) ≫ (𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx')) := by
  have hB : IsModif (interchanger (assocInv S S' P) u).symm (compNat (k16Gen S (S' ⊗ P) u).symm (compNat (k16GenLeft u P S' S) (compNat (assocInvNatLast S S' (𝟙 P ⊗ₘ u)) (assocInvNatLast (S ⊗ S') P u)))) (pentagonInvPairMirror S S' P Bx').hom (pentagonInvPairMirror S S' P Bx).hom := pentagonInvPairMirror_natural₁ u P S' S
  rw [← blockInterchange_eq_interchanger_symm_weak] at hB
  have hL :=
      (IsModif.map₂ (tensorLeft R') hB).comp ((IsModif.mapComp (tensorLeft R') (k16Gen S (S' ⊗ P) u).symm (compNat (k16GenLeft u P S' S) (compNat (assocInvNatLast S S' (𝟙 P ⊗ₘ u)) (assocInvNatLast (S ⊗ S') P u)))).comp (((IsModif.mapComp (tensorLeft R') (k16GenLeft u P S' S) (compNat (assocInvNatLast S S' (𝟙 P ⊗ₘ u)) (assocInvNatLast (S ⊗ S') P u))).whiskerLeft (postNat (tensorLeft R') (k16Gen S (S' ⊗ P) u).symm)).comp (((IsModif.mapComp (tensorLeft R') (assocInvNatLast S S' (𝟙 P ⊗ₘ u)) (assocInvNatLast (S ⊗ S') P u)).whiskerLeft (postNat (tensorLeft R') (k16GenLeft u P S' S))).whiskerLeft (postNat (tensorLeft R') (k16Gen S (S' ⊗ P) u).symm))))
  have E : ((tensorFun B).map₂ (𝟙 (𝟙 R') ×ₘ (pentagonInvPairMirror S S' P Bx).hom) ≫ (tensorLeftComp R' (assoc S (S' ⊗ P) Bx) ((𝟙 S ⊗ₘ assoc S' P Bx) ≫ assocInv S S' (P ⊗ Bx) ≫ assocInv (S ⊗ S') P Bx)).inv ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx) ◁ (tensorLeftComp R' (𝟙 S ⊗ₘ assoc S' P Bx) (assocInv S S' (P ⊗ Bx) ≫ assocInv (S ⊗ S') P Bx)).inv ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx) ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx)) ◁ (tensorLeftComp R' (assocInv S S' (P ⊗ Bx)) (assocInv (S ⊗ S') P Bx)).inv)) ▷ (𝟙 R' ⊗ₘ (𝟙 ((S ⊗ S') ⊗ P) ⊗ₘ u)) ≫ (compNat (leftStrandLift (k16Gen S (S' ⊗ P) u).symm R') (compNat (leftStrandLift (k16GenLeft u P S' S) R') (compNat (leftStrandLift (assocInvNatLast S S' (𝟙 P ⊗ₘ u)) R') (leftStrandLift (assocInvNatLast (S ⊗ S') P u) R')))).inv = (leftStrandLift (blockInterchange (assocInv S S' P) u) R').inv ≫ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ (S' ⊗ P)) ⊗ₘ u)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 R') ×ₘ (pentagonInvPairMirror S S' P Bx').hom) ≫ (tensorLeftComp R' (assoc S (S' ⊗ P) Bx') ((𝟙 S ⊗ₘ assoc S' P Bx') ≫ assocInv S S' (P ⊗ Bx') ≫ assocInv (S ⊗ S') P Bx')).inv ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx') ◁ (tensorLeftComp R' (𝟙 S ⊗ₘ assoc S' P Bx') (assocInv S S' (P ⊗ Bx') ≫ assocInv (S ⊗ S') P Bx')).inv ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx') ◁ ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx')) ◁ (tensorLeftComp R' (assocInv S S' (P ⊗ Bx')) (assocInv (S ⊗ S') P Bx')).inv)) := by
    have E0 := IsModif.inv_eq hL
    simp only [tensorLeft_mapComp_eq, Iso.symm_hom, tensorLeft_map₂, tensorLeft_map] at E0
    simp only [leftStrandLift_eq_postNat]
    exact E0
  simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc, leftStrandLift_inv, k16GenLeft_eq_lift, leftStrandLift_symm, Iso.symm_symm_eq] at E
  simp only [pentLiftCellMirror, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun (t : ((𝟙 R' ⊗ₘ (assocInv S S' P ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (𝟙 ((S ⊗ S') ⊗ P) ⊗ₘ u))) ⟶ (𝟙 R' ⊗ₘ (𝟙 (S ⊗ (S' ⊗ P)) ⊗ₘ u)) ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx')) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx')) ≫ (𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx')) => 𝟙 ((𝟙 R' ⊗ₘ (assocInv S S' P ⊗ₘ 𝟙 Bx)) ≫ (𝟙 R' ⊗ₘ (𝟙 ((S ⊗ S') ⊗ P) ⊗ₘ u))) ⊗≫ t ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ (𝟙 (S ⊗ (S' ⊗ P)) ⊗ₘ u)) ≫ (𝟙 R' ⊗ₘ assoc S (S' ⊗ P) Bx') ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ assoc S' P Bx')) ≫ (𝟙 R' ⊗ₘ assocInv S S' (P ⊗ Bx')) ≫ (𝟙 R' ⊗ₘ assocInv (S ⊗ S') P Bx'))) E) ?_)
  ·  bicategory
  ·  bicategory

end Cubes

end Cattrace.MonoidalBicategory
