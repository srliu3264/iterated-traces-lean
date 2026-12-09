import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpOverNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpNaturality
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundleOver

/-!
# The nested jump over two strands is the jump over the bundle (statement file)

STATEMENT FILE (G3, a450e, for G1's worker D) — the over-side mirror of JumpNaturality's §NestedJump (`nestedJumpTop_eq`,
ll. 465–683, "the nested jump is the jump under the bundle"), for the sink brick of the walk block `g1eRASq21Blk537`.
Deliverable: this file with the `sorry` replaced; helpers `jon_`-prefixed in a section above. `JumpBundleOver` (the S1-over
law `jumpOverCell_tensor : jumpOverCell (u ⊗ t) S = jumpOverCellSplit u t S`, G1's zam worker) is imported; compile against a
private copy until it is landed.

The top strand is a WORD `tW : Obj B` (its 1-cells are `tW.eval`): the `rebr` of `mergeOverTop₂W` has the strand's word inside,
so that the atom instance (`tW = .atom t`) is G4's `M511` by `rfl` and the bundle instance (`tW = (.atom t).tensor (.atom r)`)
is the one inside G4's `unmergeT` cells; `nestedJumpOverTopW_eq` is stated for every `tW`, since its proof never looks
inside the strand (`jumpOverCell_tensor` at `u ⊗ tW.eval`, the `Cell` of the `rebr` is word-generic).

The two-strand shapes here are exactly those of G4's cells for the block (Blk21Transport_stmt.lean, `g1eRASq21Blk537Jump`,
`E522`): `mergeOverTop₂ d* A A d*` is G4's `M511 = g1eRASq21C511Aux1 ≪≫ whiskerLeftIso _ (whiskerRightIso (hexSVar₁ A d* (d*⊗A)).symm _)`
by `rfl` (the `rebr` words are the generated words with `Obj.atom`s), `mergeOverTop₃ d* A d* A d*` is G4's unmergeT core
`(g1eRASq21C522Aux2 ≪≫ (g1eRASq21C522Aux1 ≪≫ whiskerLeftIso _ (whiskerRightIso (hexSVar₁ d* (A⊗d*) (d*⊗A)).symm _)).symm).symm` by `rfl`.

Route for `nestedJumpOverTop_eq` (mirror of `nestedJumpTop_eq`, line by line): `jumpOverTop_eq`-type normal form of
`jumpOverTop t S` (JumpNaturality `jumpUnderTop_eq`, `tlComp₁₂_jumpUnderTop` mirrored with `jumpOverCell`, `tlComp₂₃`),
`jumpOverStrand_eq_core` (JumpOverNat), the `rebr` of `mergeOverTop₂` by `rebr_eq_cell` with an explicit `Cell`
(mirror of `mergeTop₂Cell`/`mergeTop₂_rebr_eq`/`mergeTop₂_eq_cells`), `hexSVar₁` for the two crossings
(`hexSVar₁_rebrConj`/`hexSVar₁_symm_rebrConj`, XiNormalForm), the `_hom_eq` normal forms of both sides
(`nestedJumpTop_hom_eq`/`mergedJumpTop_hom_eq` mirrored), then `jumpOverCell_tensor` (JumpBundleOver) and
`runitInvTensor_eq_runitInvOfTensor` for the unit regroup `srcTopBlock₂`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Words

variable {B : Type u}

/-- The word of `crossTopOver z₁ z₂ t`: `b_{t,Z} ⊙ a_{z₁,z₂,t}`. -/
abbrev wCrossTopOver (z₁ z₂ t : Obj B) : Word (t.tensor (z₁.tensor z₂)) (z₁.tensor (z₂.tensor t)) :=
  .comp (.braid t (z₁.tensor z₂)) (.assoc z₁ z₂ t)

/-- The word of `crossOver z₁ z₂ u T` (JumpOverNat). -/
abbrev wCrossOver (z₁ z₂ u T : Obj B) : Word (u.tensor (z₁.tensor (z₂.tensor T))) (z₁.tensor (z₂.tensor (u.tensor T))) :=
  .comp (.whiskerL u (.assocInv z₁ z₂ T)) (.comp (.assocInv u (z₁.tensor z₂) T)
    (.comp (.whiskerR (.braid u (z₁.tensor z₂)) T) (.comp (.assoc (z₁.tensor z₂) u T) (.assoc z₁ z₂ (u.tensor T)))))

/-- The word of the target of `hexSVar₁ u t Z`: `a ⊙ (u ⊗ b_{t,Z}) ⊙ a• ⊙ (b_{u,Z} ⊗ t) ⊙ a`. -/
abbrev wHexSVar₁ (u t Z : Obj B) : Word ((u.tensor t).tensor Z) (Z.tensor (u.tensor t)) :=
  .comp (.assoc u t Z) (.comp (.whiskerL u (.braid t Z)) (.comp (.assocInv u Z t)
    (.comp (.whiskerR (.braid u Z) t) (.assoc Z u t))))

/-- A block word of two strands around a crossing word `c` of `u ⊗ t` with `Z` (over side): `a• ⊙ c ⊙ a`. -/
abbrev wBlockOver₂ (z₁ z₂ u t : Obj B)
    (c : Word ((u.tensor t).tensor (z₁.tensor z₂)) ((z₁.tensor z₂).tensor (u.tensor t))) :
    Word (u.tensor (t.tensor (z₁.tensor z₂))) (z₁.tensor (z₂.tensor (u.tensor t))) :=
  .comp (.assocInv u t (z₁.tensor z₂)) (.comp c (.assoc z₁ z₂ (u.tensor t)))

end Words

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- The single crossing of the top strand on the over side, as `jumpOverTop` leaves it: `b_{t,Z} ⊙ a_{z₁,z₂,t}`. -/
abbrev crossTopOver (z₁ z₂ t : B) : t ⊗ (z₁ ⊗ z₂) ⟶ z₁ ⊗ (z₂ ⊗ t) := braid t (z₁ ⊗ z₂) ≫ assoc z₁ z₂ t

/-- The block crossing `⟦(u t) ▷ Z⟧` of two strands on the over side: `a•_{u,t,Z} ⊙ b_{u⊗t,Z} ⊙ a_{z₁,z₂,u⊗t}`
(G4's `β3coreA` at `(d*, A, A, d*)`). -/
abbrev crossBlockOver₂ (z₁ z₂ u t : B) : u ⊗ (t ⊗ (z₁ ⊗ z₂)) ⟶ z₁ ⊗ (z₂ ⊗ (u ⊗ t)) :=
  assocInv u t (z₁ ⊗ z₂) ≫ braid (u ⊗ t) (z₁ ⊗ z₂) ≫ assoc z₁ z₂ (u ⊗ t)

/-- The block crossing of three strands on the over side, bracketed as the walk's `unmergeT` target (`Cr₅_in`). -/
abbrev crossBlockOver₃ (z₁ z₂ u t r : B) : u ⊗ (t ⊗ (r ⊗ (z₁ ⊗ z₂))) ⟶ z₁ ⊗ (z₂ ⊗ (u ⊗ (t ⊗ r))) :=
  (((𝟙 u ⊗ₘ assocInv t r (z₁ ⊗ z₂)) ≫ assocInv u (t ⊗ r) (z₁ ⊗ z₂)) ≫ braid (u ⊗ (t ⊗ r)) (z₁ ⊗ z₂)) ≫
    assoc z₁ z₂ (u ⊗ (t ⊗ r))

/-- **The merge of the top crossing under `u` with the strand crossing of `u`** into the block crossing, the top strand a
word `tW`: the generated `rebr` of the two words, then `hexSVar₁ u tW.eval Z` inverted under `a•_{u,t,Z}` and over
`a_{z₁,z₂,u⊗t}` (G4's `M511` at `tW = .atom d*`, the inner cell of G4's `unmergeT` at `tW = (.atom A).tensor (.atom d*)`). -/
noncomputable def mergeOverTop₂W (z₁ z₂ u : B) (tW : Obj B) :
    (𝟙 u ⊗ₘ crossTopOver z₁ z₂ tW.eval) ≫ crossOver z₁ z₂ u tW.eval ≅ crossBlockOver₂ z₁ z₂ u tW.eval :=
  rebr (.comp (.whiskerL (.atom u) (wCrossTopOver (.atom z₁) (.atom z₂) tW)) (wCrossOver (.atom z₁) (.atom z₂) (.atom u) tW))
      (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom u) tW (wHexSVar₁ (.atom u) tW ((Obj.atom z₁).tensor (.atom z₂)))) ≪≫
    whiskerLeftIso (assocInv u tW.eval (z₁ ⊗ z₂))
      (whiskerRightIso (hexSVar₁ u tW.eval (z₁ ⊗ z₂)).symm (assoc z₁ z₂ (u ⊗ tW.eval)))

/-- The merge at an atom strand `t`: the same words with `.atom t` (G4's `M511` at `(d*, A, A, d*)` by `rfl`). -/
noncomputable def mergeOverTop₂ (z₁ z₂ u t : B) :
    (𝟙 u ⊗ₘ crossTopOver z₁ z₂ t) ≫ crossOver z₁ z₂ u t ≅ crossBlockOver₂ z₁ z₂ u t :=
  rebr (.comp (.whiskerL (.atom u) (wCrossTopOver (.atom z₁) (.atom z₂) (.atom t)))
        (wCrossOver (.atom z₁) (.atom z₂) (.atom u) (.atom t)))
      (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom u) (.atom t) (wHexSVar₁ (.atom u) (.atom t) ((Obj.atom z₁).tensor (.atom z₂)))) ≪≫
    whiskerLeftIso (assocInv u t (z₁ ⊗ z₂)) (whiskerRightIso (hexSVar₁ u t (z₁ ⊗ z₂)).symm (assoc z₁ z₂ (u ⊗ t)))

/-- The atom merge is the word merge at `.atom t`. -/
theorem mergeOverTop₂_eq_W (z₁ z₂ u t : B) : mergeOverTop₂ z₁ z₂ u t = mergeOverTop₂W z₁ z₂ u (.atom t) := rfl

/-- The merge at a bundle strand `t ⊗ r`: the word merge at `(.atom t).tensor (.atom r)` with the evaluated types (the inner
cell of G4's `unmergeT` at `(d*, A, d*, A, d*)`). -/
noncomputable def mergeOverTop₂T (z₁ z₂ u t r : B) :
    (𝟙 u ⊗ₘ crossTopOver z₁ z₂ (t ⊗ r)) ≫ crossOver z₁ z₂ u (t ⊗ r) ≅ crossBlockOver₂ z₁ z₂ u (t ⊗ r) :=
  mergeOverTop₂W z₁ z₂ u ((Obj.atom t).tensor (.atom r))

/-- **The merge of the block crossing of `t ⊗ r` under `u` with the strand crossing of `u`** into the block crossing of
the three strands, in the walk's shape (G4's `unmergeT` core inverted: `rebr`, `rebr` with `hexSVar₁ u (t ⊗ r) Z`). -/
noncomputable def mergeOverTop₃ (z₁ z₂ u t r : B) :
    (𝟙 u ⊗ₘ crossBlockOver₂ z₁ z₂ t r) ≫ crossOver z₁ z₂ u (t ⊗ r) ≅ crossBlockOver₃ z₁ z₂ u t r :=
  (rebr (.comp (.comp (.comp (.whiskerL (.atom u) (.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))))
          (.braid (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r))) ((Obj.atom z₁).tensor (.atom z₂)))) (.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r)))))
      (.comp (.comp (.whiskerL (.atom u) (.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))))
        (.comp (.braid (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r))) ((Obj.atom z₁).tensor (.atom z₂))) (.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r)))))) ≪≫
    (rebr (.comp (.whiskerL (.atom u) (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom t) (.atom r) (.braid ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂)))))
          (wCrossOver (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r))))
        (.comp (.comp (.whiskerL (.atom u) (.assocInv (.atom t) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))) (.assocInv (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))))
          (.comp (wHexSVar₁ (.atom u) ((Obj.atom t).tensor (.atom r)) ((Obj.atom z₁).tensor (.atom z₂))) (.assoc (.atom z₁) (.atom z₂) (Obj.tensor (.atom u) ((Obj.atom t).tensor (.atom r)))))) ≪≫
      whiskerLeftIso ((𝟙 u ⊗ₘ assocInv t r (z₁ ⊗ z₂)) ≫ assocInv u (t ⊗ r) (z₁ ⊗ z₂))
        (whiskerRightIso (hexSVar₁ u (t ⊗ r) (z₁ ⊗ z₂)).symm (assoc z₁ z₂ (u ⊗ (t ⊗ r))))).symm).symm

/-- **The unit regroup of the created pair under a strand**: `(U_u ⊗ (R•_t ⊙ (U_t ⊗ S))) ⊙ a•_{u,t,Z} ≅ R•_{u⊗t} ⊙ (U_{u⊗t} ⊗ S)`
(the tensorator, the naturality of `a•` at `(U, U, S)`, `runitInvOfTensor`, the unit constraint `tensorIdLeft`; one layer
of `srcTopBlock₃`). -/
noncomputable def srcTopBlock₂ (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (𝟙 u ⊗ₘ srcTop t S) ≫ assocInv u t (z₁ ⊗ z₂) ≅ srcTop (u ⊗ t) S :=
  whiskerRightIso (tlComp₁₂ u (Iso.refl (runitInv t ≫ (𝟙 t ⊗ₘ S)))) (assocInv u t (z₁ ⊗ z₂)) ≪⊗≫
    whiskerLeftIso (𝟙 u ⊗ₘ runitInv t) (assocInvNat (𝟙 u) (𝟙 t) S) ≪⊗≫
    whiskerRightIso (runitInvOfTensor u t).symm ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ≪⊗≫
    whiskerLeftIso (runitInv (u ⊗ t)) (tensorIdLeft u t S) ≪⊗≫ Iso.refl _

/-- The nested jump over two strands (the top strand a word `tW`): the jump over `u` with `tW.eval` stacked, the top jump over
`tW.eval` under `U_u ⊗ −`, the merge `mergeOverTop₂W` (the shape of the walk's three jumps and merge, at the two inner
strands and at the outer). -/
noncomputable def nestedJumpOverTopW (u : B) (tW : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    srcIns (u ⊗ tW.eval) S ≅ (𝟙 u ⊗ₘ srcTop tW.eval S) ≫ crossBlockOver₂ z₁ z₂ u tW.eval :=
  jumpOverStrand u tW.eval S ≪≫ whiskerRightIso (tlComp₁₂ u (jumpOverTop tW.eval S)) (crossOver z₁ z₂ u tW.eval) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 u ⊗ₘ srcTop tW.eval S) (mergeOverTop₂W z₁ z₂ u tW)

/-- The merged form: the top jump over the bundle `u ⊗ tW.eval`, the created pair regrouped strand-wise by `srcTopBlock₂`, the
associator putting the regroup's `a•_{u,t,Z}` into the block crossing. -/
noncomputable def mergedJumpOverTopW (u : B) (tW : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    srcIns (u ⊗ tW.eval) S ≅ (𝟙 u ⊗ₘ srcTop tW.eval S) ≫ crossBlockOver₂ z₁ z₂ u tW.eval :=
  jumpOverTop (u ⊗ tW.eval) S ≪≫
    whiskerRightIso (srcTopBlock₂ u tW.eval S).symm (crossTopOver z₁ z₂ (u ⊗ tW.eval)) ≪≫ α_ _ _ _

section JonHelpers

/-! ### A. `U_u ⊗ −` on the top jump over `t` -/

section TopJumpWhiskeredOver

variable (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- `tlWhisk u (jumpOverCell t S)` is the whiskered over-jump `jumpOverCellL u t S` between the tensorators
(`tlComp₂₃_jumpOverCell`; mirror of `tlWhisk_eq_tlComp₂₃`). -/
theorem jon_tlWhisk_jumpOverCell :
    tlWhisk u (jumpOverCell t S) =
      (tensorLeftComp u (lunitInv t) (S ⊗ₘ 𝟙 t)).symm ≪≫ jumpOverCellL u t S ≪≫
        tensorLeftComp₃ u (runitInv t) (𝟙 t ⊗ₘ S) (braid t (z₁ ⊗ z₂)) := by
  rw [← tlComp₂₃_jumpOverCell]
  ext
  simp [tlComp₂₃]

/-- **`U_u ⊗ −` on the top jump over `t`**: `tlComp₁₂ u (jumpOverTop t S)` is the tensorator of the three letters of
`ins_t S`, the whiskered jump `jumpOverCellL u t S` under the idle letter `U_u ⊗ a_{z₁,z₂,t}`, and the regrouping
tensorators of `U_u ⊗ srcTop t S` and of `U_u ⊗ crossTopOver` (mirror of `tlComp₁₂_jumpUnderTop`; no unit is inserted on
the over side). -/
theorem jon_tlComp₁₂_jumpOverTop :
    tlComp₁₂ u (jumpOverTop t S) =
      (tensorLeftComp₃ u (lunitInv t) (S ⊗ₘ 𝟙 t) (assoc z₁ z₂ t)).symm ≪⊗≫
        whiskerRightIso (jumpOverCellL u t S) (𝟙 u ⊗ₘ assoc z₁ z₂ t) ≪⊗≫
        whiskerLeftIso ((𝟙 u ⊗ₘ runitInv t) ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S)))
          (tensorLeftComp u (braid t (z₁ ⊗ z₂)) (assoc z₁ z₂ t)) ≪⊗≫
        whiskerRightIso (tensorLeftComp u (runitInv t) (𝟙 t ⊗ₘ S)) (𝟙 u ⊗ₘ crossTopOver z₁ z₂ t) := by
  have hJ := congrArg Iso.hom (jon_tlWhisk_jumpOverCell u t S)
  simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom] at hJ
  ext
  simp only [tlComp₁₂, jumpOverTop, tlWhisk, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc, Category.comp_id, Category.id_comp, id_whiskerRight]
  repeat (first
    | rw [map₂_id_prod_comp]
    | rw [map₂_id_prod_whiskerLeft]
    | rw [map₂_id_prod_whiskerRight]
    | rw [map₂_id_prod_associator_hom]
    | rw [map₂_id_prod_associator_inv])
  rw [hJ]
  simp only [tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc, whisker_assoc, whiskerLeft_hom_inv_whiskerRight_assoc, Iso.hom_inv_id, Category.comp_id]
  bicategory

end TopJumpWhiskeredOver

/-! ### B. The merge `mergeOverTop₂` through its formal cell -/

section MergeCellsOver

/-- The formal bookkeeping cell of `mergeOverTop₂`'s `rebr`: `U_u ⊗ (b_{t,Z} ⊙ a_{z₁,z₂,t})` splits (the tensorator),
`(U_u ⊗ a) ⊙ (U_u ⊗ a•)` cancels (the unit of `a_{z₁,z₂,t}` under `u`), `a•_{u,t,Z} ⊙ a_{u,t,Z}` is inserted at the front
(the counit of `a`), with the reassociations of `⊙` (mirror of `mergeTop₂Cell`). -/
def jon_mergeOverTop₂Cell (z₁ z₂ u t : Obj B) :
    Cell (.comp (.whiskerL u (wCrossTopOver z₁ z₂ t)) (wCrossOver z₁ z₂ u t))
      (wBlockOver₂ z₁ z₂ u t (wHexSVar₁ u t (z₁.tensor z₂))) :=
  let Z := z₁.tensor z₂
  let b := Word.braid t Z
  let a := Word.assoc z₁ z₂ t
  let ai := Word.assocInv z₁ z₂ t
  let Ub := Word.whiskerL u b
  let Ua := Word.whiskerL u a
  let Uai := Word.whiskerL u ai
  let C := Word.assocInv u Z t
  let D := Word.whiskerR (Word.braid u Z) t
  let E := Word.assoc Z u t
  let A₂ := Word.assoc z₁ z₂ (u.tensor t)
  let H := Word.assocInv u t Z
  let K := Word.assoc u t Z
  let rest' := C.comp (D.comp (E.comp A₂))
  let c₁ : Cell (.comp (.whiskerL u (b.comp a)) (Uai.comp rest')) (Ub.comp rest') :=
    .trans (.compR (.symm (.whiskerLComp u b a)) (Uai.comp rest'))
    (.trans (.compAssoc Ub Ua (Uai.comp rest'))
    (.compL Ub (.trans (.symm (.compAssoc Ua Uai rest'))
      (.trans (.compR (.whiskerLComp u a ai) rest')
      (.trans (.compR (.whiskerL u (.symm (.assocUnit z₁ z₂ t))) rest')
      (.trans (.compR (.whiskerLId u (Z.tensor t)) rest')
      (.idComp rest')))))))
  let c₂ : Cell (Ub.comp rest') (H.comp (K.comp (Ub.comp rest'))) :=
    .trans (.symm (.idComp (Ub.comp rest')))
    (.trans (.compR (.symm (.assocCounit u t Z)) (Ub.comp rest'))
    (.compAssoc H K (Ub.comp rest')))
  let c₃ : Cell (K.comp (Ub.comp rest')) ((K.comp (Ub.comp (C.comp (D.comp E)))).comp A₂) :=
    .trans (.compL K (.compL Ub (.compL C (.symm (.compAssoc D E A₂)))))
    (.trans (.compL K (.compL Ub (.symm (.compAssoc C (D.comp E) A₂))))
    (.trans (.compL K (.symm (.compAssoc Ub (C.comp (D.comp E)) A₂)))
    (.symm (.compAssoc K (Ub.comp (C.comp (D.comp E))) A₂))))
  .trans c₁ (.trans c₂ (.compL H c₃))

/-- `mergeOverTop₂W`'s `rebr` is the 2-cell of `jon_mergeOverTop₂Cell` at the strand's word (`rebr_eq_cell`). -/
theorem jon_mergeOverTop₂W_rebr_eq (z₁ z₂ u : B) (tW : Obj B) :
    rebr (.comp (.whiskerL (.atom u) (wCrossTopOver (.atom z₁) (.atom z₂) tW))
        (wCrossOver (.atom z₁) (.atom z₂) (.atom u) tW))
      (wBlockOver₂ (.atom z₁) (.atom z₂) (.atom u) tW (wHexSVar₁ (.atom u) tW ((Obj.atom z₁).tensor (.atom z₂)))) =
    (jon_mergeOverTop₂Cell (.atom z₁) (.atom z₂) (.atom u) tW).eval :=
  rebr_eq_cell _ _

set_option maxHeartbeats 1000000 in
/-- **The merge `mergeOverTop₂W` through its formal cell** (the top strand a word `tW`): the tensorator of `U_u ⊗ crossTopOver` split, the inserted unit
of `a_{z₁,z₂,t}` under `u` removed (`whiskerLeftEquivUnit u (assocUnit z₁ z₂ t)` inverted), the counit of `a_{u,t,Z}`
inserted, then `hexSVar₁⁻¹` (mirror of `mergeTop₂_eq_cells`). -/
theorem jon_mergeOverTop₂W_eq_cells (z₁ z₂ u : B) (tW : Obj B) :
    mergeOverTop₂W z₁ z₂ u tW =
      whiskerRightIso (tensorLeftComp u (braid tW.eval (z₁ ⊗ z₂)) (assoc z₁ z₂ tW.eval)).symm (crossOver z₁ z₂ u tW.eval) ≪⊗≫
        whiskerLeftIso (𝟙 u ⊗ₘ braid tW.eval (z₁ ⊗ z₂))
          (whiskerRightIso (whiskerLeftEquivUnit u (assocUnit z₁ z₂ tW.eval)).symm
            (assocInv u (z₁ ⊗ z₂) tW.eval ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 tW.eval) ≫ assoc (z₁ ⊗ z₂) u tW.eval ≫ assoc z₁ z₂ (u ⊗ tW.eval))) ≪⊗≫
        whiskerRightIso (assocCounit u tW.eval (z₁ ⊗ z₂)).symm
          ((𝟙 u ⊗ₘ braid tW.eval (z₁ ⊗ z₂)) ≫ assocInv u (z₁ ⊗ z₂) tW.eval ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 tW.eval) ≫ assoc (z₁ ⊗ z₂) u tW.eval ≫
            assoc z₁ z₂ (u ⊗ tW.eval)) ≪⊗≫
        whiskerLeftIso (assocInv u tW.eval (z₁ ⊗ z₂))
          (whiskerRightIso (hexSVar₁ u tW.eval (z₁ ⊗ z₂)).symm (assoc z₁ z₂ (u ⊗ tW.eval))) := by
  rw [mergeOverTop₂W, jon_mergeOverTop₂W_rebr_eq]
  ext
  dsimp only [jon_mergeOverTop₂Cell, Cell.eval, Word.eval, Obj.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm,
    Iso.refl, tlIso, whiskerLeftEquivUnit, PrelaxFunctor.map₂Iso, Functor.mapIso, PrelaxFunctor.mapFunctor, Iso.prod,
    tlWhisk, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso]
  bicategory

end MergeCellsOver

/-! ### C. The split bundle jump through the core of the strand jump -/

section SplitCoreOver

variable (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

set_option maxHeartbeats 1000000 in
/-- **The split bundle jump through the core**: `jumpOverCellSplit u t S` is the core `jumpOverStrandCore S u t` of the
strand jump (its unit constraint `tensorIdRight` moved behind `λ•'` by one interchange, `jumpOverCellR t u S =
trComp₂₃ (jumpOverCell u S) t`), the whiskered top jump `jumpOverCellL u t S`, the jump of the letter `a•_{u,t,Z}`
(`jumpOf`), the unit constraint `tensorIdLeft` and `hexSVar₁⁻¹` (mirror of `jumpUnderCellSplit_eq_core`). -/
theorem jon_jumpOverCellSplit_eq_core :
    jumpOverCellSplit u t S =
      jumpOverStrandCore S u t ≪≫
        whiskerRightIso (jumpOverCellL u t S)
          (assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ≪⊗≫
        whiskerRightIso (jumpOf (assocCounit u t (z₁ ⊗ z₂)) (assocInvNat (𝟙 u) (𝟙 t) S) (runitInvOfTensor u t).symm)
          ((𝟙 u ⊗ₘ braid t (z₁ ⊗ z₂)) ≫ assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ≪⊗≫
        whiskerLeftIso (runitInv (u ⊗ t))
          (whiskerRightIso (tensorIdLeft u t S) (assoc u t (z₁ ⊗ z₂) ≫ (𝟙 u ⊗ₘ braid t (z₁ ⊗ z₂)) ≫
            assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t)) ≪⊗≫
        whiskerLeftIso (runitInv (u ⊗ t)) (whiskerLeftIso (𝟙 (u ⊗ t) ⊗ₘ S) (hexSVar₁ u t (z₁ ⊗ z₂)).symm) := by
  rw [jumpOverCellSplit, ← trComp₂₃_jumpOverCell]
  ext
  simp only [jumpOverStrandCore, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.comp_id, whiskerLeft_comp]
  calc _ = (lunitInv (u ⊗ t) ◁ (tensorIdRight S u t).inv ≫ (lunitInvTensor' u t).hom ▷ (S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t))) ⊗≫
        ((lunitInv u ⊗ₘ 𝟙 t) ◁ (assocNat S (𝟙 u) (𝟙 t)).inv ⊗≫
        (trComp₂₃ (jumpOverCell u S) t).hom ▷ assoc (z₁ ⊗ z₂) u t ⊗≫
        (middleTwoUnitorRev u t).hom ▷ (((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ⊗≫
        (𝟙 u ⊗ₘ lunitInv t) ◁ ((assocInvNat (𝟙 u) S (𝟙 t)).inv ▷ ((braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t)) ⊗≫
        (jumpOverCellL u t S).hom ▷ (assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ⊗≫
        (jumpOf (assocCounit u t (z₁ ⊗ z₂)) (assocInvNat (𝟙 u) (𝟙 t) S) (runitInvOfTensor u t).symm).hom ▷
          ((𝟙 u ⊗ₘ braid t (z₁ ⊗ z₂)) ≫ assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ⊗≫
        runitInv (u ⊗ t) ◁ ((tensorIdLeft u t S).hom ▷ (assoc u t (z₁ ⊗ z₂) ≫ (𝟙 u ⊗ₘ braid t (z₁ ⊗ z₂)) ≫
          assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t)) ⊗≫
        runitInv (u ⊗ t) ◁ ((𝟙 (u ⊗ t) ⊗ₘ S) ◁ (hexSVar₁ u t (z₁ ⊗ z₂)).inv)) := by
        bicategory
    _ = ((lunitInvTensor' u t).hom ▷ (S ⊗ₘ 𝟙 (u ⊗ t)) ≫
          ((lunitInv u ⊗ₘ 𝟙 t) ≫ assoc (unitObj B) u t) ◁ (tensorIdRight S u t).inv) ⊗≫
        ((lunitInv u ⊗ₘ 𝟙 t) ◁ (assocNat S (𝟙 u) (𝟙 t)).inv ⊗≫
        (trComp₂₃ (jumpOverCell u S) t).hom ▷ assoc (z₁ ⊗ z₂) u t ⊗≫
        (middleTwoUnitorRev u t).hom ▷ (((𝟙 u ⊗ₘ S) ⊗ₘ 𝟙 t) ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ⊗≫
        (𝟙 u ⊗ₘ lunitInv t) ◁ ((assocInvNat (𝟙 u) S (𝟙 t)).inv ▷ ((braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t)) ⊗≫
        (jumpOverCellL u t S).hom ▷ (assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ⊗≫
        (jumpOf (assocCounit u t (z₁ ⊗ z₂)) (assocInvNat (𝟙 u) (𝟙 t) S) (runitInvOfTensor u t).symm).hom ▷
          ((𝟙 u ⊗ₘ braid t (z₁ ⊗ z₂)) ≫ assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t) ⊗≫
        runitInv (u ⊗ t) ◁ ((tensorIdLeft u t S).hom ▷ (assoc u t (z₁ ⊗ z₂) ≫ (𝟙 u ⊗ₘ braid t (z₁ ⊗ z₂)) ≫
          assocInv u (z₁ ⊗ z₂) t ≫ (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 t) ≫ assoc (z₁ ⊗ z₂) u t)) ⊗≫
        runitInv (u ⊗ t) ◁ ((𝟙 (u ⊗ t) ⊗ₘ S) ◁ (hexSVar₁ u t (z₁ ⊗ z₂)).inv)) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end SplitCoreOver


/-! ### D. The nested jump over two strands is the jump over the bundle -/

section NestedOverProof

variable (u : B) (tW : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

local notation "L₁" => (𝟙 u ⊗ₘ lunitInv tW.eval)
local notation "S₁" => (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 tW.eval))
local notation "A₁" => (𝟙 u ⊗ₘ assoc z₁ z₂ tW.eval)
local notation "Ai₁" => (𝟙 u ⊗ₘ assocInv z₁ z₂ tW.eval)
local notation "B₁" => (𝟙 u ⊗ₘ braid tW.eval (z₁ ⊗ z₂))
local notation "R₁" => (𝟙 u ⊗ₘ runitInv tW.eval)
local notation "T₁" => (𝟙 u ⊗ₘ (𝟙 tW.eval ⊗ₘ S))
local notation "Y₁" => ((𝟙 u ⊗ₘ 𝟙 tW.eval) ⊗ₘ S)
local notation "Sr" => (𝟙 u ⊗ₘ srcTop tW.eval S)
local notation "C₁" => (assocInv u (z₁ ⊗ z₂) tW.eval)
local notation "D₁" => (braid u (z₁ ⊗ z₂) ⊗ₘ 𝟙 tW.eval)
local notation "E₁" => (assoc (z₁ ⊗ z₂) u tW.eval)
local notation "A₂" => (assoc z₁ z₂ (u ⊗ tW.eval))
local notation "aZ" => (assoc u tW.eval (z₁ ⊗ z₂))
local notation "aiZ" => (assocInv u tW.eval (z₁ ⊗ z₂))
local notation "aiI" => (assocInv u tW.eval (unitObj B))
local notation "Rt" => (runitInv (u ⊗ tW.eval))
local notation "Tt" => (𝟙 (u ⊗ tW.eval) ⊗ₘ S)
local notation "bZ" => (braid (u ⊗ tW.eval) (z₁ ⊗ z₂))
local notation "Core" => (jumpOverStrandCore S u tW.eval)
local notation "JL" => (jumpOverCellL u tW.eval S)
local notation "tlc" => (tensorLeftComp u (runitInv tW.eval) (𝟙 tW.eval ⊗ₘ S))
local notation "tlcb" => (tensorLeftComp u (braid tW.eval (z₁ ⊗ z₂)) (assoc z₁ z₂ tW.eval))
local notation "ηu" => (whiskerLeftEquivUnit u (assocUnit z₁ z₂ tW.eval))
local notation "εZ" => (assocCounit u tW.eval (z₁ ⊗ z₂))
local notation "Hx" => (hexSVar₁ u tW.eval (z₁ ⊗ z₂))
local notation "rOT" => (runitInvOfTensor u tW.eval)
local notation "tIL" => (tensorIdLeft u tW.eval S)
local notation "aIN" => (assocInvNat (𝟙 u) (𝟙 tW.eval) S)

set_option maxHeartbeats 1000000 in
/-- The nested jump `nestedJumpOverTop` in normal form: the tensorators cancel, the inserted unit of `a_{z₁,z₂,t}` under
`u` cancels against the merge after three interchanges, leaving the core, the whiskered top jump, the regrouping tensorator,
the counit of `a_{u,t,Z}` and `hexSVar₁⁻¹` (mirror of `nestedJumpTop_hom_eq`; the top strand a word `tW`). -/
theorem jon_nestedJumpOverTopW_hom_eq :
    (nestedJumpOverTopW u tW S).hom =
      𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (tlc).hom ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
  rw [nestedJumpOverTopW, jumpOverStrand_eq_core, jon_tlComp₁₂_jumpOverTop, jon_mergeOverTop₂W_eq_cells]
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id,
    Category.id_comp, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  calc _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ ((L₁ ≫ S₁) ◁ ((ηu).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ≫ (JL).hom ▷ ((A₁ ≫ Ai₁) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        (R₁ ≫ T₁) ◁ ((tlcb).hom ▷ (Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ (tlc).hom ▷ ((𝟙 u ⊗ₘ crossTopOver z₁ z₂ tW.eval) ≫ Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        Sr ◁ ((tlcb).inv ▷ (Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (B₁ ◁ ((ηu).inv ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ ((JL).hom ▷ (𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ≫ (R₁ ≫ T₁ ≫ B₁) ◁ ((ηu).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        (R₁ ≫ T₁) ◁ ((tlcb).hom ▷ (Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ (tlc).hom ▷ ((𝟙 u ⊗ₘ crossTopOver z₁ z₂ tW.eval) ≫ Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        Sr ◁ ((tlcb).inv ▷ (Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (B₁ ◁ ((ηu).inv ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [whisker_exchange]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁ ≫ B₁) ◁ ((ηu).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        ((R₁ ≫ T₁) ◁ ((tlcb).hom ▷ (Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ≫ (tlc).hom ▷ ((𝟙 u ⊗ₘ crossTopOver z₁ z₂ tW.eval) ≫ Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        Sr ◁ ((tlcb).inv ▷ (Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (B₁ ◁ ((ηu).inv ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁ ≫ B₁) ◁ ((ηu).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        ((tlc).hom ▷ ((B₁ ≫ A₁) ≫ Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ≫ Sr ◁ ((tlcb).hom ▷ (Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        Sr ◁ ((tlcb).inv ▷ (Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (B₁ ◁ ((ηu).inv ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [whisker_exchange]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁ ≫ B₁) ◁ ((ηu).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        (tlc).hom ▷ ((B₁ ≫ A₁) ≫ Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (Sr ◁ (tlcb).hom ▷ (Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ≫ Sr ◁ (tlcb).inv ▷ (Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        Sr ◁ (B₁ ◁ ((ηu).inv ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁ ≫ B₁) ◁ ((ηu).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        (tlc).hom ▷ ((B₁ ≫ A₁) ≫ Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ (B₁ ≫ A₁) ≫ Ai₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        Sr ◁ (B₁ ◁ ((ηu).inv ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [whiskerLeft_hom_inv_whiskerRight]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        ((R₁ ≫ T₁) ◁ (B₁ ◁ ((ηu).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ≫ (tlc).hom ▷ (B₁ ≫ (A₁ ≫ Ai₁) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        Sr ◁ (B₁ ◁ ((ηu).inv ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        ((tlc).hom ▷ (B₁ ≫ 𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ≫ Sr ◁ (B₁ ◁ ((ηu).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂)))) ⊗≫
        Sr ◁ (B₁ ◁ ((ηu).inv ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [whisker_exchange]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (tlc).hom ▷ (B₁ ≫ 𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        ((Sr ≫ B₁) ◁ (ηu).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ≫ (Sr ≫ B₁) ◁ (ηu).inv ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (tlc).hom ▷ (B₁ ≫ 𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        𝟙 ((Sr ≫ B₁) ≫ 𝟙 (u ⊗ ((z₁ ⊗ z₂) ⊗ tW.eval)) ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [whiskerLeft_hom_inv_whiskerRight]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- The merged jump `mergedJumpOverTop` in normal form: the unit constraint, `runitInvOfTensor` and the naturality of `a•`
of the split jump cancel against those of `srcTopBlock₂` after three interchanges, and the regrouping tensorator moves in
front of the counit and of `hexSVar₁⁻¹` (mirror of `mergedJumpTop_hom_eq`; the top strand a word `tW`). -/
theorem jon_mergedJumpOverTopW_hom_eq :
    (mergedJumpOverTopW u tW S).hom =
      𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (tlc).hom ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
  rw [mergedJumpOverTopW, jumpOverTop, jumpOverCell_tensor, jon_jumpOverCellSplit_eq_core, srcTopBlock₂]
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Category.comp_id,
    Category.id_comp, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, Iso.hom_inv_id_assoc,
    jumpOf_hom, bicategoricalComp, tlComp₁₂, tlWhisk_refl, Iso.refl_inv]
  calc _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        R₁ ◁ ((aIN).hom ▷ ((aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂)) ⊗≫ (rOT).inv ▷ (Y₁ ≫ (aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂) ⊗≫
        Rt ◁ ((tIL).hom ▷ ((aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂) ≫ Tt ◁ ((Hx).inv ▷ A₂)) ⊗≫
        Rt ◁ ((tIL).inv ▷ (bZ ≫ A₂)) ⊗≫ (rOT).hom ▷ (Y₁ ≫ bZ ≫ A₂) ⊗≫ R₁ ◁ ((aIN).inv ▷ (bZ ≫ A₂)) ⊗≫
        (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        R₁ ◁ ((aIN).hom ▷ ((aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂)) ⊗≫ (rOT).inv ▷ (Y₁ ≫ (aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂) ⊗≫
        Rt ◁ (Y₁ ◁ ((Hx).inv ▷ A₂) ≫ (tIL).hom ▷ (bZ ≫ A₂)) ⊗≫
        Rt ◁ ((tIL).inv ▷ (bZ ≫ A₂)) ⊗≫ (rOT).hom ▷ (Y₁ ≫ bZ ≫ A₂) ⊗≫ R₁ ◁ ((aIN).inv ▷ (bZ ≫ A₂)) ⊗≫
        (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [whisker_exchange]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        R₁ ◁ ((aIN).hom ▷ ((aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂)) ⊗≫ (rOT).inv ▷ (Y₁ ≫ (aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂) ⊗≫ Rt ◁ (Y₁ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        Rt ◁ ((tIL).hom ▷ (bZ ≫ A₂) ≫ (tIL).inv ▷ (bZ ≫ A₂)) ⊗≫ (rOT).hom ▷ (Y₁ ≫ bZ ≫ A₂) ⊗≫
        R₁ ◁ ((aIN).inv ▷ (bZ ≫ A₂)) ⊗≫ (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        R₁ ◁ ((aIN).hom ▷ ((aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂)) ⊗≫ (rOT).inv ▷ (Y₁ ≫ (aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂) ⊗≫ Rt ◁ (Y₁ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        Rt ◁ 𝟙 (Y₁ ≫ bZ ≫ A₂) ⊗≫ (rOT).hom ▷ (Y₁ ≫ bZ ≫ A₂) ⊗≫
        R₁ ◁ ((aIN).inv ▷ (bZ ≫ A₂)) ⊗≫ (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [hom_inv_whiskerRight]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        R₁ ◁ ((aIN).hom ▷ ((aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂)) ⊗≫ ((rOT).inv ▷ (Y₁ ≫ (aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂) ≫ Rt ◁ (Y₁ ◁ ((Hx).inv ▷ A₂))) ⊗≫
        (rOT).hom ▷ (Y₁ ≫ bZ ≫ A₂) ⊗≫ R₁ ◁ ((aIN).inv ▷ (bZ ≫ A₂)) ⊗≫ (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        R₁ ◁ ((aIN).hom ▷ ((aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂)) ⊗≫ ((R₁ ≫ aiI) ◁ (Y₁ ◁ ((Hx).inv ▷ A₂)) ≫ (rOT).inv ▷ (Y₁ ≫ bZ ≫ A₂)) ⊗≫
        (rOT).hom ▷ (Y₁ ≫ bZ ≫ A₂) ⊗≫ R₁ ◁ ((aIN).inv ▷ (bZ ≫ A₂)) ⊗≫ (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫
        𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [← whisker_exchange]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        R₁ ◁ ((aIN).hom ▷ ((aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂)) ⊗≫ (R₁ ≫ aiI) ◁ (Y₁ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        ((rOT).inv ▷ (Y₁ ≫ bZ ≫ A₂) ≫ (rOT).hom ▷ (Y₁ ≫ bZ ≫ A₂)) ⊗≫ R₁ ◁ ((aIN).inv ▷ (bZ ≫ A₂)) ⊗≫
        (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        R₁ ◁ ((aIN).hom ▷ ((aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂)) ⊗≫ (R₁ ≫ aiI) ◁ (Y₁ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        𝟙 ((R₁ ≫ aiI) ≫ Y₁ ≫ bZ ≫ A₂) ⊗≫ R₁ ◁ ((aIN).inv ▷ (bZ ≫ A₂)) ⊗≫
        (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [inv_hom_whiskerRight]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        R₁ ◁ ((aIN).hom ▷ ((aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂) ≫ (aiI ≫ Y₁) ◁ ((Hx).inv ▷ A₂)) ⊗≫ R₁ ◁ ((aIN).inv ▷ (bZ ≫ A₂)) ⊗≫
        (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        R₁ ◁ ((T₁ ≫ aiZ) ◁ ((Hx).inv ▷ A₂) ≫ (aIN).hom ▷ (bZ ≫ A₂)) ⊗≫ R₁ ◁ ((aIN).inv ▷ (bZ ≫ A₂)) ⊗≫
        (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [← whisker_exchange]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ (R₁ ≫ T₁) ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        R₁ ◁ ((aIN).hom ▷ (bZ ≫ A₂) ≫ (aIN).inv ▷ (bZ ≫ A₂)) ⊗≫
        (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫ (R₁ ≫ T₁) ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫
        R₁ ◁ 𝟙 ((T₁ ≫ aiZ) ≫ bZ ≫ A₂) ⊗≫
        (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [hom_inv_whiskerRight]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        ((R₁ ≫ T₁) ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ≫ (tlc).hom ▷ (aiZ ≫ bZ ≫ A₂)) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫ (R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        ((tlc).hom ▷ (aiZ ≫ (aZ ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁) ≫ A₂) ≫ Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂))) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [whisker_exchange]
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        ((R₁ ≫ T₁) ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ≫ (tlc).hom ▷ ((aiZ ≫ aZ) ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂)) ⊗≫
        Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        bicategory
    _ = 𝟙 (srcIns (u ⊗ tW.eval) S) ⊗≫ (Core).hom ▷ A₂ ⊗≫ (JL).hom ▷ (C₁ ≫ D₁ ≫ E₁ ≫ A₂) ⊗≫
        ((tlc).hom ▷ (𝟙 (u ⊗ (tW.eval ⊗ (z₁ ⊗ z₂))) ≫ B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂) ≫ Sr ◁ ((εZ).inv ▷ (B₁ ≫ C₁ ≫ D₁ ≫ E₁ ≫ A₂))) ⊗≫
        Sr ◁ (aiZ ◁ ((Hx).inv ▷ A₂)) ⊗≫ 𝟙 (Sr ≫ crossBlockOver₂ z₁ z₂ u tW.eval) := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end NestedOverProof

end JonHelpers

/-- **The nested jump over two strands is the jump over the bundle** (the over-side mirror of `nestedJumpTop_eq`, for every
word `tW` on the top strand). -/
theorem nestedJumpOverTopW_eq (u : B) (tW : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    nestedJumpOverTopW u tW S = mergedJumpOverTopW u tW S := by
  ext
  rw [jon_nestedJumpOverTopW_hom_eq, jon_mergedJumpOverTopW_hom_eq]

/-- The nested jump at an atom top strand `t` (the shape of the walk's cells at the inner strands `(A, d*)`). -/
noncomputable def nestedJumpOverTop (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    srcIns (u ⊗ t) S ≅ (𝟙 u ⊗ₘ srcTop t S) ≫ crossBlockOver₂ z₁ z₂ u t :=
  jumpOverStrand u t S ≪≫ whiskerRightIso (tlComp₁₂ u (jumpOverTop t S)) (crossOver z₁ z₂ u t) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 u ⊗ₘ srcTop t S) (mergeOverTop₂ z₁ z₂ u t)

/-- The merged jump at an atom top strand. -/
noncomputable def mergedJumpOverTop (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    srcIns (u ⊗ t) S ≅ (𝟙 u ⊗ₘ srcTop t S) ≫ crossBlockOver₂ z₁ z₂ u t :=
  jumpOverTop (u ⊗ t) S ≪≫ whiskerRightIso (srcTopBlock₂ u t S).symm (crossTopOver z₁ z₂ (u ⊗ t)) ≪≫ α_ _ _ _

/-- The atom forms are the word forms at `.atom t` (by `rfl`). -/
theorem nestedJumpOverTop_eq_W (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    nestedJumpOverTop u t S = nestedJumpOverTopW u (.atom t) S := rfl

theorem mergedJumpOverTop_eq_W (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    mergedJumpOverTop u t S = mergedJumpOverTopW u (.atom t) S := rfl

/-- `nestedJumpOverTopW_eq` at an atom top strand. -/
theorem nestedJumpOverTop_eq (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    nestedJumpOverTop u t S = mergedJumpOverTop u t S :=
  nestedJumpOverTopW_eq u (.atom t) S

/-- The nested jump at a bundle top strand `t ⊗ r` (the shape of the walk's cells at the outer strand `d*` over `A ⊗ d*`). -/
noncomputable def nestedJumpOverTopT (u t r : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    srcIns (u ⊗ (t ⊗ r)) S ≅ (𝟙 u ⊗ₘ srcTop (t ⊗ r) S) ≫ crossBlockOver₂ z₁ z₂ u (t ⊗ r) :=
  jumpOverStrand u (t ⊗ r) S ≪≫ whiskerRightIso (tlComp₁₂ u (jumpOverTop (t ⊗ r) S)) (crossOver z₁ z₂ u (t ⊗ r)) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 u ⊗ₘ srcTop (t ⊗ r) S) (mergeOverTop₂T z₁ z₂ u t r)

/-- The merged jump at a bundle top strand. -/
noncomputable def mergedJumpOverTopT (u t r : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    srcIns (u ⊗ (t ⊗ r)) S ≅ (𝟙 u ⊗ₘ srcTop (t ⊗ r) S) ≫ crossBlockOver₂ z₁ z₂ u (t ⊗ r) :=
  jumpOverTop (u ⊗ (t ⊗ r)) S ≪≫
    whiskerRightIso (srcTopBlock₂ u (t ⊗ r) S).symm (crossTopOver z₁ z₂ (u ⊗ (t ⊗ r))) ≪≫ α_ _ _ _

/-- The bundle forms are the word forms at `(.atom t).tensor (.atom r)` (by `rfl`). -/
theorem nestedJumpOverTopT_eq_W (u t r : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    nestedJumpOverTopT u t r S = nestedJumpOverTopW u ((Obj.atom t).tensor (.atom r)) S := rfl

theorem mergedJumpOverTopT_eq_W (u t r : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    mergedJumpOverTopT u t r S = mergedJumpOverTopW u ((Obj.atom t).tensor (.atom r)) S := rfl

/-- `nestedJumpOverTopW_eq` at a bundle top strand. -/
theorem nestedJumpOverTopT_eq (u t r : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    nestedJumpOverTopT u t r S = mergedJumpOverTopT u t r S :=
  nestedJumpOverTopW_eq u ((Obj.atom t).tensor (.atom r)) S

end BraidedMonoidalBicategory
end Cattrace
