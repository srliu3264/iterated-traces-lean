import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop

/-! # The unit-rest coherence of the regrouping (part `SlotUnitForms.UnitCarry`, v4: the three letters and (U) itself)

a0426's (U) `srcBottomPast_runitInv` (side-A block 25, `g1eABlk25x1`): the carry of a source past the right insertion
`R•_r`, letter by letter, then assembled. Namespace `Cattrace.MonoidalBicategory`, `[MonoidalBicategory B]`.

* v1, the `(S ⊗ U)`-letter: the modification laws of Stay's `ρ•` (`runitInvTensor X Y : U_X ⊗ R•_Y ≅ R•_{X⊗Y} ⊙ a_{X,Y,I}`)
  in the strand `X` — `tensorLeftComp_whiskerNatLeft_isModif`, `runitAssoc_block_isModif`, `runitInvTensor_block_isModif` —
  and (S-id) `blockInterchange_runitInv_eq` (`blockInterchange_runitInv_whiskerNatLeft`).
* v2, towards the `a`-letter: `rhoComp` (the `ρ`-cocycle) and `unit_XYZI_isModif` (the unit axiom `unit_XYZI` read as
  "`ρ` is a modification along the associator"); the clean-typed unit and counit `runitCounitC`, `runitUnitC`, the whiskered
  units `runitUnitW`, `runitUnitW₂`; `runitAssoc_eq_varTgtLast`, `runitInvTensor_eq_mate` (Stay's `ρ`-cell and `ρ•` are the
  (V4), (V4)+(V1) mates of `rightTwoUnitor`); the squares `κ` as modifications: `unitSwapIso_symm_isModif`,
  `slotKappa_id_isModif`, `slotKappa_symm_isModif`, `slotKappa_symm_comp_isModif`; and `runitUnitW_assoc_isModif` (the unit of
  `R_Z ⊣ R•_Z` is a modification along `a_{X,Y,−}`).
* v3, the `a`-letter (a-id): mates under a pseudofunctor `map₂_leftUnitor_inv`, `map₂Iso_varTgtLast`,
  `map₂Iso_varSrcFirst`, `map₂Iso_mate`, at `X ⊗ −`: `tensorLeft_map₂Iso`, `tensorLeftIso₁₂_eq_tlWhisk`, `tlWhisk_mate`;
  the whiskered counit `runitCounitW` with `runitUnitW₂_eq`, `runitUnitW_hom_eq`, `runitCounitW_hom_eq` and the triangle
  identity `runitUnitW_triangle` (Mathlib's `mapAdjunction`); mates compose: `varTgtLast_trans_whiskerLeft`,
  `varSrcFirst_whiskerLeft_comp`; the `ρ•`-cocycle `srcNestRunitInv` (a0426's definition, verbatim) and
  `srcNestRunitInv_symm_eq_mate` (it is the mate of `rhoComp`); `runitInvTensor_assoc_isModif` and its iso form
  `slotKappa_runitInv_eq`: `κ` at `R•_Z` is `ρ•`, the inverse pentagonator, the inverse naturality of `R•` at `a` and the
  `ρ•`-cocycle (the unit axiom `unit_XYZI` mated along both `R`-edges).
* v4, the glue and (U): `whiskerLeftIso_whiskerRightIso_exchange`, `compNat_cancel_mid` (a `ρ•`-pair ending one letter and
  beginning the next cancels in `compNat`); `srcBottomPast_runitInv_core_aux` (the core, generic over a bicategory: the three
  letter squares pasted equal the regroup and the inverse `R•`-square at the composite letter; four interchanges, the counit
  modification axiom of `a`, the tensorator cancellations, `bicategory` between) and its instance
  `srcBottomPast_runitInv_core`; **`srcBottomPast_runitInv_of S r h`**: (U) given its `L•`-letter `h` (the statement of
  `UnitLoop.lunitInvNaturality_runitInv_eq`), standard axioms; **`srcBottomPast_runitInv S r`**: (U), a0426's statement
  verbatim, from `srcBottomPast_runitInv_of` and `lunitInvNaturality_runitInv_eq` (`sorry` in `UnitLoop`, DAG node
  `lem_lunit_inv_naturality_runit_inv`; the only `sorryAx` this module carries, and only there).

Lean lesson (v3): `rw`/`simp` cannot follow `tensorLeft_mapComp_eq`, `tensorLeft_mapId` into mixed terms — the hom-category
of `(tensorLeft X).obj Y` is only defeq, not syntactically equal, to that of `X ⊗ Y`, so after such a rewrite the next
rewrite fails to unify the implicit arguments. Finish with `exact`, `rfl` or `congrArg` (as `tlWhisk_mate`,
`runitUnitW_hom_eq` do), never with another `rw`/`simp` on the mixed term. Likewise `set` does not abstract the 1-cells
`runitInv r`, `assoc …` of an expanded goal (their heads differ from the displayed abbreviations): the core is therefore a
generic lemma over variables, instantiated by `exact` (v4). -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `tensorLeftComp W s₁ s₂` is natural in the whiskering strand: along `G : W ⟶ W'` its instances satisfy the
modification axiom from `compNat (whiskerNatLeft G m₁) (whiskerNatLeft G m₂)` to `whiskerNatLeft G (compNat m₁ m₂)`
(the mirror of `tensorRightComp_whiskerNatRight_isModif`; `IsModif.mapComp` of `⊗` at the squares in `B × B`). -/
theorem tensorLeftComp_whiskerNatLeft_isModif {P Q R S T U : B} {x : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S}
    {s₁ : P ⟶ T} {c : T ⟶ R} {s₂ : T ⟶ U} {b : U ⟶ S} (m₁ : x ≫ s₁' ≅ s₁ ≫ c) (m₂ : c ≫ s₂' ≅ s₂ ≫ b)
    {W W' : B} (G : W ⟶ W') :
    IsModif (compNat (whiskerNatLeft G m₁) (whiskerNatLeft G m₂)) (whiskerNatLeft G (compNat m₁ m₂))
      (tensorLeftComp W' s₁' s₂').hom (tensorLeftComp W s₁ s₂).hom := by
  have h := (IsModif.mapComp (tensorFun B)
    (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) m₁ : (G ×ₘ x) ≫ (𝟙 W' ×ₘ s₁') ≅ (𝟙 W ×ₘ s₁) ≫ (G ×ₘ c))
    (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) m₂ : (G ×ₘ c) ≫ (𝟙 W' ×ₘ s₂') ≅ (𝟙 W ×ₘ s₂) ≫ (G ×ₘ b))).symm
  have h2 : IsModif (x := G ×ₘ x) (s := (𝟙 W' ×ₘ s₁') ≫ (𝟙 W' ×ₘ s₂')) (s' := 𝟙 W' ×ₘ (s₁' ≫ s₂'))
      (t := (𝟙 W ×ₘ s₁) ≫ (𝟙 W ×ₘ s₂)) (t' := 𝟙 W ×ₘ (s₁ ≫ s₂)) (y := G ×ₘ b)
      (compNat (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) m₁ : (G ×ₘ x) ≫ (𝟙 W' ×ₘ s₁') ≅ (𝟙 W ×ₘ s₁) ≫ (G ×ₘ c))
        (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) m₂ : (G ×ₘ c) ≫ (𝟙 W' ×ₘ s₂') ≅ (𝟙 W ×ₘ s₂) ≫ (G ×ₘ b)))
      (Iso.prod (ρ_ G ≪≫ (λ_ G).symm) (compNat m₁ m₂))
      ((λ_ (𝟙 W')).hom ×ₘ 𝟙 (s₁' ≫ s₂')) ((λ_ (𝟙 W)).hom ×ₘ 𝟙 (s₁ ≫ s₂)) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    · exact (IsModif.leftUnitor (ρ_ G ≪≫ (λ_ G).symm)).eq
    · exact (IsModif.id (compNat m₁ m₂)).eq
  exact h.comp (IsModif.map₂ (tensorFun B) h2)

/-- **Stay's `ρ`-cell `runitAssoc X Y : R_{X⊗Y} ⊙ (U_X ⊗ R•_Y) ≅ a_{X,Y,I}` is natural in the strand `X`**: along
`f : X ⟶ X'` its instances satisfy the modification axiom from the pasting of the square of `R` at `f ⊗ U_Y` with the
square of `U_X ⊗ R•_Y` to the square of `a` at `(f, U_Y, U_I)` (the modification axiom of `ρ` `rightTwoUnitor_isModif`,
the tensorator `tensorLeftComp_whiskerNatLeft_isModif`, the unit of `R` and the unit constraint; the mirror of
`lunitAssocInv_block_isModif`). -/
theorem runitAssoc_block_isModif {X X' : B} (f : X ⟶ X') (Y : B) :
    IsModif (compNat (runitNat (f ⊗ₘ 𝟙 Y)) (whiskerNatLeft f (runitInvNaturality (𝟙 Y))))
      (assocNat f (𝟙 Y) (𝟙 (unitObj B))) (Swallowtail.runitAssoc X' Y).hom (Swallowtail.runitAssoc X Y).hom := by
  have h1 := rightTwoUnitor_isModif f (𝟙 Y)
  unfold rightTwoUnitorSrcNat rightTwoUnitorTgtNat at h1
  have h3 := tensorLeftComp_whiskerNatLeft_isModif (runitNat (𝟙 Y)) (runitInvNaturality (𝟙 Y)) f
  have h4 := IsModif.map₂ (tensorFun B)
    ((IsModif.id (ρ_ f ≪≫ (λ_ f).symm)).prod (runitUnit_isModif (𝟙 Y)).symm)
  have h5 := IsModif.mapId (tensorFun B) (f ×ₘ (𝟙 Y ⊗ₘ 𝟙 (unitObj B)))
  rw [idNat_prod] at h5
  unfold Swallowtail.runitAssoc
  exact (h1.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp
    ((h3.whiskerLeft _).comp
    ((h4.whiskerLeft _).comp
    ((h5.whiskerLeft _).comp (IsModif.rightUnitor (assocNat f (𝟙 Y) (𝟙 (unitObj B))))))))

/-- **`runitInvTensor` is natural in the strand `X`**: along `f : X ⟶ X'`, `runitInvTensor X Y : U_X ⊗ R•_Y ≅
R•_{X⊗Y} ⊙ a_{X,Y,I}` satisfies the modification axiom from the square of `U_X ⊗ R•_Y` at `f ⊗ U_Y`
(`whiskerNatLeft f (runitInvNaturality (𝟙 Y))`) to `compNat (runitInvNaturality (f ⊗ₘ 𝟙 Y)) (assocNat f (𝟙 Y) (𝟙 I))`
(the counit of `R` and `runitAssoc_block_isModif`; the mirror of `lunitInvTensor_block_isModif`). -/
theorem runitInvTensor_block_isModif {X X' : B} (f : X ⟶ X') (Y : B) :
    IsModif (whiskerNatLeft f (runitInvNaturality (𝟙 Y)))
      (compNat (runitInvNaturality (f ⊗ₘ 𝟙 Y)) (assocNat f (𝟙 Y) (𝟙 (unitObj B))))
      (runitInvTensor X' Y).hom (runitInvTensor X Y).hom := by
  unfold runitInvTensor
  exact (IsModif.leftUnitor_inv _).comp (((runitCounit_isModif (f ⊗ₘ 𝟙 Y)).symm.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((runitAssoc_block_isModif f Y).whiskerLeft _)))

/-- `blockInterchange S R•_r` is the square of `U ⊗ R•_r` at `S ⊗ U_r` read backwards, the unit constraint
`tensorIdRight` on the carried event. -/
theorem blockInterchange_runitInv_whiskerNatLeft {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    blockInterchange S (runitInv r) =
      whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv r) (tensorIdRight S r (unitObj B)).symm ≪≫
        (whiskerNatLeft S (runitInvNaturality (𝟙 r))).symm := by
  rw [runitInvNaturality_id_unit, blockInterchange_eq_postNat, whiskerNatLeft_eq_postNat, postNat_symm']
  ext
  simp only [postNat_hom, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.prod_hom, Iso.prod_inv, Iso.symm_inv,
    Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, tensorIdRight, unitSwapIso, tensorIdIso, Iso.refl_inv,
    whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc]
  have key : (𝟙 (unitObj B) ⊗ₘ runitInv r) ◁ (tensorFun B).map₂ (𝟙 S ×ₘ ((tensorFun B).mapId (r, unitObj B)).inv) ≫
      ((tensorFun B).mapComp (𝟙 (unitObj B) ×ₘ runitInv r) (S ×ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B)))).inv =
      ((tensorFun B).mapComp (𝟙 (unitObj B) ×ₘ runitInv r) (S ×ₘ 𝟙 (r ⊗ unitObj B))).inv ≫
        (tensorFun B).map₂ ((𝟙 (unitObj B) ×ₘ runitInv r) ◁ (𝟙 S ×ₘ ((tensorFun B).mapId (r, unitObj B)).inv)) := by
    rw [Pseudofunctor.map₂_whisker_left]
    simp
  rw [reassoc_of% key, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- **The `(S ⊗ U)`-letter identity of (U)**: `blockInterchange S R•_r` (the right insertion `R•_r` carried past the
source `S ⊗ U_r`) is the two `ρ•` cells `runitInvTensor I r`, `runitInvTensor (z₁⊗z₂) r` around the naturality of `R•`
at `S ⊗ U_r` and of `a` at `(S, U_r, U_I)`, with the unit constraint `tensorIdRight` on the carried event
(`runitInvTensor_block_isModif S r`, the modification axiom of Stay's `ρ` mated). -/
theorem blockInterchange_runitInv_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    blockInterchange S (runitInv r) =
      whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv r) (tensorIdRight S r (unitObj B)).symm ≪≫
        whiskerRightIso (runitInvTensor (unitObj B) r) (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ≪≫
        (compNat (runitInvNaturality (S ⊗ₘ 𝟙 r)) (assocNat S (𝟙 r) (𝟙 (unitObj B)))).symm ≪≫
        whiskerLeftIso (S ⊗ₘ 𝟙 r) (runitInvTensor (z₁ ⊗ z₂) r).symm := by
  rw [blockInterchange_runitInv_whiskerNatLeft]
  congr 1
  have h := (runitInvTensor_block_isModif S r).eq
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← cancel_mono ((S ⊗ₘ 𝟙 r) ◁ (runitInvTensor (z₁ ⊗ z₂) r).hom)]
  simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
    Category.comp_id]
  rw [← cancel_mono (compNat (runitInvNaturality (S ⊗ₘ 𝟙 r)) (assocNat S (𝟙 r) (𝟙 (unitObj B)))).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h]
  simp

/-! ### v2: the `a`-letter — the unit equation U4 read as "ρ is a modification along the associator", mated to ρ• -/

/-- The composite 2-unitor at `X ⊗ (Y ⊗ Z)`: `R_{X(YZ)} ≅ Φ_I ⊙ (U_X ⊗ (U_Y ⊗ R_Z))` (`ρ_{X,Y⊗Z}`, then `U_X ⊗ ρ_{Y,Z}`), the
left-hand side of Stay's unit equation `unit_XYZI` before the pentagonator. -/
def rhoComp (X Y Z : B) :
    runit (X ⊗ (Y ⊗ Z)) ≅ srcNest X Y Z (unitObj B) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) :=
  rightTwoUnitor X (Y ⊗ Z) ≪≫
    whiskerLeftIso (assoc X (Y ⊗ Z) (unitObj B)) (tensorLeftIso₁₂ X (rightTwoUnitor Y Z)) ≪≫ (α_ _ _ _).symm

/-- **Stay's unit equation U4 (`unit_XYZI`) as a modification axiom**: along the associator `a_{X,Y,Z}`, the 2-unitor
`ρ_{X⊗Y,Z}` (at `(X ⊗ Y) ⊗ Z`) and the composite 2-unitor `rhoComp X Y Z` (at `X ⊗ (Y ⊗ Z)`) are a modification from
the naturality square of `R` at `a` to the pasting of the pentagonator (the square of the re-nesting letters) with the
square `κ` of `a_{X,Y,−}` at `R_Z` read backwards. -/
theorem unit_XYZI_isModif (X Y Z : B) :
    IsModif (runitNat (assoc X Y Z))
      (compNat (pentagonator X Y Z (unitObj B)) (slotKappa X Y (runit Z)).symm)
      (rhoComp X Y Z).hom (rightTwoUnitor (X ⊗ Y) Z).hom := by
  have h := MonoidalBicategory.unit_XYZI X Y Z
  simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Category.id_comp, Category.comp_id, Bicategory.id_whiskerRight] at h
  simp only [Bicategory.whiskerLeft_comp] at h
  unfold IsModif rhoComp
  simp only [compNat_hom, slotKappa, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_inv, Category.assoc, Bicategory.whiskerLeft_comp]
  rw [reassoc_of% h]
  simp only [← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- The counit `R•_X ⊙ R_X ≅ U_X` of the right unitor's adjoint equivalence, with its type written on `X`. -/
def runitCounitC (X : B) : runitInv X ≫ runit X ≅ 𝟙 X := Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) X

/-- The unit `U_{Y⊗I} ≅ R_Y ⊙ R•_Y` of the right unitor's adjoint equivalence, with its type written on `Y ⊗ I`. -/
def runitUnitC (Y : B) : 𝟙 (Y ⊗ unitObj B) ≅ runit Y ≫ runitInv Y := Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) Y

/-- The unit of the whiskered equivalence `U_X ⊗ R_Y ⊣ U_X ⊗ R•_Y`, written on `X ⊗ (Y ⊗ I)` (the inverse of the
tensorator, the unit of `R` at `Y`, and the unit constraint, as `Swallowtail.runitAssoc` uses them). -/
def runitUnitW (X Y : B) : 𝟙 (X ⊗ (Y ⊗ unitObj B)) ≅ (𝟙 X ⊗ₘ runit Y) ≫ (𝟙 X ⊗ₘ runitInv Y) :=
  (tensorLeftComp X (runit Y) (runitInv Y) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (runitUnitC Y).symm :
      (𝟙 X ×ₘ (runit Y ≫ runitInv Y)) ≅ (𝟙 X ×ₘ 𝟙 (Y ⊗ unitObj B))) ≪≫
    tensorIdIso X (Y ⊗ unitObj B)).symm

/-- Stay's `ρ`-cell `runitAssoc X Y : R_{X⊗Y} ⊙ (U_X ⊗ R•_Y) ≅ a_{X,Y,I}` is the mate (V4) of `ρ_{X,Y}` along the
whiskered unit `runitUnitW X Y`. -/
theorem runitAssoc_eq_varTgtLast (X Y : B) :
    Swallowtail.runitAssoc X Y = varTgtLast (runitUnitW X Y) (rightTwoUnitor X Y) := by
  ext
  simp [Swallowtail.runitAssoc, varTgtLast, runitUnitW, runitUnitC, tensorIdIso]
  rfl

/-- `ρ• = runitInvTensor X Y` is the mate of `ρ_{X,Y}` along both its `R`-edges: (V4) along the whiskered unit
`runitUnitW X Y`, then (V1) along the counit `runitCounitC (X ⊗ Y)`. -/
theorem runitInvTensor_eq_mate (X Y : B) :
    runitInvTensor X Y =
      varSrcFirst (runitCounitC (X ⊗ Y)) (varTgtLast (runitUnitW X Y) (rightTwoUnitor X Y)) := by
  rw [← runitAssoc_eq_varTgtLast]
  rfl


/-- The unit of the whiskered equivalence `U_X ⊗ (U_Y ⊗ R_Z) ⊣ U_X ⊗ (U_Y ⊗ R•_Z)`, written on `X ⊗ (Y ⊗ (Z ⊗ I))`:
`runitUnitW Y Z` under `U_X ⊗ −`. -/
def runitUnitW₂ (X Y Z : B) :
    𝟙 (X ⊗ (Y ⊗ (Z ⊗ unitObj B))) ≅ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runit Z)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ runitInv Z)) :=
  (tensorLeftComp X (𝟙 Y ⊗ₘ runit Z) (𝟙 Y ⊗ₘ runitInv Z) ≪≫ tlWhisk X (runitUnitW Y Z).symm ≪≫
    tensorIdIso X (Y ⊗ (Z ⊗ unitObj B))).symm

omit [MonoidalBicategory B] in
/-- A unit swap read backwards is a modification from the identity square of `g`, with the inverted unit constraints
`ι'`, `ι` as its 2-cells. -/
theorem unitSwapIso_symm_isModif {X X' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X')
    (g : X ⟶ X') : IsModif (idNat g) (unitSwapIso ι ι' g).symm ι'.inv ι.inv := by
  unfold IsModif
  simp only [unitSwapIso, idNat_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_inv_hom_assoc]

/-- `κ` at the identity event, as a modification from the identity square of `a_{X,Y,R}`: its 2-cells are the inverted
unit constraints `U_X ⊗ (U_Y ⊗ U_R) ≅ U` and `U_{X⊗Y} ⊗ U_R ≅ U` (`slotKappa_id`). -/
theorem slotKappa_id_isModif (X Y R : B) :
    IsModif (idNat (assoc X Y R)) (slotKappa X Y (𝟙 R)).symm
      (tlWhisk X (tensorIdIso Y R) ≪≫ tensorIdIso X (Y ⊗ R)).inv (tensorIdIso (X ⊗ Y) R).inv := by
  rw [slotKappa_id]
  exact unitSwapIso_symm_isModif _ _ _

/-- `κ` is natural in its event: for `η : G ⟶ G'`, the 2-cells `U_X ⊗ (U_Y ⊗ η)` and `U_{X⊗Y} ⊗ η` satisfy the
modification axiom from `κ_G⁻¹` to `κ_{G'}⁻¹` (`tensorIdLeft_inv_natural`, `assocNat_natural₃`). -/
theorem slotKappa_symm_isModif (X Y : B) {R R' : B} {G G' : R ⟶ R'} (η : G ⟶ G') :
    IsModif (slotKappa X Y G).symm (slotKappa X Y G').symm
      ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η)))
      ((tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ η)) := by
  unfold IsModif
  simp only [Iso.symm_hom]
  rw [Iso.comp_inv_eq, Category.assoc, eq_comm, Iso.inv_comp_eq]
  simp only [slotKappa, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, tensorIdLeft_inv_natural, comp_whiskerRight_assoc, assocNat_natural₃]

/-- `κ` at a composite event, as a modification: the inverted tensorators `tlComp₂₁ X (tensorLeftComp Y G₁ G₂)` and
`tensorLeftComp (X ⊗ Y) G₁ G₂` satisfy the axiom from `κ_{G₁ ≫ G₂}⁻¹` to the pasting `κ_{G₁}⁻¹ ; κ_{G₂}⁻¹`
(`slotKappa_comp`). -/
theorem slotKappa_symm_comp_isModif (X Y : B) {R R' R'' : B} (G₁ : R ⟶ R') (G₂ : R' ⟶ R'') :
    IsModif (slotKappa X Y (G₁ ≫ G₂)).symm (compNat (slotKappa X Y G₁).symm (slotKappa X Y G₂).symm)
      (tlComp₂₁ X (tensorLeftComp Y G₁ G₂)).inv (tensorLeftComp (X ⊗ Y) G₁ G₂).inv := by
  unfold IsModif
  rw [slotKappa_comp]
  simp only [compNat_hom, squarePaste, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, hom_inv_whiskerRight, Category.comp_id]

/-- **The unit of `R_Z ⊣ R•_Z` is a modification along the associator**: the whiskered units `runitUnitW (X ⊗ Y) Z`,
`runitUnitW₂ X Y Z` satisfy the modification axiom from the identity square of `a_{X,Y,Z⊗I}` to the pasting of the
squares `κ⁻¹` of `a_{X,Y,−}` at `R_Z` and at `R•_Z` (the three steps of the units: the unit constraints
`slotKappa_id_isModif`, the unit of `R_Z` through `slotKappa_symm_isModif`, the tensorators
`slotKappa_symm_comp_isModif`). -/
theorem runitUnitW_assoc_isModif (X Y Z : B) :
    IsModif (idNat (assoc X Y (Z ⊗ unitObj B)))
      (compNat (slotKappa X Y (runit Z)).symm (slotKappa X Y (runitInv Z)).symm)
      (runitUnitW₂ X Y Z).hom (runitUnitW (X ⊗ Y) Z).hom := by
  have h := (slotKappa_id_isModif X Y (Z ⊗ unitObj B)).comp
    ((slotKappa_symm_isModif X Y (runitUnitC Z).hom).comp
      (slotKappa_symm_comp_isModif X Y (runit Z) (runitInv Z)))
  convert h using 2
  · simp only [runitUnitW₂, runitUnitW, tlComp₂₁, tlWhisk, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Iso.symm_symm_eq,
      PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc, ← PrelaxFunctor.map₂_comp_assoc]
    congr 3
    exact Prod.ext (by simp) rfl
  · simp only [runitUnitW, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.refl_inv, Category.assoc]

section Mates

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (H : C ⥤ᵖ D)

/-- `H` on the inverse left unitor, through its constraints (the inverse of `map₂_left_unitor`). -/
theorem map₂_leftUnitor_inv {a b : C} (f : a ⟶ b) :
    H.map₂ (λ_ f).inv = (λ_ (H.map f)).inv ≫ (H.mapId a).inv ▷ H.map f ≫ (H.mapComp (𝟙 a) f).inv := by
  rw [← cancel_mono (H.map₂ (λ_ f).hom), ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id,
    Pseudofunctor.map₂_left_unitor]
  simp

/-- A pseudofunctor carries a (V4) mate to the (V4) mate of the images: for `η : 𝟙 X ≅ e ≫ e'` and `θ : F ≅ G' ≫ e`,
`H (varTgtLast η θ)` read on `H F ≫ H e'` through the composition constraint is `varTgtLast` of `H η` (through the unit
and composition constraints) and of `H θ` (through the composition constraint). -/
theorem map₂Iso_varTgtLast {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (η : 𝟙 X ≅ e ≫ e') {F : W ⟶ Y} {G' : W ⟶ X}
    (θ : F ≅ G' ≫ e) :
    (H.mapComp F e').symm ≪≫ H.map₂Iso (varTgtLast η θ) =
      varTgtLast ((H.mapId X).symm ≪≫ H.map₂Iso η ≪≫ H.mapComp e e') (H.map₂Iso θ ≪≫ H.mapComp G' e) := by
  ext
  simp only [varTgtLast, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_right_unitor, Iso.inv_hom_id_assoc, comp_whiskerRight,
    whiskerLeft_comp]

/-- A pseudofunctor carries a (V1) mate to the (V1) mate of the images: for `ε : e' ≫ e ≅ 𝟙 Y` and `θ : e ≫ F' ≅ G`,
`H (varSrcFirst ε θ)` read into `H e' ≫ H G` through the composition constraint is `varSrcFirst` of `H ε` and of `H θ`
(through the constraints). -/
theorem map₂Iso_varSrcFirst {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F' : Y ⟶ W} {G : X ⟶ W}
    (θ : e ≫ F' ≅ G) :
    H.map₂Iso (varSrcFirst ε θ) ≪≫ H.mapComp e' G =
      varSrcFirst ((H.mapComp e' e).symm ≪≫ H.map₂Iso ε ≪≫ H.mapId Y) ((H.mapComp e F').symm ≪≫ H.map₂Iso θ) := by
  ext
  simp only [varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc,
    PrelaxFunctor.map₂_comp, map₂_leftUnitor_inv, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_whisker_left, Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp, Iso.inv_hom_id,
    Category.comp_id]

/-- A pseudofunctor carries the mate `varSrcFirst ε (varTgtLast η θ) : e₂' ≅ e' ≫ G` of `θ : e ≅ G ≫ e₂` to the mate of
the images (`map₂Iso_varSrcFirst`, `map₂Iso_varTgtLast`). -/
theorem map₂Iso_mate {X Y X₂ : C} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {e₂ : X₂ ⟶ Y} {e₂' : Y ⟶ X₂}
    (η : 𝟙 X₂ ≅ e₂ ≫ e₂') {G : X ⟶ X₂} (θ : e ≅ G ≫ e₂) :
    H.map₂Iso (varSrcFirst ε (varTgtLast η θ)) ≪≫ H.mapComp e' G =
      varSrcFirst ((H.mapComp e' e).symm ≪≫ H.map₂Iso ε ≪≫ H.mapId Y)
        (varTgtLast ((H.mapId X₂).symm ≪≫ H.map₂Iso η ≪≫ H.mapComp e₂ e₂') (H.map₂Iso θ ≪≫ H.mapComp G e₂)) := by
  rw [map₂Iso_varSrcFirst, map₂Iso_varTgtLast]

end Mates

/-- `(tensorLeft X).map₂Iso` is `tlWhisk X`. -/
theorem tensorLeft_map₂Iso (X : B) {Y Y' : B} {f g : Y ⟶ Y'} (θ : f ≅ g) : (tensorLeft X).map₂Iso θ = tlWhisk X θ :=
  Iso.ext rfl

/-- `tensorLeftIso₁₂ X e` is `tlWhisk X e` followed by the inverse tensorator. -/
theorem tensorLeftIso₁₂_eq_tlWhisk (X : B) {Y W U : B} {s : Y ⟶ W} {t₁ : Y ⟶ U} {t₂ : U ⟶ W} (e : s ≅ t₁ ≫ t₂) :
    tensorLeftIso₁₂ X e = tlWhisk X e ≪≫ (tensorLeftComp X t₁ t₂).symm :=
  rfl

/-- **`X ⊗ −` carries mates to mates**, written with the tensorator `tensorLeftComp`, `tlWhisk` and the unit constraint
`tensorIdIso` (`map₂Iso_mate` at `tensorLeft X`, through `tensorLeft_mapComp_eq`, `tensorLeft_mapId`,
`tensorLeft_map₂Iso`). -/
theorem tlWhisk_mate (X : B) {P Q P₂ : B} {e : P ⟶ Q} {e' : Q ⟶ P} (ε : e' ≫ e ≅ 𝟙 Q) {e₂ : P₂ ⟶ Q} {e₂' : Q ⟶ P₂}
    (η : 𝟙 P₂ ≅ e₂ ≫ e₂') {G : P ⟶ P₂} (θ : e ≅ G ≫ e₂) :
    varSrcFirst (tensorLeftComp X e' e ≪≫ tlWhisk X ε ≪≫ tensorIdIso X Q)
      (varTgtLast ((tensorIdIso X P₂).symm ≪≫ tlWhisk X η ≪≫ (tensorLeftComp X e₂ e₂').symm)
        (tlWhisk X θ ≪≫ (tensorLeftComp X G e₂).symm)) =
      tlWhisk X (varSrcFirst ε (varTgtLast η θ)) ≪≫ (tensorLeftComp X e' G).symm := by
  have h := map₂Iso_mate (tensorLeft X) ε η θ
  simp only [tensorLeft_mapComp_eq, tensorLeft_mapId, tensorLeft_map₂Iso] at h
  exact h.symm

/-- The counit of the whiskered equivalence `U_X ⊗ R_Y ⊣ U_X ⊗ R•_Y`: the tensorator, the counit of `R` at `Y` and the unit
constraint. -/
def runitCounitW (X Y : B) : (𝟙 X ⊗ₘ runitInv Y) ≫ (𝟙 X ⊗ₘ runit Y) ≅ 𝟙 (X ⊗ Y) :=
  tensorLeftComp X (runitInv Y) (runit Y) ≪≫ tlWhisk X (runitCounitC Y) ≪≫ tensorIdIso X Y

/-- `runitUnitW₂ X Y Z` in the shape of a carried unit: unit constraint, `tlWhisk X` of `runitUnitW Y Z`, inverse tensorator. -/
theorem runitUnitW₂_eq (X Y Z : B) :
    runitUnitW₂ X Y Z =
      (tensorIdIso X (Y ⊗ (Z ⊗ unitObj B))).symm ≪≫ tlWhisk X (runitUnitW Y Z) ≪≫
        (tensorLeftComp X (𝟙 Y ⊗ₘ runit Z) (𝟙 Y ⊗ₘ runitInv Z)).symm := by
  ext
  simp only [runitUnitW₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom, Category.assoc]

/-- `runitUnitW X Y` is the unit of Mathlib's `mapAdjunction` of `R_Y ⊣ R•_Y` (`runitAdj Y`) along `X ⊗ −`. -/
theorem runitUnitW_hom_eq (X Y : B) :
    (runitUnitW X Y).hom = ((tensorLeft X).mapAdjunction (runitAdj Y)).unit := by
  rw [Pseudofunctor.mapAdjunction_unit, tensorLeft_mapId, tensorLeft_mapComp_eq]
  simp only [runitUnitW, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, Category.assoc]
  rfl

/-- `runitCounitW X Y` is the counit of Mathlib's `mapAdjunction` of `R_Y ⊣ R•_Y` along `X ⊗ −`. -/
theorem runitCounitW_hom_eq (X Y : B) :
    (runitCounitW X Y).hom = ((tensorLeft X).mapAdjunction (runitAdj Y)).counit := by
  rw [Pseudofunctor.mapAdjunction_counit, tensorLeft_mapId, tensorLeft_mapComp_eq]
  simp only [runitCounitW, tlWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rfl

/-- The triangle identity of the whiskered equivalence `U_X ⊗ R_Y ⊣ U_X ⊗ R•_Y` with unit `runitUnitW X Y` and counit
`runitCounitW X Y` (Mathlib's `Pseudofunctor.mapAdjunction` for `X ⊗ −`, in the form `left_triangle_explicit`). -/
theorem runitUnitW_triangle (X Y : B) :
    (runitUnitW X Y).hom ▷ (𝟙 X ⊗ₘ runit Y) ≫ (α_ _ _ _).hom ≫ (𝟙 X ⊗ₘ runit Y) ◁ (runitCounitW X Y).hom =
      (λ_ (𝟙 X ⊗ₘ runit Y)).hom ≫ (ρ_ (𝟙 X ⊗ₘ runit Y)).inv := by
  rw [runitUnitW_hom_eq, runitCounitW_hom_eq]
  exact Bicategory.Adjunction.left_triangle_explicit _

section MateComp

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- (V4) of a composite along the target: `varTgtLast` of `θ₁ ; (G₁ ◁ ψ) ; a⁻¹` is `θ₁ ▷ e₂'`, the associator and
`G₁ ◁ varTgtLast η₂ ψ` (coherence only). -/
theorem varTgtLast_trans_whiskerLeft {A₀ A₁ A₂ Y : C} {e₁ : A₁ ⟶ Y} {e₂ : A₂ ⟶ Y} {e₂' : Y ⟶ A₂}
    (η₂ : 𝟙 A₂ ≅ e₂ ≫ e₂') {F : A₀ ⟶ Y} {G₁ : A₀ ⟶ A₁} {G₂ : A₁ ⟶ A₂} (θ₁ : F ≅ G₁ ≫ e₁) (ψ : e₁ ≅ G₂ ≫ e₂) :
    varTgtLast η₂ (θ₁ ≪≫ whiskerLeftIso G₁ ψ ≪≫ (α_ G₁ G₂ e₂).symm) =
      whiskerRightIso θ₁ e₂' ≪≫ α_ G₁ e₁ e₂' ≪≫ whiskerLeftIso G₁ (varTgtLast η₂ ψ) := by
  ext
  simp only [varTgtLast, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  bicategory

/-- **Mates compose**: (V1) along `e₀` of `θ₁ ▷ F ; a ; (G₁ ◁ T₂)` (with `θ₁ : e₀ ≅ G₁ ≫ e₁`, `T₂ : e₁ ≫ F ≅ G₂`) is
(V1) along `e₁` of `T₂`, followed by the (V1)-(V4) mate of `θ₁` whiskered by `G₂`; the units `η₁`, `ε₁` of `e₁` inserted by
the two mates cancel by their triangle identity `hLT`. -/
theorem varSrcFirst_whiskerLeft_comp {A₀ A₁ A₂ Y : C} {e₀ : A₀ ⟶ Y} {e₀' : Y ⟶ A₀} (ε₀ : e₀' ≫ e₀ ≅ 𝟙 Y)
    {e₁ : A₁ ⟶ Y} {e₁' : Y ⟶ A₁} (η₁ : 𝟙 A₁ ≅ e₁ ≫ e₁') (ε₁ : e₁' ≫ e₁ ≅ 𝟙 Y)
    (hLT : η₁.hom ▷ e₁ ≫ (α_ e₁ e₁' e₁).hom ≫ e₁ ◁ ε₁.hom = (λ_ e₁).hom ≫ (ρ_ e₁).inv)
    {F : Y ⟶ A₂} {G₁ : A₀ ⟶ A₁} {G₂ : A₁ ⟶ A₂} (θ₁ : e₀ ≅ G₁ ≫ e₁) (T₂ : e₁ ≫ F ≅ G₂) :
    varSrcFirst ε₀ (whiskerRightIso θ₁ F ≪≫ α_ G₁ e₁ F ≪≫ whiskerLeftIso G₁ T₂) =
      varSrcFirst ε₁ T₂ ≪≫ whiskerRightIso (varSrcFirst ε₀ (varTgtLast η₁ θ₁)) G₂ ≪≫ α_ e₀' G₁ G₂ := by
  have hz : e₁ ◁ ε₁.inv ≫ (α_ e₁ e₁' e₁).inv ≫ η₁.inv ▷ e₁ = (ρ_ e₁).hom ≫ (λ_ e₁).inv := by
    rw [← cancel_mono ((λ_ e₁).hom ≫ (ρ_ e₁).inv)]
    conv_lhs => rw [← hLT]
    simp
  ext
  simp only [varSrcFirst, varTgtLast, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  symm
  calc (λ_ F).inv ≫ ε₁.inv ▷ F ≫ (α_ e₁' e₁ F).hom ≫ e₁' ◁ T₂.hom ≫ (λ_ e₁').inv ▷ G₂ ≫
        (ε₀.inv ▷ e₁') ▷ G₂ ≫ (α_ e₀' e₀ e₁').hom ▷ G₂ ≫ (e₀' ◁ θ₁.hom ▷ e₁') ▷ G₂ ≫
        (e₀' ◁ (α_ G₁ e₁ e₁').hom) ▷ G₂ ≫ (e₀' ◁ G₁ ◁ η₁.inv) ▷ G₂ ≫ (e₀' ◁ (ρ_ G₁).hom) ▷ G₂ ≫ (α_ e₀' G₁ G₂).hom
      = 𝟙 _ ⊗≫ (𝟙 Y ◁ (ε₁.inv ▷ F ⊗≫ e₁' ◁ T₂.hom) ≫ ε₀.inv ▷ (e₁' ≫ G₂)) ⊗≫
          e₀' ◁ (θ₁.hom ▷ (e₁' ≫ G₂)) ⊗≫ e₀' ◁ (G₁ ◁ (η₁.inv ▷ G₂)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ F ⊗≫ e₀' ◁ (e₀ ◁ (ε₁.inv ▷ F ⊗≫ e₁' ◁ T₂.hom) ≫ θ₁.hom ▷ (e₁' ≫ G₂)) ⊗≫
          e₀' ◁ (G₁ ◁ (η₁.inv ▷ G₂)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ F ⊗≫ e₀' ◁ (θ₁.hom ▷ F) ⊗≫
          e₀' ◁ (G₁ ◁ (e₁ ◁ (ε₁.inv ▷ F) ⊗≫ ((e₁ ≫ e₁') ◁ T₂.hom ≫ η₁.inv ▷ G₂))) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ F ⊗≫ e₀' ◁ (θ₁.hom ▷ F) ⊗≫
          e₀' ◁ (G₁ ◁ ((e₁ ◁ ε₁.inv ≫ (α_ e₁ e₁' e₁).inv ≫ η₁.inv ▷ e₁) ▷ F ⊗≫ T₂.hom)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ F ⊗≫ e₀' ◁ (θ₁.hom ▷ F) ⊗≫ e₀' ◁ (G₁ ◁ T₂.hom) ⊗≫ 𝟙 _ := by
        rw [hz]; bicategory
    _ = _ := by bicategory

end MateComp

/-- The two `ρ•` triangles `runitInvTensor` nested: `R•_{z₁⊗(z₂⊗r)} ⊙ srcNest ≅ U_{z₁} ⊗ (U_{z₂} ⊗ R•_r)` (a0426's definition in
`SrcRegroupUnit_stmt.lean`, verbatim; the `ρ•`-cocycle). -/
def srcNestRunitInv (z₁ z₂ r : B) :
    runitInv (z₁ ⊗ (z₂ ⊗ r)) ≫ srcNest z₁ z₂ r (unitObj B) ≅ 𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ runitInv r) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (runitInvTensor z₁ (z₂ ⊗ r)).symm (𝟙 z₁ ⊗ₘ assoc z₂ r (unitObj B)) ≪≫
    tensorLeftComp z₁ (runitInv (z₂ ⊗ r)) (assoc z₂ r (unitObj B)) ≪≫
    tlWhisk z₁ (runitInvTensor z₂ r).symm

/-- **N4: the `ρ•`-cocycle is the mate of the `ρ`-cocycle**: `srcNestRunitInv X Y Z` (read backwards) is the (V4)-(V1) mate
of `rhoComp X Y Z` along the whiskered unit `runitUnitW₂ X Y Z` and the counit of `R` at `X ⊗ (Y ⊗ Z)`. By
`varTgtLast_trans_whiskerLeft`, `varSrcFirst_whiskerLeft_comp` (with the triangle identity `runitUnitW_triangle`),
`runitInvTensor_eq_mate` twice and `tlWhisk_mate`. -/
theorem srcNestRunitInv_symm_eq_mate (X Y Z : B) :
    (srcNestRunitInv X Y Z).symm =
      varSrcFirst (runitCounitC (X ⊗ (Y ⊗ Z))) (varTgtLast (runitUnitW₂ X Y Z) (rhoComp X Y Z)) := by
  unfold rhoComp
  rw [varTgtLast_trans_whiskerLeft,
    varSrcFirst_whiskerLeft_comp _ (runitUnitW X (Y ⊗ Z)) (runitCounitW X (Y ⊗ Z)) (runitUnitW_triangle X (Y ⊗ Z)),
    ← runitInvTensor_eq_mate, runitUnitW₂_eq, tensorLeftIso₁₂_eq_tlWhisk]
  unfold runitCounitW
  rw [tlWhisk_mate, ← runitInvTensor_eq_mate]
  ext
  simp only [srcNestRunitInv, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom,
    Iso.refl_inv, Category.assoc]

/-- **(a-id), modification form**: the `ρ•`-cocycle `srcNestRunitInv X Y Z` and `ρ• = runitInvTensor (X ⊗ Y) Z` satisfy
the modification axiom from `κ⁻¹` at `R•_Z` to the pasting of the naturality of `R•` at `a_{X,Y,Z}` and the pentagonator
`π_{X,Y,Z,I}`: the mates (V4 along `runitUnitW_assoc_isModif`, V1 along `runitCounit_isModif`) of `unit_XYZI_isModif`,
identified by `srcNestRunitInv_symm_eq_mate` and `runitInvTensor_eq_mate`. -/
theorem runitInvTensor_assoc_isModif (X Y Z : B) :
    IsModif (slotKappa X Y (runitInv Z)).symm
      (compNat (runitInvNaturality (assoc X Y Z)) (pentagonator X Y Z (unitObj B)))
      (srcNestRunitInv X Y Z).inv (runitInvTensor (X ⊗ Y) Z).hom := by
  have h := IsModif.varSrcFirst (runitCounit_isModif (assoc X Y Z))
    (IsModif.varTgtLast (runitUnitW_assoc_isModif X Y Z) (unit_XYZI_isModif X Y Z))
  have e1 : (varSrcFirst (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (X ⊗ (Y ⊗ Z)))
      (varTgtLast (runitUnitW₂ X Y Z) (rhoComp X Y Z))).hom = (srcNestRunitInv X Y Z).inv :=
    (congrArg Iso.hom (srcNestRunitInv_symm_eq_mate X Y Z)).symm
  have e2 : (varSrcFirst (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) ((X ⊗ Y) ⊗ Z))
      (varTgtLast (runitUnitW (X ⊗ Y) Z) (rightTwoUnitor (X ⊗ Y) Z))).hom = (runitInvTensor (X ⊗ Y) Z).hom :=
    (congrArg Iso.hom (runitInvTensor_eq_mate (X ⊗ Y) Z)).symm
  rw [e1, e2] at h
  exact h

/-- **(a-id)**: the square `κ` of `a_{X,Y,−}` at `R•_Z` is the pasting of `ρ• = runitInvTensor (X ⊗ Y) Z`, the inverse
pentagonator `π⁻¹_{X,Y,Z,I}`, the inverse naturality of `R•` at `a_{X,Y,Z}` and the `ρ•`-cocycle `srcNestRunitInv X Y Z`
(the iso form of `runitInvTensor_assoc_isModif`, i.e. of the unit axiom `unit_XYZI` mated along both `R`-edges). -/
theorem slotKappa_runitInv_eq (X Y Z : B) :
    slotKappa X Y (runitInv Z) =
      whiskerRightIso (runitInvTensor (X ⊗ Y) Z) (assoc X Y (Z ⊗ unitObj B)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (runitInv ((X ⊗ Y) ⊗ Z)) (pentagonator X Y Z (unitObj B)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitInvNaturality (assoc X Y Z)).symm (srcNest X Y Z (unitObj B)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assoc X Y Z) (srcNestRunitInv X Y Z) := by
  have e := (runitInvTensor_assoc_isModif X Y Z).eq
  simp only [compNat_hom, Iso.symm_hom] at e
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← cancel_epi (slotKappa X Y (runitInv Z)).inv, Iso.inv_hom_id, ← reassoc_of% e]
  simp


section GenericGlue

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The interchange law for whiskered isomorphisms. -/
theorem whiskerLeftIso_whiskerRightIso_exchange {X Y Z : C} {x x' : X ⟶ Y} {s s' : Y ⟶ Z} (φ : x ≅ x') (τ : s ≅ s') :
    whiskerLeftIso x τ ≪≫ whiskerRightIso φ s' = whiskerRightIso φ s ≪≫ whiskerLeftIso x' τ := by
  ext; simp [whisker_exchange]

/-- A middle iso `φ` ending the first square (inverted) and beginning the second cancels in `compNat`. -/
theorem compNat_cancel_mid {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ y₁' : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁') (φ : y₁ ≅ y₁') (m : y₁' ≫ s₂ ≅ t₂ ≫ y) :
    compNat (n ≪≫ whiskerLeftIso t₁ φ.symm) (whiskerRightIso φ s₂ ≪≫ m) = compNat n m := by
  ext
  simp only [compNat_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    comp_whiskerRight, whiskerLeft_comp]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, inv_hom_whiskerRight, whiskerLeft_id,
    Category.id_comp]

set_option maxHeartbeats 1000000 in
/-- **The core of the glue of (U), generic over a bicategory.** Objects `P₀ … Q₃''`, the letters `L, S', a` with their
rests `L', S'', a'`, the tensored letters `l = L ⊗ U_I`, `s`, `t`, `w₂`, `w`, the associators `aI, aIv, az, azv`, the regroup tail `Φ`,
the `R•` components `E, R₁, R₂, R₃`; the 2-cells `e1, ez` (inverted counits of `a`), `lam` (`λ•⁻¹`), `n1, n2, n3` (inverted
`R•`-squares at the letters), `tt` (the unit constraint), `an, an'` (the naturality of `a`, `a•` at the letter `S`), `pi`
(the inverted pentagonator), `c1, c1', c2, c2'` (the tensorators), with `hc1`, `hc2` their cancellations and `hε` the inverted
modification axiom of the counit of `a` (`assocCounit_isModif`). The pasting of the three letter squares (left) equals the
regroup, the inverse `R•`-square at the composite letter and the associators (right). Proof: normal forms by `bicategory`,
four interchanges (`whisker_exchange`: the unit constraint and the `a`-naturality up past the `L•`-letter, the pentagonator
up past the `R•`-squares, the unit constraint past the counit and pentagonator), the `hε` step, the tensorator
cancellations. -/
theorem srcBottomPast_runitInv_core_aux {P₀ P₀' Q₁ Q₁' Q₁'' Q₂ Q₂' Q₂'' Q₃ Q₃' Q₃'' : C}
    {E : P₀ ⟶ P₀'} {L : P₀ ⟶ Q₁} {L' : P₀' ⟶ Q₁'} {l : P₀' ⟶ Q₁''} {aI : Q₁'' ⟶ Q₁'} {aIv : Q₁' ⟶ Q₁''}
    {S' : Q₁ ⟶ Q₂} {S'' : Q₁' ⟶ Q₂'} {S₀ : Q₁' ⟶ Q₂'} {s : Q₁'' ⟶ Q₂''} {az : Q₂'' ⟶ Q₂'} {azv : Q₂' ⟶ Q₂''}
    {a : Q₂ ⟶ Q₃} {a' : Q₂' ⟶ Q₃'} {t : Q₂'' ⟶ Q₃''} {Φ : Q₃'' ⟶ Q₃'} {R₁ : Q₁ ⟶ Q₁''} {R₂ : Q₂ ⟶ Q₂''}
    {R₃ : Q₃ ⟶ Q₃''} {w₂ : Q₁'' ⟶ Q₃''} {w : P₀' ⟶ Q₃''} (e1 : 𝟙 Q₁' ⟶ aIv ≫ aI) (ez : 𝟙 Q₂' ⟶ azv ≫ az) (lam : L' ≫ aIv ⟶ l) (n1 : E ≫ l ⟶ L ≫ R₁)
    (tt : S'' ⟶ S₀) (an : aI ≫ S₀ ⟶ s ≫ az) (an' : S₀ ≫ azv ⟶ aIv ≫ s) (n2 : R₁ ≫ s ⟶ S' ≫ R₂)
    (pi : az ≫ a' ⟶ t ≫ Φ) (n3 : R₂ ≫ t ⟶ a ≫ R₃) (c1 : s ≫ t ⟶ w₂) (c1' : w₂ ⟶ s ≫ t) (c2 : l ≫ w₂ ⟶ w)
    (c2' : w ⟶ l ≫ w₂) (hc1 : c1 ≫ c1' = 𝟙 _) (hc2 : c2 ≫ c2' = 𝟙 _)
    (hε : e1 ▷ S₀ ≫ (α_ aIv aI S₀).hom ≫ aIv ◁ an =
      (λ_ S₀).hom ≫ (ρ_ S₀).inv ≫ S₀ ◁ ez ≫ (α_ S₀ azv az).inv ≫ an' ▷ az ≫ (α_ aIv s az).hom) :
      (α_ (E) (L') ((S'') ≫ a')).inv ≫ (E ◁ (ρ_ (L')).inv) ▷ ((S'') ≫ a') ≫ (E ◁ L' ◁ e1) ▷ ((S'') ≫ a') ≫
        (E ◁ (α_ (L') (aIv) (aI)).inv) ▷ ((S'') ≫ a') ≫ (E ◁ lam ▷ aI) ▷ ((S'') ≫ a') ≫
        (α_ (E) (l) (aI)).inv ▷ ((S'') ≫ a') ≫ n1 ▷ aI ▷ ((S'') ≫ a') ≫ (α_ (L) (R₁) (aI)).hom ▷ ((S'') ≫ a') ≫
        (α_ (L) (R₁ ≫ aI) ((S'') ≫ a')).hom ≫ L ◁ (α_ (R₁ ≫ aI) (S'') (a')).inv ≫ L ◁ ((R₁ ≫ aI) ◁ tt) ▷ a' ≫
        L ◁ (α_ (R₁) (aI) (S₀)).hom ▷ a' ≫ L ◁ (R₁ ◁ an) ▷ a' ≫ L ◁ (α_ (R₁) (s) (az)).inv ▷ a' ≫ L ◁ n2 ▷ az ▷ a' ≫
        L ◁ (α_ (S') (R₂) (az)).hom ▷ a' ≫ L ◁ (α_ (S') (R₂ ≫ az) (a')).hom ≫ L ◁ (S') ◁ (α_ (R₂) (az) (a')).hom ≫
        L ◁ (S') ◁ R₂ ◁ pi ≫ L ◁ (S') ◁ (α_ (R₂) (t) (Φ)).inv ≫ L ◁ (S') ◁ n3 ▷ (Φ) ≫
        L ◁ (S') ◁ (α_ (a) (R₃) (Φ)).hom ≫ L ◁ (α_ (S') (a) (R₃ ≫ Φ)).inv ≫ (α_ (L) ((S') ≫ a) (R₃ ≫ Φ)).inv =
      E ◁ L' ◁ (S'') ◁ (λ_ (a')).inv ≫ E ◁ L' ◁ (S'') ◁ ez ▷ a' ≫ E ◁ L' ◁ (S'') ◁ (α_ (azv) (az) (a')).hom ≫
        E ◁ L' ◁ (S'') ◁ azv ◁ pi ≫ E ◁ L' ◁ tt ▷ (azv ≫ (t) ≫ Φ) ≫ E ◁ L' ◁ (α_ (S₀) (azv) ((t) ≫ Φ)).inv ≫
        E ◁ L' ◁ an' ▷ ((t) ≫ Φ) ≫ E ◁ L' ◁ (α_ (aIv) (s) ((t) ≫ Φ)).hom ≫ E ◁ (α_ (L') (aIv) ((s) ≫ (t) ≫ Φ)).inv ≫
        E ◁ lam ▷ ((s) ≫ (t) ≫ Φ) ≫ E ◁ (l) ◁ (α_ (s) (t) (Φ)).inv ≫ E ◁ (α_ (l) ((s) ≫ (t)) (Φ)).inv ≫
        E ◁ ((l) ◁ c1) ▷ (Φ) ≫ E ◁ c2 ▷ (Φ) ≫ (α_ (E) (w) (Φ)).inv ≫ (E ◁ c2') ▷ (Φ) ≫ (α_ (E) (l) (w₂)).inv ▷ (Φ) ≫
        n1 ▷ (w₂) ▷ (Φ) ≫ (α_ (L) (R₁) (w₂)).hom ▷ (Φ) ≫ (L ◁ R₁ ◁ c1') ▷ (Φ) ≫ (L ◁ (α_ (R₁) (s) (t)).inv) ▷ (Φ) ≫
        (L ◁ n2 ▷ (t)) ▷ (Φ) ≫ (L ◁ (α_ (S') (R₂) (t)).hom) ▷ (Φ) ≫ (L ◁ (S') ◁ n3) ▷ (Φ) ≫
        (L ◁ (α_ (S') (a) (R₃)).inv) ▷ (Φ) ≫ (α_ (L) ((S') ≫ a) (R₃)).inv ▷ (Φ) ≫ (α_ (L ≫ (S') ≫ a) (R₃) (Φ)).hom := by
  trans (𝟙 _ ⊗≫ E ◁ (L' ◁ (S'' ◁ (ez ▷ a'))) ⊗≫ E ◁ (L' ◁ (S'' ◁ (azv ◁ pi))) ⊗≫
        E ◁ (L' ◁ (tt ▷ (azv ≫ t ≫ Φ))) ⊗≫ E ◁ (L' ◁ (an' ▷ (t ≫ Φ))) ⊗≫ E ◁ (lam ▷ (s ≫ t ≫ Φ)) ⊗≫
        n1 ▷ (s ≫ t ≫ Φ) ⊗≫ L ◁ (n2 ▷ (t ≫ Φ)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _)

  · calc
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (e1 ▷ (S'' ≫ a'))) ⊗≫ E ◁ (lam ▷ (aI ≫ S'' ≫ a')) ⊗≫ n1 ▷ (aI ≫ S'' ≫ a') ⊗≫
            L ◁ (R₁ ◁ (aI ◁ (tt ▷ a'))) ⊗≫ L ◁ (R₁ ◁ (an ▷ a')) ⊗≫ L ◁ (n2 ▷ (az ≫ a')) ⊗≫
            L ◁ (S' ◁ (R₂ ◁ pi)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (e1 ▷ (S'' ≫ a'))) ⊗≫
            ((E ◁ lam ≫ n1) ▷ (aI ≫ S'' ≫ a') ≫
              (L ≫ R₁) ◁ (aI ◁ (tt ▷ a') ≫ (α_ aI S₀ a').inv ≫ an ▷ a')) ⊗≫
            L ◁ (n2 ▷ (az ≫ a')) ⊗≫ L ◁ (S' ◁ (R₂ ◁ pi)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (e1 ▷ (S'' ≫ a'))) ⊗≫
            ((E ≫ L' ≫ aIv) ◁ (aI ◁ (tt ▷ a') ≫ (α_ aI S₀ a').inv ≫ an ▷ a') ≫
              (E ◁ lam ≫ n1) ▷ ((s ≫ az) ≫ a')) ⊗≫
            L ◁ (n2 ▷ (az ≫ a')) ⊗≫ L ◁ (S' ◁ (R₂ ◁ pi)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (e1 ▷ (S'' ≫ a') ≫ (aIv ≫ aI) ◁ (tt ▷ a'))) ⊗≫
            E ◁ (L' ◁ (aIv ◁ (an ▷ a'))) ⊗≫ (E ◁ lam ≫ n1) ▷ ((s ≫ az) ≫ a') ⊗≫
            L ◁ (n2 ▷ (az ≫ a')) ⊗≫ L ◁ (S' ◁ (R₂ ◁ pi)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (𝟙 _ ◁ (tt ▷ a') ≫ e1 ▷ (S₀ ≫ a'))) ⊗≫
            E ◁ (L' ◁ (aIv ◁ (an ▷ a'))) ⊗≫ (E ◁ lam ≫ n1) ▷ ((s ≫ az) ≫ a') ⊗≫
            L ◁ (n2 ▷ (az ≫ a')) ⊗≫ L ◁ (S' ◁ (R₂ ◁ pi)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (tt ▷ a')) ⊗≫
            E ◁ (L' ◁ ((e1 ▷ S₀ ≫ (α_ aIv aI S₀).hom ≫ aIv ◁ an) ▷ a')) ⊗≫
            (E ◁ lam ≫ n1) ▷ ((s ≫ az) ≫ a') ⊗≫
            L ◁ (n2 ▷ (az ≫ a')) ⊗≫ L ◁ (S' ◁ (R₂ ◁ pi)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (tt ▷ a')) ⊗≫
            E ◁ (L' ◁ (((λ_ S₀).hom ≫ (ρ_ S₀).inv ≫ S₀ ◁ ez ≫ (α_ S₀ azv az).inv ≫ an' ▷ az ≫
              (α_ aIv s az).hom) ▷ a')) ⊗≫
            (E ◁ lam ≫ n1) ▷ ((s ≫ az) ≫ a') ⊗≫
            L ◁ (n2 ▷ (az ≫ a')) ⊗≫ L ◁ (S' ◁ (R₂ ◁ pi)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          rw [hε]
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (tt ▷ a')) ⊗≫ E ◁ (L' ◁ (S₀ ◁ (ez ▷ a'))) ⊗≫
            ((E ◁ (L' ◁ an') ≫ (α_ E L' (aIv ≫ s)).inv ≫ (α_ (E ≫ L') aIv s).inv ≫ (α_ E L' aIv).hom ▷ s ≫
                (E ◁ lam ≫ n1) ▷ s ≫ (α_ L R₁ s).hom ≫ L ◁ n2) ▷ (az ≫ a') ≫
              (L ≫ (S' ≫ R₂)) ◁ pi) ⊗≫
            L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (tt ▷ a')) ⊗≫ E ◁ (L' ◁ (S₀ ◁ (ez ▷ a'))) ⊗≫
            ((E ≫ (L' ≫ (S₀ ≫ azv))) ◁ pi ≫
              (E ◁ (L' ◁ an') ≫ (α_ E L' (aIv ≫ s)).inv ≫ (α_ (E ≫ L') aIv s).inv ≫ (α_ E L' aIv).hom ▷ s ≫
                (E ◁ lam ≫ n1) ▷ s ≫ (α_ L R₁ s).hom ≫ L ◁ n2) ▷ (t ≫ Φ)) ⊗≫
            L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (tt ▷ a' ≫ S₀ ◁ ((λ_ a').inv ≫ ez ▷ a' ≫ (α_ azv az a').hom ≫ azv ◁ pi))) ⊗≫
            E ◁ (L' ◁ (an' ▷ (t ≫ Φ))) ⊗≫ E ◁ (lam ▷ (s ≫ t ≫ Φ)) ⊗≫ n1 ▷ (s ≫ t ≫ Φ) ⊗≫
            L ◁ (n2 ▷ (t ≫ Φ)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (S'' ◁ ((λ_ a').inv ≫ ez ▷ a' ≫ (α_ azv az a').hom ≫ azv ◁ pi) ≫
              tt ▷ (azv ≫ (t ≫ Φ)))) ⊗≫
            E ◁ (L' ◁ (an' ▷ (t ≫ Φ))) ⊗≫ E ◁ (lam ▷ (s ≫ t ≫ Φ)) ⊗≫ n1 ▷ (s ≫ t ≫ Φ) ⊗≫
            L ◁ (n2 ▷ (t ≫ Φ)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by
          bicategory
  · symm
    calc
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (S'' ◁ (ez ▷ a'))) ⊗≫ E ◁ (L' ◁ (S'' ◁ (azv ◁ pi))) ⊗≫
            E ◁ (L' ◁ (tt ▷ (azv ≫ t ≫ Φ))) ⊗≫ E ◁ (L' ◁ (an' ▷ (t ≫ Φ))) ⊗≫ E ◁ (lam ▷ (s ≫ t ≫ Φ)) ⊗≫
            ((E ≫ l) ◁ c1) ▷ Φ ⊗≫ (E ◁ (c2 ≫ c2')) ▷ Φ ⊗≫ (n1 ▷ w₂ ≫ (L ≫ R₁) ◁ c1') ▷ Φ ⊗≫
            L ◁ (n2 ▷ (t ≫ Φ)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (S'' ◁ (ez ▷ a'))) ⊗≫ E ◁ (L' ◁ (S'' ◁ (azv ◁ pi))) ⊗≫
            E ◁ (L' ◁ (tt ▷ (azv ≫ t ≫ Φ))) ⊗≫ E ◁ (L' ◁ (an' ▷ (t ≫ Φ))) ⊗≫ E ◁ (lam ▷ (s ≫ t ≫ Φ)) ⊗≫
            ((E ≫ l) ◁ c1) ▷ Φ ⊗≫ (E ◁ (𝟙 (l ≫ w₂))) ▷ Φ ⊗≫ ((E ≫ l) ◁ c1' ≫ n1 ▷ (s ≫ t)) ▷ Φ ⊗≫
            L ◁ (n2 ▷ (t ≫ Φ)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          rw [hc2, ← whisker_exchange]
      _ = 𝟙 _ ⊗≫ E ◁ (L' ◁ (S'' ◁ (ez ▷ a'))) ⊗≫ E ◁ (L' ◁ (S'' ◁ (azv ◁ pi))) ⊗≫
            E ◁ (L' ◁ (tt ▷ (azv ≫ t ≫ Φ))) ⊗≫ E ◁ (L' ◁ (an' ▷ (t ≫ Φ))) ⊗≫ E ◁ (lam ▷ (s ≫ t ≫ Φ)) ⊗≫
            ((E ≫ l) ◁ (c1 ≫ c1')) ▷ Φ ⊗≫ n1 ▷ (s ≫ t ≫ Φ) ⊗≫
            L ◁ (n2 ▷ (t ≫ Φ)) ⊗≫ L ◁ (S' ◁ (n3 ▷ Φ)) ⊗≫ 𝟙 _ := by
          simp only [whiskerLeft_id, id_whiskerRight, whiskerLeft_comp]
          bicategory
      _ = _ := by
          rw [hc1]
          simp only [whiskerLeft_id, id_whiskerRight]
          bicategory

end GenericGlue

set_option maxHeartbeats 1000000 in
/-- **The glue of (U), core**: the three letter squares of `srcBottomPast S R•_r` — after (L-id), (S-id), (a-id) and the
cancellation of the `ρ•`-pairs — pasted, equal `R•_r ◁ srcRegroup S r I`, the inverse naturality of `R•` at `srcAt S r`
(`runitInvNaturality_comp`) and the associators, before the final `ρ•`-cocycle `srcNestRunitInv`. -/
theorem srcBottomPast_runitInv_core {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    compNat
      (whiskerLeftIso (runitInv r) (lunitInvTensor' r (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitInvNaturality (lunitInv r)).symm (assoc (unitObj B) r (unitObj B)) ≪≫ α_ _ _ _)
      (compNat
        (whiskerLeftIso (runitInv (unitObj B ⊗ r) ≫ assoc (unitObj B) r (unitObj B)) (tensorIdRight S r (unitObj B)).symm ≪≫
          (compNat (runitInvNaturality (S ⊗ₘ 𝟙 r)) (assocNat S (𝟙 r) (𝟙 (unitObj B)))).symm)
        (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv ((z₁ ⊗ z₂) ⊗ r)) (pentagonator z₁ z₂ r (unitObj B)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (runitInvNaturality (assoc z₁ z₂ r)).symm (srcNest z₁ z₂ r (unitObj B)) ≪≫ α_ _ _ _)) =
    whiskerLeftIso (runitInv r) (srcRegroup S r (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (runitInvNaturality (srcAt S r)).symm (srcNest z₁ z₂ r (unitObj B)) ≪≫ α_ _ _ _ := by
  rw [show runitInvNaturality (srcAt S r) = runitInvNaturality (lunitInv r ≫ ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r)) from rfl,
    runitInvNaturality_comp, runitInvNaturality_comp]
  have h := (assocCounit_isModif S (𝟙 r) (𝟙 (unitObj B))).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at h
  ext
  simp only [compNat, srcRegroup, lunitInvTensor', varTgtLast, tensorRightComp₃, squarePaste, srcNest,
    bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_inv, Iso.symm_symm_eq, Category.assoc,
    Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  have hε : (assocCounit (unitObj B) r (unitObj B)).inv ▷ (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
      assocInv (unitObj B) r (unitObj B) ◁ (assocNat S (𝟙 r) (𝟙 (unitObj B))).inv =
    (λ_ _).hom ≫ (ρ_ _).inv ≫ (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ◁ (assocCounit (z₁ ⊗ z₂) r (unitObj B)).inv ≫ (α_ _ _ _).inv ≫
      (assocInvNat S (𝟙 r) (𝟙 (unitObj B))).hom ▷ assoc (z₁ ⊗ z₂) r (unitObj B) ≫ (α_ _ _ _).hom := by
    have h' : (α_ _ _ _).inv ≫ (assocInvNat S (𝟙 r) (𝟙 (unitObj B))).hom ▷ assoc (z₁ ⊗ z₂) r (unitObj B) ≫ (α_ _ _ _).hom ≫
        assocInv (unitObj B) r (unitObj B) ◁ (assocNat S (𝟙 r) (𝟙 (unitObj B))).hom =
      (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ◁ (assocCounit (z₁ ⊗ z₂) r (unitObj B)).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (assocCounit (unitObj B) r (unitObj B)).inv ▷ (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom := by
      rw [reassoc_of% h]
      simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← cancel_mono (assocInv (unitObj B) r (unitObj B) ◁ (assocNat S (𝟙 r) (𝟙 (unitObj B))).hom),
      ← cancel_epi ((assocCounit (unitObj B) r (unitObj B)).hom ▷ (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))))]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]
    rw [h']
    simp only [whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      hom_inv_whiskerRight_assoc]
  exact srcBottomPast_runitInv_core_aux (assocCounit (unitObj B) r (unitObj B)).inv (assocCounit (z₁ ⊗ z₂) r (unitObj B)).inv
    (lunitInvTensor r (unitObj B)).inv (runitInvNaturality (lunitInv r)).inv (tensorIdRight S r (unitObj B)).inv
    (assocNat S (𝟙 r) (𝟙 (unitObj B))).inv (assocInvNat S (𝟙 r) (𝟙 (unitObj B))).hom (runitInvNaturality (S ⊗ₘ 𝟙 r)).inv
    (pentagonator z₁ z₂ r (unitObj B)).inv (runitInvNaturality (assoc z₁ z₂ r)).inv
    (tensorRightComp (S ⊗ₘ 𝟙 r) (assoc z₁ z₂ r) (unitObj B)).hom (tensorRightComp (S ⊗ₘ 𝟙 r) (assoc z₁ z₂ r) (unitObj B)).inv
    (tensorRightComp (lunitInv r) ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) (unitObj B)).hom
    (tensorRightComp (lunitInv r) ((S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) (unitObj B)).inv (Iso.hom_inv_id _) (Iso.hom_inv_id _) hε

/-- **(U) given its `L•`-letter**: a0426's `srcBottomPast_runitInv` with the (L-id) letter `lunitInvNaturality_runitInv_eq`
as the hypothesis `h`. The carry of the source at `r` past `R•_r` is the regrouping at the unit rest, the inverse naturality
of `R•` at the source insertion and the `ρ•`-cocycle: `srcBottomPast_eq_compNat`, the three letters `h`,
`blockInterchange_runitInv_eq`, `slotKappa_runitInv_eq`, the cancellation of the two `ρ•`-pairs (`compNat_cancel_mid`), the
`ρ•`-cocycle pulled out (`compNat_whiskerLeft`) and `srcBottomPast_runitInv_core`. -/
theorem srcBottomPast_runitInv_of {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B)
    (h : lunitInvNaturality (runitInv r) =
      whiskerLeftIso (runitInv r) (lunitInvTensor' r (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitInvNaturality (lunitInv r)).symm (assoc (unitObj B) r (unitObj B)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (lunitInv r) (runitInvTensor (unitObj B) r).symm) :
    srcBottomPast S (runitInv r) =
      whiskerLeftIso (runitInv r) (srcRegroup S r (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitInvNaturality (srcAt S r)).symm (srcNest z₁ z₂ r (unitObj B)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcAt S r) (srcNestRunitInv z₁ z₂ r) := by
  rw [srcBottomPast_eq_compNat, h, blockInterchange_runitInv_eq, slotKappa_runitInv_eq]
  have e₂ : whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv r) (tensorIdRight S r (unitObj B)).symm ≪≫
      whiskerRightIso (runitInvTensor (unitObj B) r) (S ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ≪≫
      (compNat (runitInvNaturality (S ⊗ₘ 𝟙 r)) (assocNat S (𝟙 r) (𝟙 (unitObj B)))).symm ≪≫
      whiskerLeftIso (S ⊗ₘ 𝟙 r) (runitInvTensor (z₁ ⊗ z₂) r).symm =
    whiskerRightIso (runitInvTensor (unitObj B) r) (S ⊗ₘ 𝟙 (r ⊗ unitObj B)) ≪≫
      ((whiskerLeftIso (runitInv (unitObj B ⊗ r) ≫ assoc (unitObj B) r (unitObj B)) (tensorIdRight S r (unitObj B)).symm ≪≫
        (compNat (runitInvNaturality (S ⊗ₘ 𝟙 r)) (assocNat S (𝟙 r) (𝟙 (unitObj B)))).symm) ≪≫
      whiskerLeftIso (S ⊗ₘ 𝟙 r) (runitInvTensor (z₁ ⊗ z₂) r).symm) := by
    rw [← Iso.trans_assoc, whiskerLeftIso_whiskerRightIso_exchange]
    simp only [Iso.trans_assoc]
  have e₁ : whiskerLeftIso (runitInv r) (lunitInvTensor' r (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (runitInvNaturality (lunitInv r)).symm (assoc (unitObj B) r (unitObj B)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (lunitInv r) (runitInvTensor (unitObj B) r).symm =
    (whiskerLeftIso (runitInv r) (lunitInvTensor' r (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (runitInvNaturality (lunitInv r)).symm (assoc (unitObj B) r (unitObj B)) ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (lunitInv r) (runitInvTensor (unitObj B) r).symm := by
    simp only [Iso.trans_assoc]
  have e₃ : (α_ (runitInv ((z₁ ⊗ z₂) ⊗ r)) (assoc (z₁ ⊗ z₂) r (unitObj B)) (assoc z₁ z₂ (r ⊗ unitObj B)) ≪≫
      whiskerLeftIso (runitInv ((z₁ ⊗ z₂) ⊗ r)) (pentagonator z₁ z₂ r (unitObj B)).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (runitInvNaturality (assoc z₁ z₂ r)).symm (srcNest z₁ z₂ r (unitObj B)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assoc z₁ z₂ r) (srcNestRunitInv z₁ z₂ r)) =
    (α_ _ _ _ ≪≫ whiskerLeftIso (runitInv ((z₁ ⊗ z₂) ⊗ r)) (pentagonator z₁ z₂ r (unitObj B)).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (runitInvNaturality (assoc z₁ z₂ r)).symm (srcNest z₁ z₂ r (unitObj B)) ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (assoc z₁ z₂ r) (srcNestRunitInv z₁ z₂ r) := by
    simp only [Iso.trans_assoc]
  rw [e₂, ← compNat_whiskerRight, e₁, compNat_cancel_mid, compNat_cancel_mid, e₃, ← compNat_whiskerLeft,
    ← compNat_whiskerLeft, srcBottomPast_runitInv_core]
  simp only [Iso.trans_assoc]


/-- **(U) The unit-rest coherence of `srcRegroup`** (a0426's statement, verbatim; `SrcRegroupUnit_stmt.lean`): the source at `r`
carried past `R•_r` is the regrouping at the unit rest, the naturality of `R•` at the source insertion `srcAt S r`, and the two
`ρ•` triangles `srcNestRunitInv`. `srcBottomPast_runitInv_of` with the `L•`-letter `lunitInvNaturality_runitInv_eq` (UnitLoop;
`sorry` there, DAG node `lem_lunit_inv_naturality_runit_inv`): this theorem carries that one `sorryAx`. -/
theorem srcBottomPast_runitInv {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) :
    srcBottomPast S (runitInv r) =
      whiskerLeftIso (runitInv r) (srcRegroup S r (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitInvNaturality (srcAt S r)).symm (srcNest z₁ z₂ r (unitObj B)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcAt S r) (srcNestRunitInv z₁ z₂ r) :=
  srcBottomPast_runitInv_of S r (lunitInvNaturality_runitInv_eq r)


end MonoidalBicategory

end Cattrace
