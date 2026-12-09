import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.VerticalMate

/-! # The unit-rest coherence of the sink regrouping (part `SlotUnitForms.SinkUnitCarry`)

The sink mirror of a0426's (U) `srcBottomPast_runitInv` (`UnitCarry`), for a7c52's side-B stage square `g1eBStg29WBlk4`
(the unit layer of the opening of the closed slot): **(U-sink) `sinkBottomPast_runit F r`** — the carry of the sink
`F : y₁ ⊗ y₂ ⟶ I` past the right unitor `R_r` of its rest is the regrouping at the empty rest (`sinkRegroup F r I`) pasted
with the `ρ`-cocycle of the nest (`nestRho`) and the naturality of `R` at the regrouped sink — and its modification form
`sinkBottomPast_runit_isModif`. The statement and the definitions `nestCounitInv`, `nestRho` are a7c52's (frozen in
`lean/.sandbox/G3/sideB_stage/set/G3SideB/SinkUnit_stmt.lean`), verbatim. Namespace `Cattrace.MonoidalBicategory`,
`[MonoidalBicategory B]` (G3 worker a450e; v2: the generic section moved to `VerticalMate`, (L-sink) to `UnitLoop`).

* Generic (any bicategory), v2: the vertical-mate calculus (`vmate`, `IsModif.vmate`, `vmate_compNat`, `eq_vmate_of_whiskerRight`,
  `eq_vmate_of_whiskerLeft`, `IsModif.fullMate_vmate_counit`, `whiskerLeft_injective_of_counit`) has moved to
  `Cattrace.Bicategory.VerticalMate` (imported); `compNat_cancel_mid'` stays here.
* The three letters of `sinkBottomPast F R_r = compNat κ⁻ (compNat (blockInterchange F R_r) (lunitNat R_r))`:
  - **(a-sink) `slotKappaInv_runit_eq`**: `κ⁻` at `R_r` is `nestRho`, the inverse naturality of `R` at `a•_{y₁,y₂,r}`, the
    reversed pentagonator `pentRev y₁ y₂ r I` and `ρ• = rightTwoUnitorAssocInv (y₁⊗y₂) r` — the unit axiom `unit_XYZI`
    (`unit_XYZI_isModif`) turned around along all its `a`-edges: vertically along `a_{y₁,y₂,r}` (`IsModif.vmate`, with
    `runitNat_assocInv_eq`: the naturality of `R` at `a•` is the vertical mate of that at `a`; `slotKappaInv_symm_eq_vmate`:
    `κ⁻` is the vertical mate of `κ`; `vmate_compNat`), giving `unit_XYZI_assocInv_isModif`, then horizontally along
    `a_{y₁⊗y₂,r,I}` and the nest `Φ_I` (`IsModif.varTgtFirst` with `IsModif.fullMate_vmate_counit` at `pentRev = α⁻¹ ≪≫
    fullMate … π`, `nestCounitInv_symm_eq`, `nestRho_eq`), giving `slotKappaInv_runit_isModif`, then the iso form.
  - **(S-sink) `blockInterchange_sink_runit_eq`**: the interchange of the sink with `R_r` is the two `ρ•` cells around the
    inverse pasting of the naturality of `a•` at `(F, U_r, U_I)` with that of `R` at `F ⊗ U_r`, and the unit constraint
    `tensorIdRight` (`rightTwoUnitor_isModif F (𝟙 r)` mated along the counit of `a`, `whiskerNatLeft_runitNat_id`).
  - **(L-sink) `lunitNat_runit_eq`** (v2: moved to `SlotUnitForms.UnitLoop`, next to the loop it is derived from): the square
    of `L` at `R_r` is `ρ•_{I,r}`, the inverse naturality of `R` at `L_r` and Stay's `λ` for `a•`, from
    `leftTwoUnitor_rightTwoUnitor_loop r`.
* The glue: `sinkBottomPast_runit_core_aux` (generic: the three letter squares pasted equal the `ρ`-cocycle, the inverse
  `R`-square at the composite sink and the regroup read backwards; `bicategory`, two tensorator cancellations, three
  interchanges, no counit axiom), its instance `sinkBottomPast_runit_core` (`runitNat_comp` twice), and
  `sinkBottomPast_runit` (the letters, the two `ρ•`-pairs cancelled by `compNat_cancel_mid'`, the core).

Axioms: `propext, Classical.choice, Quot.sound` throughout (v2: (L-sink) `lunitNat_runit_eq`, in `UnitLoop`, is derived from
the proved loop, so `sinkBottomPast_runit` no longer carries any `sorryAx`).
Note: FuseLift's `assocUnit_slotKappa` needs `SymmetricMonoidalBicategory`; the monoidal form is Unnest's
`assocUnit_slotKappa_isModif`, used here. -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section VerticalMate

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- `compNat_cancel_mid` with the middle iso written on the other side. -/
theorem compNat_cancel_mid' {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ y₁' : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (φ : y₁ ≅ y₁') (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat (n ≪≫ whiskerLeftIso t₁ φ) (whiskerRightIso φ.symm s₂ ≪≫ m) = compNat n m := by
  simpa using compNat_cancel_mid n φ.symm m

end VerticalMate

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The unit of the nest `(U_{y₁} ⊗ a•_{y₂,r,I}) ⊙ a•_{y₁,y₂⊗r,I}` against the re-nesting `Φ_I = srcNest y₁ y₂ r I`:
`𝟙 ≅ nest ⊙ Φ_I` (the counits of `a` read backwards, the first one whiskered under `U_{y₁}`). -/
def nestCounitInv (y₁ y₂ r : B) :
    𝟙 (y₁ ⊗ (y₂ ⊗ (r ⊗ unitObj B))) ≅
      ((𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ≫ srcNest y₁ y₂ r (unitObj B) :=
  whiskerLeftEquivUnit y₁ (assocCounit y₂ r (unitObj B)).symm ≪≫
    whiskerLeftIso (𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B))
      ((λ_ _).symm ≪≫ whiskerRightIso (assocCounit y₁ (y₂ ⊗ r) (unitObj B)).symm (𝟙 y₁ ⊗ₘ assoc y₂ r (unitObj B)) ≪≫
        α_ _ _ _) ≪≫
    (α_ _ _ _).symm

/-- **The `ρ`-cocycle inverted along the nest**: the letter `U_{y₁} ⊗ (U_{y₂} ⊗ R_r)` (with the empty bare word) against the
nest `(U ⊗ a•) ⊙ a•` followed by `R_{y₁⊗(y₂⊗r)}` — `rhoComp y₁ y₂ r` (`UnitCarry`: `R_{y₁(y₂ r)} ≅ Φ_I ⊙ (U ⊗ (U ⊗ R_r))`)
read backwards through `nestCounitInv`. As a square: `x ≫ 𝟙 ≅ nest ≫ R`. -/
def nestRho (y₁ y₂ r : B) :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit r)) ≫ 𝟙 (y₁ ⊗ (y₂ ⊗ r)) ≅
      ((𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) ≫ runit (y₁ ⊗ (y₂ ⊗ r)) :=
  ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (nestCounitInv y₁ y₂ r) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit r)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso ((𝟙 y₁ ⊗ₘ assocInv y₂ r (unitObj B)) ≫ assocInv y₁ (y₂ ⊗ r) (unitObj B)) (rhoComp y₁ y₂ r).symm

/-! ### The `a`-letter: U4 turned around along `a` -/

/-- **The naturality of `R` at `a•` is the vertical mate of its naturality at `a`** (along the whiskered counit of `a ⊗ U_I`
and the unit of `a`): `runitNat_natural` at the counit of `a`, `runitNat_comp`, `runitNat_id`, and the right triangle of `a`. -/
theorem runitNat_assocInv_eq (X Y Z : B) :
    runitNat (assocInv X Y Z) =
      vmate (whiskerRightEquivCounit (assocCounit X Y Z) (unitObj B)) (assocUnit X Y Z) (runitNat (assoc X Y Z)) := by
  have hn := runitNat_natural (assocCounit X Y Z).hom
  rw [runitNat_comp, runitNat_id] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, squarePaste_hom, unitSwapIso_hom, Iso.refl_inv,
    whiskerLeft_id, Category.comp_id, Category.assoc] at hn
  have hT : assocInv X Y Z ◁ (assocUnit X Y Z).hom ⊗≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z =
      (ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv :=
    ((assocEquiv B).app (X, Y, Z)).right_triangle_hom
  apply eq_vmate_of_whiskerRight _ _ (assocCounit X Y Z) hT
  simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc]
  rw [hn]
  simp

/-- **`κ⁻` is the vertical mate of `κ`** along the counit and the unit of `a` (`assocUnit_slotKappa`, the left triangle). -/
theorem slotKappaInv_symm_eq_vmate (y₁ y₂ : B) {R R' : B} (G : R ⟶ R') :
    (slotKappaInv y₁ y₂ G).symm = vmate (assocCounit y₁ y₂ R) (assocUnit y₁ y₂ R') (slotKappa y₁ y₂ G).symm := by
  have hT : (assocUnit y₁ y₂ R).hom ▷ assoc y₁ y₂ R ⊗≫ assoc y₁ y₂ R ◁ (assocCounit y₁ y₂ R).hom =
      (λ_ (assoc y₁ y₂ R)).hom ≫ (ρ_ (assoc y₁ y₂ R)).inv :=
    ((assocEquiv B).app (y₁, y₂, R)).left_triangle_hom
  apply eq_vmate_of_whiskerLeft _ (assocUnit y₁ y₂ R) hT
  have hk := (assocUnit_slotKappa_isModif y₁ y₂ G).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at hk
  have hk' : assoc y₁ y₂ R ◁ (slotKappaInv y₁ y₂ G).hom =
      (α_ _ _ _).inv ≫ (slotKappa y₁ y₂ G).inv ▷ assocInv y₁ y₂ R' ≫ (α_ _ _ _).hom ≫
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ G) ◁ (assocUnit y₁ y₂ R').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (assocUnit y₁ y₂ R).hom ▷ (𝟙 (y₁ ⊗ y₂) ⊗ₘ G) ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi ((𝟙 (y₁ ⊗ y₂) ⊗ₘ G) ◁ (assocUnit y₁ y₂ R').hom ≫ (α_ _ _ _).inv ≫
      (slotKappa y₁ y₂ G).hom ▷ assocInv y₁ y₂ R' ≫ (α_ _ _ _).hom), ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [hk]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.symm_hom, Iso.symm_inv]
  rw [← cancel_epi (assoc y₁ y₂ R ◁ (slotKappaInv y₁ y₂ G).hom), whiskerLeft_hom_inv, hk']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]

/-- `nestCounitInv` read backwards is the composite counit of the nest `(U ⊗ a•) ⊙ a•` against `Φ_I` (the inner counit of
`pentRev`'s full reversal). -/
theorem nestCounitInv_symm_eq (y₁ y₂ r : B) :
    (nestCounitInv y₁ y₂ r).symm =
      compCounit₂ (assocCounit y₁ (y₂ ⊗ r) (unitObj B)) (whiskerLeftEquivCounit y₁ (assocCounit y₂ r (unitObj B))) := by
  ext
  simp [nestCounitInv, compCounit₂, whiskerLeftEquivUnit, whiskerLeftEquivCounit]

/-- `nestRho` is `rhoComp` mated along the nest ((V2) through `nestCounitInv`), read backwards, after `r°`. -/
theorem nestRho_eq (y₁ y₂ r : B) :
    nestRho y₁ y₂ r = ρ_ _ ≪≫ (varTgtFirst (nestCounitInv y₁ y₂ r).symm (rhoComp y₁ y₂ r)).symm := by
  ext
  simp [nestRho, varTgtFirst]

/-- **U4 along `a•_{y₁,y₂,r}`**: the vertical mate (`IsModif.vmate`) of `unit_XYZI_isModif y₁ y₂ r` along `a_{y₁,y₂,r} ⊗ U_I`
and `a_{y₁,y₂,r}`, with the mated squares identified (`runitNat_assocInv_eq`, `vmate_compNat`, `slotKappaInv_symm_eq_vmate`):
along `a•_{y₁,y₂,r}`, `ρ_{y₁⊗y₂,r}` and the composite `ρ`-cocycle `rhoComp` are a modification from the square of `R` at `a•`
to the pasting of the vertical mate of the pentagonator with `κ⁻` read backwards. -/
theorem unit_XYZI_assocInv_isModif (y₁ y₂ r : B) :
    IsModif (runitNat (assocInv y₁ y₂ r))
      (compNat (vmate (whiskerRightEquivCounit (assocCounit y₁ y₂ r) (unitObj B)) (assocUnit y₁ y₂ (r ⊗ unitObj B))
          (pentagonator y₁ y₂ r (unitObj B)))
        (slotKappaInv y₁ y₂ (runit r)).symm)
      (rightTwoUnitor (y₁ ⊗ y₂) r).hom (rhoComp y₁ y₂ r).hom := by
  have hT : (assocUnit y₁ y₂ (r ⊗ unitObj B)).hom ▷ assoc y₁ y₂ (r ⊗ unitObj B) ⊗≫
      assoc y₁ y₂ (r ⊗ unitObj B) ◁ (assocCounit y₁ y₂ (r ⊗ unitObj B)).hom =
      (λ_ (assoc y₁ y₂ (r ⊗ unitObj B))).hom ≫ (ρ_ (assoc y₁ y₂ (r ⊗ unitObj B))).inv :=
    ((assocEquiv B).app (y₁, y₂, r ⊗ unitObj B)).left_triangle_hom
  have h := IsModif.vmate (whiskerRightEquivCounit (assocCounit y₁ y₂ r) (unitObj B)) (assocUnit y₁ y₂ r)
    (unit_XYZI_isModif y₁ y₂ r)
  rw [vmate_compNat _ _ (assocUnit y₁ y₂ (r ⊗ unitObj B)) (assocCounit y₁ y₂ (r ⊗ unitObj B)) hT,
    ← slotKappaInv_symm_eq_vmate, ← runitNat_assocInv_eq] at h
  exact h

/-- **The `a`-letter as a modification axiom**: `unit_XYZI_assocInv_isModif` mated along `a_{y₁⊗y₂,r,I}` and the nest
(`IsModif.varTgtFirst`, with the counit compatibility `IsModif.fullMate_vmate_counit` of `pentRev`'s full reversal): along
`a•_{y₁,y₂,r}`, `ρ• = rightTwoUnitorAssocInv (y₁⊗y₂) r` and `rhoComp` mated along the nest are a modification from the pasting
of `pentRev` (read backwards) with the square of `R` at `a•` to `κ⁻` read backwards. -/
theorem slotKappaInv_runit_isModif (y₁ y₂ r : B) :
    IsModif
      (compNat (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit y₁ y₂ r) (unitObj B))
            (compCounit₂ (assocCounit y₁ (y₂ ⊗ r) (unitObj B)) (whiskerLeftEquivCounit y₁ (assocCounit y₂ r (unitObj B)))))
          (compUnit₂ (assocUnit (y₁ ⊗ y₂) r (unitObj B)) (assocUnit y₁ y₂ (r ⊗ unitObj B)))
          (pentagonator y₁ y₂ r (unitObj B))).symm
        (runitNat (assocInv y₁ y₂ r)))
      (slotKappaInv y₁ y₂ (runit r)).symm
      (rightTwoUnitorAssocInv (y₁ ⊗ y₂) r).hom
      (varTgtFirst (nestCounitInv y₁ y₂ r).symm (rhoComp y₁ y₂ r)).hom := by
  have hT : (assocUnit (y₁ ⊗ y₂) r (unitObj B)).hom ▷ assoc (y₁ ⊗ y₂) r (unitObj B) ⊗≫
      assoc (y₁ ⊗ y₂) r (unitObj B) ◁ (assocCounit (y₁ ⊗ y₂) r (unitObj B)).hom =
      (λ_ (assoc (y₁ ⊗ y₂) r (unitObj B))).hom ≫ (ρ_ (assoc (y₁ ⊗ y₂) r (unitObj B))).inv :=
    ((assocEquiv B).app (y₁ ⊗ y₂, r, unitObj B)).left_triangle_hom
  rw [nestCounitInv_symm_eq]
  exact IsModif.varTgtFirst
    (IsModif.fullMate_vmate_counit (whiskerRightEquivCounit (assocCounit y₁ y₂ r) (unitObj B))
      (compCounit₂ (assocCounit y₁ (y₂ ⊗ r) (unitObj B)) (whiskerLeftEquivCounit y₁ (assocCounit y₂ r (unitObj B))))
      (assocUnit (y₁ ⊗ y₂) r (unitObj B)) (assocUnit y₁ y₂ (r ⊗ unitObj B)) (assocCounit (y₁ ⊗ y₂) r (unitObj B)) hT
      (pentagonator y₁ y₂ r (unitObj B)))
    (unit_XYZI_assocInv_isModif y₁ y₂ r)

/-- **(a-sink) The `a`-letter of the unit-rest coherence of the sink**: the square `κ⁻` of `a•_{y₁,y₂,−}` at `R_r` is the
`ρ`-cocycle of the nest `nestRho`, the inverse naturality of `R` at `a•_{y₁,y₂,r}`, the reversed pentagonator `pentRev` and
`ρ• = rightTwoUnitorAssocInv (y₁⊗y₂) r` (the iso form of `slotKappaInv_runit_isModif`; the unit axiom `unit_XYZI` turned around
along all its `a`-edges). The mirror of (a-id) `slotKappa_runitInv_eq`. -/
theorem slotKappaInv_runit_eq (y₁ y₂ r : B) :
    slotKappaInv y₁ y₂ (runit r) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit r)) (λ_ (assocInv y₁ y₂ r)).symm ≪≫
        compNat (nestRho y₁ y₂ r) (runitNat (assocInv y₁ y₂ r)).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ pentRev y₁ y₂ r (unitObj B)) (runit ((y₁ ⊗ y₂) ⊗ r)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv y₁ y₂ (r ⊗ unitObj B)) (rightTwoUnitorAssocInv (y₁ ⊗ y₂) r) := by
  have h := (slotKappaInv_runit_isModif y₁ y₂ r).eq
  simp only [Iso.symm_hom] at h
  have hκ : slotKappaInv y₁ y₂ (runit r) =
      whiskerRightIso (varTgtFirst (nestCounitInv y₁ y₂ r).symm (rhoComp y₁ y₂ r)).symm (assocInv y₁ y₂ r) ≪≫
        (compNat (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit y₁ y₂ r) (unitObj B))
            (compCounit₂ (assocCounit y₁ (y₂ ⊗ r) (unitObj B)) (whiskerLeftEquivCounit y₁ (assocCounit y₂ r (unitObj B)))))
          (compUnit₂ (assocUnit (y₁ ⊗ y₂) r (unitObj B)) (assocUnit y₁ y₂ (r ⊗ unitObj B)))
          (pentagonator y₁ y₂ r (unitObj B))).symm
        (runitNat (assocInv y₁ y₂ r))).symm ≪≫
        whiskerLeftIso (assocInv y₁ y₂ (r ⊗ unitObj B)) (rightTwoUnitorAssocInv (y₁ ⊗ y₂) r) := by
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← cancel_epi ((compNat (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit y₁ y₂ r) (unitObj B))
            (compCounit₂ (assocCounit y₁ (y₂ ⊗ r) (unitObj B)) (whiskerLeftEquivCounit y₁ (assocCounit y₂ r (unitObj B)))))
          (compUnit₂ (assocUnit (y₁ ⊗ y₂) r (unitObj B)) (assocUnit y₁ y₂ (r ⊗ unitObj B)))
          (pentagonator y₁ y₂ r (unitObj B))).symm
        (runitNat (assocInv y₁ y₂ r))).hom ≫
        (varTgtFirst (nestCounitInv y₁ y₂ r).symm (rhoComp y₁ y₂ r)).hom ▷ assocInv y₁ y₂ r)]
    simp only [Category.assoc]
    rw [← reassoc_of% h]
    simp
  rw [hκ, nestRho_eq]
  unfold pentRev
  ext
  simp only [compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight]
  bicategory

/-! ### The `(F ⊗ U)`-letter: the interchange of the sink with `R_r` -/

/-- **(S-sink) The `(F ⊗ U)`-letter**: `blockInterchange F R_r` (the right unitor `R_r` carried past the sink `F ⊗ U_r`) is
the two `ρ•` cells `rightTwoUnitorAssocInv (y₁⊗y₂) r`, `rightTwoUnitorAssocInv I r` around the inverse pasting of the
naturality of `a•` at `(F, U_r, U_I)` with the naturality of `R` at `F ⊗ U_r`, and the unit constraint `tensorIdRight` on the
carried event (the modification axiom `rightTwoUnitor_isModif F (𝟙 r)` of Stay's `ρ`, mated along the counit of `a`
(`IsModif.varTgtFirst`, `assocCounit_isModif`), and `whiskerNatLeft_runitNat_id`). The mirror of (S-id)
`blockInterchange_runitInv_eq`. -/
theorem blockInterchange_sink_runit_eq {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r : B) :
    blockInterchange F (runit r) =
      whiskerRightIso (rightTwoUnitorAssocInv (y₁ ⊗ y₂) r).symm (F ⊗ₘ 𝟙 r) ≪≫
        (compNat (assocInvNat F (𝟙 r) (𝟙 (unitObj B))) (runitNat (F ⊗ₘ 𝟙 r))).symm ≪≫
        whiskerLeftIso (F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) (rightTwoUnitorAssocInv (unitObj B) r) ≪≫
        whiskerRightIso (tensorIdRight F r (unitObj B)) (𝟙 (unitObj B) ⊗ₘ runit r) := by
  have h1 := rightTwoUnitor_isModif F (𝟙 r)
  unfold rightTwoUnitorSrcNat rightTwoUnitorTgtNat at h1
  have h : (F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ◁ (rightTwoUnitorAssocInv (unitObj B) r).hom ≫
        (whiskerNatLeft F (runitNat (𝟙 r))).hom =
      (compNat (assocInvNat F (𝟙 r) (𝟙 (unitObj B))) (runitNat (F ⊗ₘ 𝟙 r))).hom ≫
        (rightTwoUnitorAssocInv (y₁ ⊗ y₂) r).hom ▷ (F ⊗ₘ 𝟙 r) :=
    (IsModif.varTgtFirst (assocCounit_isModif F (𝟙 r) (𝟙 (unitObj B))) h1).eq
  have e : blockInterchange F (runit r) =
      (whiskerNatLeft F (runitNat (𝟙 r))).symm ≪≫
        whiskerRightIso (tensorIdRight F r (unitObj B)) (𝟙 (unitObj B) ⊗ₘ runit r) := by
    rw [whiskerNatLeft_runitNat_id]
    ext
    simp
  have e2 : (whiskerNatLeft F (runitNat (𝟙 r))).symm =
      whiskerRightIso (rightTwoUnitorAssocInv (y₁ ⊗ y₂) r).symm (F ⊗ₘ 𝟙 r) ≪≫
        (compNat (assocInvNat F (𝟙 r) (𝟙 (unitObj B))) (runitNat (F ⊗ₘ 𝟙 r))).symm ≪≫
        whiskerLeftIso (F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) (rightTwoUnitorAssocInv (unitObj B) r) := by
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    rw [← cancel_epi (whiskerNatLeft F (runitNat (𝟙 r))).hom, Iso.hom_inv_id,
      ← cancel_epi ((F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) ◁ (rightTwoUnitorAssocInv (unitObj B) r).hom), ← Category.assoc, h]
    simp
  rw [e, e2]
  simp only [Iso.trans_assoc]

/-! ### The glue -/

section GenericCore

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

set_option maxHeartbeats 1000000 in
/-- **The core of the glue of (U-sink), generic over a bicategory.** The letter `ℓ`, the sink `a ⊙ S ⊙ L` with its tensored
form `aT ⊙ sT ⊙ lT`, the nest `N₁ ⊙ N₂`, the `R` components `R₀ … R₃`, the regroup cells `a₂, a₃, a₄`, `S', S₀, L'`; the
2-cells `nr` (the `ρ`-cocycle of the nest), `n1, n2, n3` (the inverted `R`-squares at the letters), `pi` (the reversed
pentagonator), `an'` (the naturality of `a•`), `tt` (the unit constraint), `lam` (Stay's `λ` for `a•`), `c1, c1', c2, c2'`
(the tensorators, cancelling by `hc1`, `hc2`). The pasting of the three letter squares (left) equals the `ρ`-cocycle, the
inverse `R`-square at the composite sink and the regroup read backwards (right). Proof: normal forms by `bicategory`, the
tensorator cancellations, three interchanges (`whisker_exchange`: the pentagonator past the `R`-squares at `S`, `L`; the
`R`-square at `L` past the `a•`-naturality and the unit constraint). No counit axiom is needed: the regroup and the
`(F ⊗ U)`-letter both carry the naturality of `a•`. -/
theorem sinkBottomPast_runit_core_aux {P₀ P₀' M Q₁'' Q₁' Q₁ Q₂ Q₃ Q₂' Q₃' Q₁₂ Q₂₂ : C}
    {ℓ : P₀ ⟶ P₀'} {a : P₀' ⟶ Q₁} {S : Q₁ ⟶ Q₂} {L : Q₂ ⟶ Q₃} {N₁ : P₀ ⟶ M} {N₂ : M ⟶ Q₁''} {R₀ : Q₁'' ⟶ P₀'}
    {aT : Q₁'' ⟶ Q₁'} {R₁ : Q₁' ⟶ Q₁} {sT : Q₁' ⟶ Q₂'} {R₂ : Q₂' ⟶ Q₂} {lT : Q₂' ⟶ Q₃'} {R₃ : Q₃' ⟶ Q₃}
    {a₂ : P₀ ⟶ Q₁₂} {a₃ : Q₁₂ ⟶ Q₁'} {S' S₀ : Q₁₂ ⟶ Q₂₂} {a₄ : Q₂₂ ⟶ Q₂'} {L' : Q₂₂ ⟶ Q₃'} {w₂ : Q₁' ⟶ Q₃'}
    {w : Q₁'' ⟶ Q₃'}
    (nr : ℓ ≫ 𝟙 P₀' ⟶ (N₁ ≫ N₂) ≫ R₀) (n1 : R₀ ≫ a ⟶ aT ≫ R₁) (pi : N₁ ≫ N₂ ≫ aT ⟶ a₂ ≫ a₃)
    (n2 : R₁ ≫ S ⟶ sT ≫ R₂) (an' : a₃ ≫ sT ⟶ S' ≫ a₄) (tt : S' ⟶ S₀) (n3 : R₂ ≫ L ⟶ lT ≫ R₃) (lam : a₄ ≫ lT ⟶ L')
    (c1 : sT ≫ lT ⟶ w₂) (c1' : w₂ ⟶ sT ≫ lT) (c2 : aT ≫ w₂ ⟶ w) (c2' : w ⟶ aT ≫ w₂)
    (hc1 : c1 ≫ c1' = 𝟙 _) (hc2 : c2 ≫ c2' = 𝟙 _) :
      (α_ ℓ a (S ≫ L)).inv ≫
        (ℓ ◁ (λ_ a).inv) ▷ (S ≫ L) ≫
        (α_ ℓ (𝟙 P₀') a).inv ▷ (S ≫ L) ≫
        nr ▷ a ▷ (S ≫ L) ≫
        (α_ (N₁ ≫ N₂) R₀ a).hom ▷ (S ≫ L) ≫
        ((N₁ ≫ N₂) ◁ n1) ▷ (S ≫ L) ≫
        (α_ (N₁ ≫ N₂) aT R₁).inv ▷ (S ≫ L) ≫
        (α_ N₁ N₂ aT).hom ▷ R₁ ▷ (S ≫ L) ≫
        pi ▷ R₁ ▷ (S ≫ L) ≫
        (α_ a₂ a₃ R₁).hom ▷ (S ≫ L) ≫
        (α_ a₂ (a₃ ≫ R₁) (S ≫ L)).hom ≫
        a₂ ◁ (α_ (a₃ ≫ R₁) S L).inv ≫
        a₂ ◁ (α_ a₃ R₁ S).hom ▷ L ≫
        a₂ ◁ (a₃ ◁ n2) ▷ L ≫
        a₂ ◁ (α_ a₃ sT R₂).inv ▷ L ≫
        a₂ ◁ an' ▷ R₂ ▷ L ≫
        a₂ ◁ (α_ S' a₄ R₂).hom ▷ L ≫
        a₂ ◁ tt ▷ (a₄ ≫ R₂) ▷ L ≫
        a₂ ◁ (α_ S₀ (a₄ ≫ R₂) L).hom ≫
        a₂ ◁ S₀ ◁ (α_ a₄ R₂ L).hom ≫
        a₂ ◁ S₀ ◁ a₄ ◁ n3 ≫
        a₂ ◁ S₀ ◁ (α_ a₄ lT R₃).inv ≫
        a₂ ◁ S₀ ◁ lam ▷ R₃ ≫
        a₂ ◁ (α_ S₀ L' R₃).inv ≫
        (α_ a₂ (S₀ ≫ L') R₃).inv =
      ℓ ◁ (λ_ (a ≫ S ≫ L)).inv ≫
        (α_ ℓ (𝟙 P₀') (a ≫ S ≫ L)).inv ≫
        nr ▷ (a ≫ S ≫ L) ≫
        (α_ (N₁ ≫ N₂) R₀ (a ≫ S ≫ L)).hom ≫
        (N₁ ≫ N₂) ◁ (α_ R₀ a (S ≫ L)).inv ≫
        (N₁ ≫ N₂) ◁ n1 ▷ (S ≫ L) ≫
        (N₁ ≫ N₂) ◁ (α_ aT R₁ (S ≫ L)).hom ≫
        (N₁ ≫ N₂) ◁ aT ◁ (α_ R₁ S L).inv ≫
        (N₁ ≫ N₂) ◁ aT ◁ n2 ▷ L ≫
        (N₁ ≫ N₂) ◁ aT ◁ (α_ sT R₂ L).hom ≫
        (N₁ ≫ N₂) ◁ aT ◁ sT ◁ n3 ≫
        (N₁ ≫ N₂) ◁ aT ◁ (α_ sT lT R₃).inv ≫
        (N₁ ≫ N₂) ◁ aT ◁ c1 ▷ R₃ ≫
        (N₁ ≫ N₂) ◁ (α_ aT w₂ R₃).inv ≫
        (N₁ ≫ N₂) ◁ c2 ▷ R₃ ≫
        (α_ (N₁ ≫ N₂) w R₃).inv ≫
        ((N₁ ≫ N₂) ◁ c2') ▷ R₃ ≫
        ((N₁ ≫ N₂) ◁ aT ◁ c1') ▷ R₃ ≫
        (α_ N₁ N₂ (aT ≫ sT ≫ lT)).hom ▷ R₃ ≫
        (N₁ ◁ (α_ N₂ aT (sT ≫ lT)).inv) ▷ R₃ ≫
        (α_ N₁ (N₂ ≫ aT) (sT ≫ lT)).inv ▷ R₃ ≫
        pi ▷ (sT ≫ lT) ▷ R₃ ≫
        (α_ a₂ a₃ (sT ≫ lT)).hom ▷ R₃ ≫
        (a₂ ◁ (α_ a₃ sT lT).inv) ▷ R₃ ≫
        (a₂ ◁ an' ▷ lT) ▷ R₃ ≫
        (a₂ ◁ (α_ S' a₄ lT).hom) ▷ R₃ ≫
        (a₂ ◁ tt ▷ (a₄ ≫ lT)) ▷ R₃ ≫
        (a₂ ◁ S₀ ◁ lam) ▷ R₃ := by
  trans (𝟙 _ ⊗≫ nr ▷ (a ≫ S ≫ L) ⊗≫ (N₁ ≫ N₂) ◁ (n1 ▷ (S ≫ L)) ⊗≫ pi ▷ (R₁ ≫ S ≫ L) ⊗≫
    a₂ ◁ (a₃ ◁ (n2 ▷ L)) ⊗≫ a₂ ◁ (an' ▷ (R₂ ≫ L)) ⊗≫ a₂ ◁ (tt ▷ (a₄ ≫ R₂ ≫ L)) ⊗≫
    a₂ ◁ (S₀ ◁ (a₄ ◁ n3)) ⊗≫ a₂ ◁ (S₀ ◁ (lam ▷ R₃)) ⊗≫ 𝟙 _)
  · bicategory
  · symm
    calc
      _ = 𝟙 _ ⊗≫ nr ▷ (a ≫ S ≫ L) ⊗≫ (N₁ ≫ N₂) ◁ (n1 ▷ (S ≫ L)) ⊗≫ (N₁ ≫ N₂) ◁ (aT ◁ (n2 ▷ L)) ⊗≫
            (N₁ ≫ N₂) ◁ (aT ◁ (sT ◁ n3)) ⊗≫ (N₁ ≫ N₂) ◁ (aT ◁ (c1 ▷ R₃)) ⊗≫
            (N₁ ≫ N₂) ◁ ((c2 ≫ c2') ▷ R₃) ⊗≫ (N₁ ≫ N₂) ◁ (aT ◁ (c1' ▷ R₃)) ⊗≫
            pi ▷ (sT ≫ lT) ▷ R₃ ⊗≫ (a₂ ◁ (an' ▷ lT)) ▷ R₃ ⊗≫ (a₂ ◁ (tt ▷ (a₄ ≫ lT))) ▷ R₃ ⊗≫
            (a₂ ◁ (S₀ ◁ lam)) ▷ R₃ ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ nr ▷ (a ≫ S ≫ L) ⊗≫ (N₁ ≫ N₂) ◁ (n1 ▷ (S ≫ L)) ⊗≫ (N₁ ≫ N₂) ◁ (aT ◁ (n2 ▷ L)) ⊗≫
            (N₁ ≫ N₂) ◁ (aT ◁ (sT ◁ n3)) ⊗≫ (N₁ ≫ N₂) ◁ (aT ◁ ((c1 ≫ c1') ▷ R₃)) ⊗≫
            pi ▷ (sT ≫ lT) ▷ R₃ ⊗≫ (a₂ ◁ (an' ▷ lT)) ▷ R₃ ⊗≫ (a₂ ◁ (tt ▷ (a₄ ≫ lT))) ▷ R₃ ⊗≫
            (a₂ ◁ (S₀ ◁ lam)) ▷ R₃ ⊗≫ 𝟙 _ := by
          rw [hc2, id_whiskerRight, whiskerLeft_id]; bicategory
      _ = 𝟙 _ ⊗≫ nr ▷ (a ≫ S ≫ L) ⊗≫ (N₁ ≫ N₂) ◁ (n1 ▷ (S ≫ L)) ⊗≫
            ((N₁ ≫ N₂ ≫ aT) ◁ ((α_ R₁ S L).inv ≫ n2 ▷ L ≫ (α_ sT R₂ L).hom ≫ sT ◁ n3) ≫
              pi ▷ (sT ≫ lT ≫ R₃)) ⊗≫
            (a₂ ◁ (an' ▷ lT)) ▷ R₃ ⊗≫ (a₂ ◁ (tt ▷ (a₄ ≫ lT))) ▷ R₃ ⊗≫ (a₂ ◁ (S₀ ◁ lam)) ▷ R₃ ⊗≫ 𝟙 _ := by
          rw [hc1, id_whiskerRight, whiskerLeft_id, whiskerLeft_id]; bicategory
      _ = 𝟙 _ ⊗≫ nr ▷ (a ≫ S ≫ L) ⊗≫ (N₁ ≫ N₂) ◁ (n1 ▷ (S ≫ L)) ⊗≫
            (pi ▷ (R₁ ≫ S ≫ L) ≫
              (a₂ ≫ a₃) ◁ ((α_ R₁ S L).inv ≫ n2 ▷ L ≫ (α_ sT R₂ L).hom ≫ sT ◁ n3)) ⊗≫
            (a₂ ◁ (an' ▷ lT)) ▷ R₃ ⊗≫ (a₂ ◁ (tt ▷ (a₄ ≫ lT))) ▷ R₃ ⊗≫ (a₂ ◁ (S₀ ◁ lam)) ▷ R₃ ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ nr ▷ (a ≫ S ≫ L) ⊗≫ (N₁ ≫ N₂) ◁ (n1 ▷ (S ≫ L)) ⊗≫ pi ▷ (R₁ ≫ S ≫ L) ⊗≫
            a₂ ◁ (a₃ ◁ (n2 ▷ L)) ⊗≫ a₂ ◁ ((a₃ ≫ sT) ◁ n3 ≫ an' ▷ (lT ≫ R₃)) ⊗≫
            a₂ ◁ (tt ▷ (a₄ ≫ lT ≫ R₃)) ⊗≫ a₂ ◁ (S₀ ◁ (lam ▷ R₃)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ nr ▷ (a ≫ S ≫ L) ⊗≫ (N₁ ≫ N₂) ◁ (n1 ▷ (S ≫ L)) ⊗≫ pi ▷ (R₁ ≫ S ≫ L) ⊗≫
            a₂ ◁ (a₃ ◁ (n2 ▷ L)) ⊗≫ a₂ ◁ (an' ▷ (R₂ ≫ L) ≫ (S' ≫ a₄) ◁ n3) ⊗≫
            a₂ ◁ (tt ▷ (a₄ ≫ lT ≫ R₃)) ⊗≫ a₂ ◁ (S₀ ◁ (lam ▷ R₃)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ nr ▷ (a ≫ S ≫ L) ⊗≫ (N₁ ≫ N₂) ◁ (n1 ▷ (S ≫ L)) ⊗≫ pi ▷ (R₁ ≫ S ≫ L) ⊗≫
            a₂ ◁ (a₃ ◁ (n2 ▷ L)) ⊗≫ a₂ ◁ (an' ▷ (R₂ ≫ L)) ⊗≫
            a₂ ◁ (S' ◁ (a₄ ◁ n3) ≫ tt ▷ (a₄ ≫ lT ≫ R₃)) ⊗≫ a₂ ◁ (S₀ ◁ (lam ▷ R₃)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ nr ▷ (a ≫ S ≫ L) ⊗≫ (N₁ ≫ N₂) ◁ (n1 ▷ (S ≫ L)) ⊗≫ pi ▷ (R₁ ≫ S ≫ L) ⊗≫
            a₂ ◁ (a₃ ◁ (n2 ▷ L)) ⊗≫ a₂ ◁ (an' ▷ (R₂ ≫ L)) ⊗≫
            a₂ ◁ (tt ▷ (a₄ ≫ R₂ ≫ L) ≫ S₀ ◁ (a₄ ◁ n3)) ⊗≫ a₂ ◁ (S₀ ◁ (lam ▷ R₃)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by
          bicategory

end GenericCore

set_option maxHeartbeats 1000000 in
/-- **The glue of (U-sink), core**: the three letter squares of `sinkBottomPast F R_r` — after (a-sink), (S-sink), (L-sink) and
the cancellation of the `ρ•`-pairs — pasted, equal the `ρ`-cocycle `nestRho`, the inverse naturality of `R` at the sink
(`runitNat_comp` twice) and `sinkRegroup F r I` read backwards (`sinkBottomPast_runit_core_aux`). -/
theorem sinkBottomPast_runit_core {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r : B) :
    compNat
      (whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit r)) (λ_ (assocInv y₁ y₂ r)).symm ≪≫
        compNat (nestRho y₁ y₂ r) (runitNat (assocInv y₁ y₂ r)).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ pentRev y₁ y₂ r (unitObj B)) (runit ((y₁ ⊗ y₂) ⊗ r)) ≪≫ α_ _ _ _)
      (compNat
        ((compNat (assocInvNat F (𝟙 r) (𝟙 (unitObj B))) (runitNat (F ⊗ₘ 𝟙 r))).symm ≪≫
          whiskerRightIso (tensorIdRight F r (unitObj B)) (assocInv (unitObj B) r (unitObj B) ≫ runit (unitObj B ⊗ r)))
        (α_ _ _ _ ≪≫ whiskerLeftIso (assocInv (unitObj B) r (unitObj B)) (runitNat (lunit r)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (leftTwoUnitorAssocInv r (unitObj B)) (runit r))) =
    whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit r)) (λ_ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)).symm ≪≫
      compNat (nestRho y₁ y₂ r) (runitNat (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)).symm ≪≫
      whiskerRightIso (sinkRegroup F r (unitObj B)).symm (runit r) := by
  rw [runitNat_comp, runitNat_comp]
  ext
  simp only [compNat, sinkRegroup, tensorRightComp₃, squarePaste, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom,
    Iso.symm_symm_eq, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight,
    id_whiskerRight]
  exact sinkBottomPast_runit_core_aux (nestRho y₁ y₂ r).hom (runitNat (assocInv y₁ y₂ r)).inv
    (pentRev y₁ y₂ r (unitObj B)).hom (runitNat (F ⊗ₘ 𝟙 r)).inv (assocInvNat F (𝟙 r) (𝟙 (unitObj B))).inv
    (tensorIdRight F r (unitObj B)).hom (runitNat (lunit r)).inv (leftTwoUnitorAssocInv r (unitObj B)).hom
    (tensorRightComp (F ⊗ₘ 𝟙 r) (lunit r) (unitObj B)).hom (tensorRightComp (F ⊗ₘ 𝟙 r) (lunit r) (unitObj B)).inv
    (tensorRightComp (assocInv y₁ y₂ r) ((F ⊗ₘ 𝟙 r) ≫ lunit r) (unitObj B)).hom
    (tensorRightComp (assocInv y₁ y₂ r) ((F ⊗ₘ 𝟙 r) ≫ lunit r) (unitObj B)).inv (Iso.hom_inv_id _) (Iso.hom_inv_id _)

/-- **(U-sink) The carry of a sink past the right unitor of its rest** is the regrouping at the empty rest pasted with the
`ρ`-cocycle of the nest and the naturality of `R` at the regrouped sink: `sinkBottomPast F (runit r) = (x ◁ λ⁻¹) ≪≫ compNat
(nestRho) (runitNat (a• ⊙ (F ⊗ U) ⊙ L_r))⁻¹ ≪≫ (sinkRegroup F r I)⁻¹ ▷ R_r`. The mirror of `srcBottomPast_runitInv`
(a0426, `UnitCarry`), letter by letter: `sinkBottomPast_eq_compNat`, the three letters `slotKappaInv_runit_eq` (a-sink),
`blockInterchange_sink_runit_eq` (S-sink), `lunitNat_runit_eq` (L-sink, by `leftTwoUnitor_rightTwoUnitor_loop r` of `UnitLoop`,
by name), the cancellation of the two `ρ•`-pairs (`compNat_cancel_mid'`) and `sinkBottomPast_runit_core`. Statement a7c52's
(`SinkUnit_stmt.lean`), verbatim; carries the one `sorryAx` of `UnitLoop` (DAG node `lem_lunit_inv_naturality_runit_inv`). -/
theorem sinkBottomPast_runit {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r : B) :
    sinkBottomPast F (runit r) =
      whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit r)) (λ_ _).symm ≪≫
        compNat (nestRho y₁ y₂ r) (runitNat (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)).symm ≪≫
        whiskerRightIso (sinkRegroup F r (unitObj B)).symm (runit r) := by
  rw [sinkBottomPast_eq_compNat, lunitNat_runit_eq, blockInterchange_sink_runit_eq, slotKappaInv_runit_eq]
  have e₁ : whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit r)) (λ_ (assocInv y₁ y₂ r)).symm ≪≫
      compNat (nestRho y₁ y₂ r) (runitNat (assocInv y₁ y₂ r)).symm ≪≫
      whiskerRightIso (α_ _ _ _ ≪≫ pentRev y₁ y₂ r (unitObj B)) (runit ((y₁ ⊗ y₂) ⊗ r)) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assocInv y₁ y₂ (r ⊗ unitObj B)) (rightTwoUnitorAssocInv (y₁ ⊗ y₂) r) =
    (whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit r)) (λ_ (assocInv y₁ y₂ r)).symm ≪≫
      compNat (nestRho y₁ y₂ r) (runitNat (assocInv y₁ y₂ r)).symm ≪≫
      whiskerRightIso (α_ _ _ _ ≪≫ pentRev y₁ y₂ r (unitObj B)) (runit ((y₁ ⊗ y₂) ⊗ r)) ≪≫ α_ _ _ _) ≪≫
      whiskerLeftIso (assocInv y₁ y₂ (r ⊗ unitObj B)) (rightTwoUnitorAssocInv (y₁ ⊗ y₂) r) := by
    simp only [Iso.trans_assoc]
  have e₂ : whiskerRightIso (rightTwoUnitorAssocInv (y₁ ⊗ y₂) r).symm (F ⊗ₘ 𝟙 r) ≪≫
      (compNat (assocInvNat F (𝟙 r) (𝟙 (unitObj B))) (runitNat (F ⊗ₘ 𝟙 r))).symm ≪≫
      whiskerLeftIso (F ⊗ₘ (𝟙 r ⊗ₘ 𝟙 (unitObj B))) (rightTwoUnitorAssocInv (unitObj B) r) ≪≫
      whiskerRightIso (tensorIdRight F r (unitObj B)) (𝟙 (unitObj B) ⊗ₘ runit r) =
    whiskerRightIso (rightTwoUnitorAssocInv (y₁ ⊗ y₂) r).symm (F ⊗ₘ 𝟙 r) ≪≫
      (((compNat (assocInvNat F (𝟙 r) (𝟙 (unitObj B))) (runitNat (F ⊗ₘ 𝟙 r))).symm ≪≫
        whiskerRightIso (tensorIdRight F r (unitObj B)) (assocInv (unitObj B) r (unitObj B) ≫ runit (unitObj B ⊗ r))) ≪≫
      whiskerLeftIso (F ⊗ₘ 𝟙 (r ⊗ unitObj B)) (rightTwoUnitorAssocInv (unitObj B) r)) := by
    rw [whiskerLeftIso_whiskerRightIso_exchange]
    simp only [Iso.trans_assoc]
  rw [e₂, ← compNat_whiskerRight, e₁, compNat_cancel_mid', compNat_cancel_mid', sinkBottomPast_runit_core]

/-- (U-sink) as a modification axiom: the letter `U ⊗ (U ⊗ R_r)` passing the sink `a• ⊙ (F ⊗ U) ⊙ L_r` by its carry
(bare word the sink, slot-side word the sink at the rest `r ⊗ I`) and passing the regrouped word `nest ⊙ (sink ⊗ U_I)`
by the `ρ`-cocycle and the naturality of `R` (bare word `𝟙 ⊙ sink`) are a modification with the left unitor on the bare
side and `sinkRegroup F r I` on the slot side — the form the unit layer of the slot opening consumes. -/
theorem sinkBottomPast_runit_isModif {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (r : B) :
    IsModif (sinkBottomPast F (runit r))
      (compNat (nestRho y₁ y₂ r) (runitNat (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)).symm)
      (λ_ (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r)).inv (sinkRegroup F r (unitObj B)).hom := by
  unfold IsModif
  rw [sinkBottomPast_runit]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    inv_hom_whiskerRight, Category.comp_id]

end MonoidalBicategory

end Cattrace
