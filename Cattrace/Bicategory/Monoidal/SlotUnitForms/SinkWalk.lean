import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseCore
import Cattrace.Bicategory.EquivalenceConjugation
import Cattrace.Bicategory.Monoidal.SlotUnitForms.CrossHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry

/-!
# The slot bricks at the closed slot, part `SinkWalk` (v3): the sink brick against a box, in the shape of the walk blocks

The side-B walk blocks `g1eBSq29Blk223`, `g1eBSq27Blk279` (G4's `gamma1_slot_eq_bridges`) are the hexagons of the sink
brick `sinkAcrossZF` (`BrickNatSink`) against a box `P` on its bundle: the brick before and after the box, the carries of
the sink past the box, and the two crossing words transported along the box. `sinkAcrossZ_isModif_strand` is that
hexagon in `IsModif` form with the tail strand `U_T`; the generated bridges write the transports as `Word.transport`,
whose letters carry the letterwise identities `U_{T₁} ⊗ U_{T₂}` of the tail and whose ends are merged by the unit
constraints `ι` of `⊗`. This part bridges the two:

* `IsModif.hex_of_compNat`: a modification between two horizontal pastings as a hexagon of `squarePaste`s (the shape
  `blockSquare_hom_of_squarePaste` takes);
* `assocInvNat_conj₃`, `assocNat_conj₃`, `whiskerNatRight_conj_strand`: the naturality of the letters `a•`, `a`, `− ⊗ U`
  in a strand, as conjugations of their squares;
* `sinkCrossL`, `sinkCrossR`: the two crossing words of the brick transported along a box `g` and a tail strand `t`;
  `transport_mergeT`, `transport_mergeT_bare`: the tail strand merged (`t ≅ U_T` telescoped through the letters);
* `sinkAcrossZ_hex`: the hexagon of the brick in the generated shape, for any box, bundle, tail and merges;
  `sinkCrossR_gen_eq`: its bare side as `sinkCrossR` at the merged tail (v2);
* (v2) `boxOverT_eq_sinkCrossR`: the library's box-across-crossing cell `boxOverT` (Fuse) is the bare crossing word
  `sinkCrossR` in the generated shape — its letters `boxOverTE`, `boxOverTE'` are the transports of `a•`, `a` with the
  unit constraints of `⊗` (`boxOverT_eq_core`, `boxOverTE_eq`, `boxOverTE'_eq`, the merges `boxMergeL_eq`,
  `boxMergeR_eq`); side B step 27's block has it on its bare side;
* (v3) `WalkForms`: `front_cell_comm_assoc` and `swap_rest_of'` — the far commutation of a cell with a cell two positions
  deeper (reassociated) and `swap_rest_of` in the distributed normal form, for the walk blocks in which a source passes
  events that swap among themselves (the right identity's side A, `g1eRASq1Blk14`).

The blocks' bodies identify G4's `Word.transport` cells with `sinkCrossL`/`sinkCrossR` (by unfolding both) and lift the
hexagon into the context by `tlComp₂₂_squarePaste_comm`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The hexagon of a modification between two horizontal pastings.** Squares `I₁`, `χ'` pasted horizontally and
`χ`, `I₂` pasted horizontally, with `Θ₂`, `Θ` identifying the composite letters, give the hexagon in `squarePaste` form
(the shape of `blockSquare_hom_of_squarePaste`): `I₁⁻¹ ▷ s₂`, then `χ` pasted over `Θ₂⁻¹`, equals `Θ⁻¹` pasted over
`χ'`, then `t₁' ◁ I₂⁻¹`. -/
theorem IsModif.hex_of_compNat {P Q R S T U V W : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} {s₁' : Q ⟶ V} {s₂' : V ⟶ S} {t₁' : P ⟶ W} {y₁' : W ⟶ V} {t₂' : W ⟶ U}
    {I₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {χ' : y₁ ≫ s₂ ≅ t₂ ≫ y} {χ : x ≫ s₁' ≅ t₁' ≫ y₁'} {I₂ : y₁' ≫ s₂' ≅ t₂' ≫ y}
    (Θ₂ : s₁' ≫ s₂' ≅ s₁ ≫ s₂) (Θ : t₁' ≫ t₂' ≅ t₁ ≫ t₂)
    (h : IsModif (MonoidalBicategory.compNat χ I₂) (MonoidalBicategory.compNat I₁ χ') Θ₂.hom Θ.hom) :
    whiskerRightIso I₁.symm s₂ ≪≫ MonoidalBicategory.squarePaste χ Θ₂.symm =
      MonoidalBicategory.squarePaste Θ.symm χ' ≪≫ whiskerLeftIso t₁' I₂.symm := by
  unfold IsModif at h
  simp only [compNat_hom, Category.assoc] at h
  have h' : t₁ ◁ χ'.hom =
      (α_ t₁ y₁ s₂).inv ≫ I₁.inv ▷ s₂ ≫ (α_ x s₁ s₂).hom ≫ x ◁ Θ₂.inv ≫ (α_ x s₁' s₂').inv ≫ χ.hom ▷ s₂' ≫
        (α_ t₁' y₁' s₂').hom ≫ t₁' ◁ I₂.hom ≫ (α_ t₁' t₂' y).inv ≫ Θ.hom ▷ y ≫ (α_ t₁ t₂ y).hom := by
    rw [← reassoc_of% h]
    simp only [whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, MonoidalBicategory.squarePaste_hom, Iso.symm_hom,
    Category.assoc]
  rw [h']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_hom_inv, Category.comp_id]

/-- The inverse of a left whiskering of an isomorphism. -/
theorem whiskerLeftIso_symm_eq {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (X : g ≅ h) :
    (whiskerLeftIso f X).symm = whiskerLeftIso f X.symm :=
  Iso.ext rfl

/-- The inverse of a right whiskering of an isomorphism. -/
theorem whiskerRightIso_symm_eq {a b c : C} {f g : a ⟶ b} (X : f ≅ g) (h : b ⟶ c) :
    (whiskerRightIso X h).symm = whiskerRightIso X.symm h :=
  Iso.ext rfl

end Generic

namespace MonoidalBicategory

section Letters

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The naturality square of `a•` at `(f, g, h)` conjugated by `φ : h ≅ h'` on its strands is that at `(f, g, h')`
(`assocInvNat_natural` at `(1, 1, φ)`). -/
theorem assocInvNat_conj₃ {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Z ⟶ Z'} (φ : h ≅ h') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) φ))))
          (assocInv X' Y' Z') ≪≫ assocInvNat f g h' =
      assocInvNat f g h ≪≫ whiskerLeftIso (assocInv X Y Z) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ⊗ₘ g)) φ)) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  have e := assocInvNat_natural (𝟙 f) (𝟙 g) φ.hom
  rw [map₂_mkHom_id_id] at e
  exact e

/-- The naturality square of `a` at `(f, g, h)` conjugated by `φ : h ≅ h'` on its strands is that at `(f, g, h')`
(`assocNat_natural` at `(1, 1, φ)`). -/
theorem assocNat_conj₃ {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Z ⟶ Z'} (φ : h ≅ h') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ⊗ₘ g)) φ)) (assoc X' Y' Z') ≪≫ assocNat f g h' =
      assocNat f g h ≪≫
        whiskerLeftIso (assoc X Y Z)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) φ)))) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  have e := assocNat_natural (𝟙 f) (𝟙 g) φ.hom
  rw [map₂_mkHom_id_id] at e
  exact e

/-- `whiskerNatRight n k` conjugated by `κ : k ≅ k'` on its strands is `whiskerNatRight n k'` (the naturality of the
idle strand `k` of a right whiskering; the twin of `whiskerNatRight_whiskerLeftIso` in the other slot). -/
theorem whiskerNatRight_conj_strand {X X' Y Y' : B} {x : X ⟶ X'} {s' : X' ⟶ Y'} {s : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ s' ≅ s ≫ y) {D D' : B} {k k' : D ⟶ D'} (κ : k ≅ k') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl x) κ)) (s' ⊗ₘ 𝟙 D') ≪≫ whiskerNatRight n k' =
      whiskerNatRight n k ≪≫ whiskerLeftIso (s ⊗ₘ 𝟙 D) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl y) κ)) := by
  rw [whiskerNatRight_eq_postNat, whiskerNatRight_eq_postNat, postNat_whiskerLeft, postNat_whiskerRight]
  congr 1
  ext
  all_goals
    simp only [Iso.trans_hom, Iso.prod_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom]
    simp

end Letters

section Chains

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- The six-letter crossing word of the sink brick on the bundle `y₁ ⊗ (y₂ ⊗ Z)` (the left side of `sinkAcrossZF`
between its nesting words), transported along a strand `g` on `Z` and a strand `t` on the tail `T`, with `nE`, `nE'` the
transports of the nesting words. At `t = U_T` it is the left square of `sinkAcrossZ_isModif_strand` without its sink
factor; at `t = U_{T₁} ⊗ U_{T₂}` it is the `Word.transport` of the generated bridges. -/
abbrev sinkCrossL (y₁ y₂ : B) {Z Z₂ W T T' Zn Zn₂ Zn' Zn'₂ : B} (g : Z ⟶ Z₂) (t : T ⟶ T') {E : Zn ⟶ Z ⊗ (W ⊗ T)}
    {E₂ : Zn₂ ⟶ Z₂ ⊗ (W ⊗ T')} {E' : Z ⊗ T ⟶ Zn'} {E'₂ : Z₂ ⊗ T' ⟶ Zn'₂} {gn : Zn ⟶ Zn₂} {gn' : Zn' ⟶ Zn'₂}
    (nE : gn ≫ E₂ ≅ E ≫ (g ⊗ₘ (𝟙 W ⊗ₘ t))) (nE' : (g ⊗ₘ t) ≫ E'₂ ≅ E' ≫ gn') :=
  compNat (compNat (compNat (compNat
        (whiskerNatLeft (𝟙 y₁) (compNat (whiskerNatLeft (𝟙 y₂) nE) (assocInvNat (𝟙 y₂) g (𝟙 W ⊗ₘ t))))
          (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 W ⊗ₘ t)))
        (assocInvNat (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (𝟙 W) t))
      (whiskerNatRight (braidNat (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (𝟙 W)) t))
    (compNat (assocNat (𝟙 W) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) t)
      (whiskerNatLeft (𝟙 W) (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) t)
        (whiskerNatLeft (𝟙 y₁) (compNat (assocNat (𝟙 y₂) g t) (whiskerNatLeft (𝟙 y₂) nE'))))))

/-- The four-letter crossing word of the sink brick on the bare bundle `Z` (the right side of `sinkAcrossZF` between
its nesting words), transported along `g`, `t`, `nE`, `nE'` as `sinkCrossL`. -/
abbrev sinkCrossR {Z Z₂ W T T' Zn Zn₂ Zn' Zn'₂ : B} (g : Z ⟶ Z₂) (t : T ⟶ T') {E : Zn ⟶ Z ⊗ (W ⊗ T)}
    {E₂ : Zn₂ ⟶ Z₂ ⊗ (W ⊗ T')} {E' : Z ⊗ T ⟶ Zn'} {E'₂ : Z₂ ⊗ T' ⟶ Zn'₂} {gn : Zn ⟶ Zn₂} {gn' : Zn' ⟶ Zn'₂}
    (nE : gn ≫ E₂ ≅ E ≫ (g ⊗ₘ (𝟙 W ⊗ₘ t))) (nE' : (g ⊗ₘ t) ≫ E'₂ ≅ E' ≫ gn') :=
  compNat (compNat (compNat nE (assocInvNat g (𝟙 W) t)) (whiskerNatRight (braidNat g (𝟙 W)) t))
    (compNat (assocNat (𝟙 W) g t) (whiskerNatLeft (𝟙 W) nE'))

/-- The head of `sinkCrossL` (the nesting word under `U_{y₁} ⊗ (U_{y₂} ⊗ −)` and the first `a•`) at the tail strand `t'`
with `nE` conjugated by `μ : t ≅ t'` is the head at `t` conjugated on its way out. -/
theorem sinkCrossHead_merge (y₁ y₂ : B) {Z Z₂ W T T' Zn Zn₂ : B} (g : Z ⟶ Z₂) {t t' : T ⟶ T'} (μ : t ≅ t')
    {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E₂ : Zn₂ ⟶ Z₂ ⊗ (W ⊗ T')} {gn : Zn ⟶ Zn₂} (nE : gn ≫ E₂ ≅ E ≫ (g ⊗ₘ (𝟙 W ⊗ₘ t))) :
    whiskerNatLeft (𝟙 y₁)
        (compNat (whiskerNatLeft (𝟙 y₂)
            (nE ≪≫ whiskerLeftIso E ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (tlWhisk W μ)))))
          (assocInvNat (𝟙 y₂) g (𝟙 W ⊗ₘ t'))) =
      whiskerNatLeft (𝟙 y₁) (compNat (whiskerNatLeft (𝟙 y₂) nE) (assocInvNat (𝟙 y₂) g (𝟙 W ⊗ₘ t))) ≪≫
        whiskerLeftIso (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ assocInv y₂ Z (W ⊗ T)))
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁))
            ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₂ ⊗ₘ g)) (tlWhisk W μ))))) := by
  rw [whiskerNatLeft_whiskerLeftIso, compNat_conj_middle, assocInvNat_conj₃, compNat_conj_last,
    whiskerNatLeft_whiskerLeftIso]

/-- The tail of `sinkCrossL` (the two last `a` and the nesting word under `U_{y₁} ⊗ (U_{y₂} ⊗ −)`) at the tail strand `t'`
with `nE'` conjugated by `μ : t ≅ t'`, conjugated on its way in, is the tail at `t`. -/
theorem sinkCrossTail_merge (y₁ y₂ : B) {Z Z₂ T T' Zn' Zn'₂ : B} (g : Z ⟶ Z₂) {t t' : T ⟶ T'} (μ : t ≅ t')
    {E' : Z ⊗ T ⟶ Zn'} {E'₂ : Z₂ ⊗ T' ⟶ Zn'₂} {gn' : Zn' ⟶ Zn'₂} (nE' : (g ⊗ₘ t) ≫ E'₂ ≅ E' ≫ gn') :
    whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g))) μ))
          (assoc y₁ (y₂ ⊗ Z₂) T' ≫ (𝟙 y₁ ⊗ₘ (assoc y₂ Z₂ T' ≫ (𝟙 y₂ ⊗ₘ E'₂)))) ≪≫
        compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) t')
          (whiskerNatLeft (𝟙 y₁) (compNat (assocNat (𝟙 y₂) g t')
            (whiskerNatLeft (𝟙 y₂)
              (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) μ)).symm E'₂ ≪≫ nE')))) =
      compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) t)
        (whiskerNatLeft (𝟙 y₁) (compNat (assocNat (𝟙 y₂) g t) (whiskerNatLeft (𝟙 y₂) nE'))) := by
  rw [← compNat_conj_first, assocNat_conj₃, compNat_conj_middle, ← whiskerNatLeft_whiskerRightIso,
    ← compNat_conj_first, assocNat_conj₃, compNat_conj_middle, ← whiskerNatLeft_whiskerRightIso,
    whiskerRightIso_symm_cancel]

/-- **The tail merge of the wide crossing word.** The six-letter word `sinkCrossL` at the tail strand `t'` with its
nesting transports conjugated by `μ : t ≅ t'` (on the way out of `nE`, on the way into `nE'`) is the word at the tail
strand `t`: the conjugation telescopes through the letters by their naturality in the tail (`assocInvNat_conj₃`,
`whiskerNatRight_conj_strand`, `assocNat_conj₃`). At `μ = ι_{T₁,T₂} : U_{T₁} ⊗ U_{T₂} ≅ U_{T₁⊗T₂}` this identifies the
`Word.transport` of a generated bridge, whose letters carry the letterwise identities, with the square of
`sinkAcrossZ_isModif_strand`, whose letters carry `U_T`. -/
theorem transport_mergeT (y₁ y₂ : B) {Z Z₂ W T T' Zn Zn₂ Zn' Zn'₂ : B} (g : Z ⟶ Z₂) {t t' : T ⟶ T'} (μ : t ≅ t')
    {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E₂ : Zn₂ ⟶ Z₂ ⊗ (W ⊗ T')} {E' : Z ⊗ T ⟶ Zn'} {E'₂ : Z₂ ⊗ T' ⟶ Zn'₂} {gn : Zn ⟶ Zn₂}
    {gn' : Zn' ⟶ Zn'₂} (nE : gn ≫ E₂ ≅ E ≫ (g ⊗ₘ (𝟙 W ⊗ₘ t))) (nE' : (g ⊗ₘ t) ≫ E'₂ ≅ E' ≫ gn') :
    sinkCrossL y₁ y₂ g t' (nE ≪≫ whiskerLeftIso E ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (tlWhisk W μ))))
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) μ)).symm E'₂ ≪≫ nE') =
      sinkCrossL y₁ y₂ g t nE nE' := by
  unfold sinkCrossL
  rw [sinkCrossHead_merge, compNat_conj_middle, assocInvNat_conj₃, compNat_conj_last, compNat_conj_middle,
    assocInvNat_conj₃, compNat_conj_last, compNat_conj_middle, whiskerNatRight_conj_strand, compNat_conj_last,
    compNat_conj_middle, ← compNat_conj_first, assocNat_conj₃, compNat_conj_middle,
    ← whiskerNatLeft_whiskerRightIso, sinkCrossTail_merge]

/-- `transport_mergeT` for the narrow crossing word `sinkCrossR`. -/
theorem transport_mergeT_bare {Z Z₂ W T T' Zn Zn₂ Zn' Zn'₂ : B} (g : Z ⟶ Z₂) {t t' : T ⟶ T'} (μ : t ≅ t')
    {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E₂ : Zn₂ ⟶ Z₂ ⊗ (W ⊗ T')} {E' : Z ⊗ T ⟶ Zn'} {E'₂ : Z₂ ⊗ T' ⟶ Zn'₂} {gn : Zn ⟶ Zn₂}
    {gn' : Zn' ⟶ Zn'₂} (nE : gn ≫ E₂ ≅ E ≫ (g ⊗ₘ (𝟙 W ⊗ₘ t))) (nE' : (g ⊗ₘ t) ≫ E'₂ ≅ E' ≫ gn') :
    sinkCrossR g t' (nE ≪≫ whiskerLeftIso E ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (tlWhisk W μ))))
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) μ)).symm E'₂ ≪≫ nE') =
      sinkCrossR g t nE nE' := by
  unfold sinkCrossR
  rw [compNat_conj_middle, assocInvNat_conj₃, compNat_conj_last, compNat_conj_middle, whiskerNatRight_conj_strand,
    compNat_conj_last, compNat_conj_middle, ← compNat_conj_first, assocNat_conj₃, compNat_conj_middle,
    ← whiskerNatLeft_whiskerRightIso, whiskerRightIso_symm_cancel]

end Chains

section Hex

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- **The hexagon of the sink brick against a box on its bundle, in the shape of the generated bridges.** The brick
`sinkAcrossZF` at `Z` and at `Z₂`, the carries of the sink past the box (`sinkBottomPast F gn` before, `U_W ⊗
sinkBottomPast F gn'` after) and the two crossing words transported along the box: on the wide side `sinkCrossL` and on
the bare side `sinkCrossR`, both at a tail strand `t` with `μ : t ≅ U_T` (the letterwise identity of the tail, merged by
`ι`) and conjugated by the merges `m`, `m'` of the box's rest on their way in and out — the shape of G4's
`Word.transport` bridges `whiskerLeftIso _ (merge) ≪≫ (transport).symm ≪≫ whiskerRightIso (merge).symm _`. The hexagon
is `sinkAcrossZ_isModif_strand` (`IsModif.hex_of_compNat`) with the tails merged by `transport_mergeT` and the end
merges absorbed into the nesting transports. -/
theorem sinkAcrossZ_hex {y₁ y₂ Z Z₂ W T Zn Zn₂ Zn' Zn'₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : Z ⟶ Z₂) {t : T ⟶ T}
    (μ : t ≅ 𝟙 T) {gn gnt : Zn ⟶ Zn₂} (m : gn ≅ gnt) {gn' gnt' : Zn' ⟶ Zn'₂} (m' : gn' ≅ gnt')
    {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E₂ : Zn₂ ⟶ Z₂ ⊗ (W ⊗ T)} {E' : Z ⊗ T ⟶ Zn'} {E'₂ : Z₂ ⊗ T ⟶ Zn'₂}
    (nEt : gnt ≫ E₂ ≅ E ≫ (g ⊗ₘ (𝟙 W ⊗ₘ t))) (nE't : (g ⊗ₘ t) ≫ E'₂ ≅ E' ≫ gnt') :
    whiskerRightIso (sinkBottomPast F gn).symm _ ≪≫
        squarePaste
          (whiskerLeftIso _ (tlWhisk W (tlWhisk y₁ (tlWhisk y₂ m'))) ≪≫ (sinkCrossL y₁ y₂ g t nEt nE't).symm ≪≫
            whiskerRightIso (tlWhisk y₁ (tlWhisk y₂ m)).symm _).symm
          (sinkAcrossZF F Z₂ W T E₂ E'₂).symm =
      squarePaste (sinkAcrossZF F Z W T E E').symm
          (whiskerLeftIso _ (tlWhisk W m') ≪≫ (sinkCrossR g t nEt nE't).symm ≪≫ whiskerRightIso m.symm _).symm ≪≫
        whiskerLeftIso _ (whiskerNatLeft (𝟙 W) (sinkBottomPast F gn')).symm := by
  have h := sinkAcrossZ_isModif_strand F g gn gn'
    (whiskerRightIso m E₂ ≪≫
      (nEt ≪≫ whiskerLeftIso E ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (tlWhisk W μ)))))
    ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) μ)).symm E'₂ ≪≫ nE't) ≪≫
      whiskerLeftIso E' m'.symm)
  have hx := IsModif.hex_of_compNat (sinkAcrossZF F Z₂ W T E₂ E'₂) (sinkAcrossZF F Z W T E E') h
  have e₁ : (whiskerLeftIso _ (tlWhisk W (tlWhisk y₁ (tlWhisk y₂ m'))) ≪≫ (sinkCrossL y₁ y₂ g t nEt nE't).symm ≪≫
        whiskerRightIso (tlWhisk y₁ (tlWhisk y₂ m)).symm _).symm =
      sinkCrossL y₁ y₂ g (𝟙 T)
        (whiskerRightIso m E₂ ≪≫
          (nEt ≪≫ whiskerLeftIso E ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (tlWhisk W μ)))))
        ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) μ)).symm E'₂ ≪≫ nE't) ≪≫
          whiskerLeftIso E' m'.symm) := by
    rw [Iso.trans_symm, Iso.trans_symm, Iso.trans_assoc, Iso.symm_symm_eq, whiskerRightIso_symm_eq, Iso.symm_symm_eq,
      whiskerLeftIso_symm_eq, ← tlWhisk_symm, ← tlWhisk_symm, ← tlWhisk_symm, ← transport_mergeT y₁ y₂ g μ nEt nE't]
    unfold sinkCrossL
    rw [← compNat_conj_last, ← compNat_conj_last, ← whiskerNatLeft_whiskerLeftIso, ← compNat_conj_last,
      ← whiskerNatLeft_whiskerLeftIso, ← compNat_conj_last, ← whiskerNatLeft_whiskerLeftIso,
      ← compNat_conj_first, ← compNat_conj_first, ← compNat_conj_first, ← compNat_conj_first,
      ← whiskerNatLeft_whiskerRightIso, ← compNat_conj_first, ← whiskerNatLeft_whiskerRightIso]
  have e₂ : (whiskerLeftIso _ (tlWhisk W m') ≪≫ (sinkCrossR g t nEt nE't).symm ≪≫ whiskerRightIso m.symm _).symm =
      sinkCrossR g (𝟙 T)
        (whiskerRightIso m E₂ ≪≫
          (nEt ≪≫ whiskerLeftIso E ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (tlWhisk W μ)))))
        ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) μ)).symm E'₂ ≪≫ nE't) ≪≫
          whiskerLeftIso E' m'.symm) := by
    rw [Iso.trans_symm, Iso.trans_symm, Iso.trans_assoc, Iso.symm_symm_eq, whiskerRightIso_symm_eq, Iso.symm_symm_eq,
      whiskerLeftIso_symm_eq, ← tlWhisk_symm, ← transport_mergeT_bare g μ nEt nE't]
    unfold sinkCrossR
    rw [← compNat_conj_last, ← compNat_conj_last, ← whiskerNatLeft_whiskerLeftIso,
      ← compNat_conj_first, ← compNat_conj_first, ← compNat_conj_first]
  rw [e₁, e₂]
  exact hx

/-- The bare side of the generated bridges — `sinkCrossR` at a letterwise tail `t`, conjugated by the merges `m`, `m'` of
the box's rest on its way in and out — as `sinkCrossR` at the merged tail `U_T` with the merges absorbed into the nesting
transports (the bare-side half of `sinkAcrossZ_hex`'s proof). -/
theorem sinkCrossR_gen_eq {Z Z₂ W T Zn Zn₂ Zn' Zn'₂ : B} (g : Z ⟶ Z₂) {t : T ⟶ T} (μ : t ≅ 𝟙 T)
    {gn gnt : Zn ⟶ Zn₂} (m : gn ≅ gnt) {gn' gnt' : Zn' ⟶ Zn'₂} (m' : gn' ≅ gnt')
    {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E₂ : Zn₂ ⟶ Z₂ ⊗ (W ⊗ T)} {E' : Z ⊗ T ⟶ Zn'} {E'₂ : Z₂ ⊗ T ⟶ Zn'₂}
    (nEt : gnt ≫ E₂ ≅ E ≫ (g ⊗ₘ (𝟙 W ⊗ₘ t))) (nE't : (g ⊗ₘ t) ≫ E'₂ ≅ E' ≫ gnt') :
    (whiskerLeftIso _ (tlWhisk W m') ≪≫ (sinkCrossR g t nEt nE't).symm ≪≫ whiskerRightIso m.symm _).symm =
      sinkCrossR g (𝟙 T)
        (whiskerRightIso m E₂ ≪≫
          (nEt ≪≫ whiskerLeftIso E ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) (tlWhisk W μ)))))
        ((whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl g) μ)).symm E'₂ ≪≫ nE't) ≪≫
          whiskerLeftIso E' m'.symm) := by
  rw [Iso.trans_symm, Iso.trans_symm, Iso.trans_assoc, Iso.symm_symm_eq, whiskerRightIso_symm_eq, Iso.symm_symm_eq,
    whiskerLeftIso_symm_eq, ← tlWhisk_symm, ← transport_mergeT_bare g μ nEt nE't]
  unfold sinkCrossR
  rw [← compNat_conj_last, ← compNat_conj_last, ← whiskerNatLeft_whiskerLeftIso,
    ← compNat_conj_first, ← compNat_conj_first, ← compNat_conj_first]

end Hex

section BoxOverT

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- The first letter of `boxOverT` read as a square of the nesting letter `a•_{y₁,y₂,z⊗T}`: the box lowered onto the
pair (`slotBoxLower⁻¹`), the cancellation `a ⊙ a• ≅ U` of the slot's top (`assocUnit⁻¹`), the unit constraint of the
tail (`tensorIdRight⁻¹`). -/
def boxOverTE {y₁ y₂ : B} (P : y₁ ⟶ y₁) (z T : B) :
    (P ⊗ₘ 𝟙 (y₂ ⊗ (z ⊗ T))) ≫ assocInv y₁ y₂ (z ⊗ T) ≅
      assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ (𝟙 z ⊗ₘ 𝟙 T)) :=
  whiskerRightIso (slotBoxLower P (z ⊗ T)).symm (assocInv y₁ y₂ (z ⊗ T)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv y₁ y₂ (z ⊗ T))
      (α_ _ _ _ ≪≫ whiskerLeftIso ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T)) (assocUnit y₁ y₂ (z ⊗ T)).symm ≪≫ ρ_ _ ≪≫
        (tensorIdRight (P ⊗ₘ 𝟙 y₂) z T).symm)

/-- The last letter of `boxOverT` read as a square of the nesting letter `a_{y₁,y₂,T}`: the regrouping of the slot's
bottom (`assocUnit`) and the box lowered back onto its strand (`slotBoxLower`). -/
def boxOverTE' {y₁ y₂ : B} (P : y₁ ⟶ y₁) (T : B) :
    ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T ≅ assoc y₁ y₂ T ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T)) :=
  ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ T) (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≪≫ α_ _ _ _) ≪≫
    whiskerLeftIso (assoc y₁ y₂ T) (slotBoxLower P T)

/-- **`boxOverT` is the bare crossing word of the sink brick transported along the box**: `boxOverT P z T` is
`sinkCrossR` at the box `P ⊗ U_{y₂}`, tail `U_T`, with the nesting letters `a•`, `a` transported by `boxOverTE`,
`boxOverTE'` (`slotOverT_eq_core`; the braid letter by `braidPass_inv_eq`, the regrouping by `whiskerNatLeft_id_eq`). -/
theorem boxOverT_eq_core {y₁ y₂ : B} (P : y₁ ⟶ y₁) (z T : B) :
    boxOverT P z T = sinkCrossR (P ⊗ₘ 𝟙 y₂) (𝟙 T) (boxOverTE P z T) (boxOverTE' P T) := by
  have e : whiskerNatLeft (𝟙 z) (boxOverTE' P T) =
      tlComp₂₂ z ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ T) (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ≪≫
          α_ _ _ _) ≪≫
        whiskerLeftIso (𝟙 z ⊗ₘ assoc y₁ y₂ T) (tlWhisk z (slotBoxLower P T)) := by
    rw [boxOverTE', whiskerNatLeft_whiskerLeftIso, whiskerNatLeft_id_eq]
  unfold sinkCrossR
  rw [e, boxOverT, slotOverT_eq_core]
  ext
  simp only [boxOverTE, corePass, assocInvPass, assocPass, squarePaste, compNat, bicategoricalIsoComp, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, braidPass_inv_eq, trComp₂₂_eq_whiskerNatRight,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- The first letter of `boxOverT` is `a•` transported along `(P, U, U_z ⊗ U_T)` with the unit constraints of `⊗` on its
way in (the box's rest `U_{y₂ ⊗ (z ⊗ T)}` split to `U_{y₂} ⊗ (U_z ⊗ U_T)`): `slotBoxLower`'s counit against the slot's
unit by the triangle identity of `a ⊣ a•`, two interchanges, `assocInvNat_natural` at the tail's unit constraint. -/
theorem boxOverTE_eq {y₁ y₂ : B} (P : y₁ ⟶ y₁) (z T : B) :
    boxOverTE P z T =
      whiskerRightIso ((tensorIdRight P y₂ (z ⊗ T)).symm ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (tlWhisk y₂ ((tensorFun B).mapId (z, T)).symm)))
        (assocInv y₁ y₂ (z ⊗ T)) ≪≫ assocInvNat P (𝟙 y₂) (𝟙 z ⊗ₘ 𝟙 T) := by
  have t : (assocCounit y₁ y₂ (z ⊗ T)).inv ▷ assocInv y₁ y₂ (z ⊗ T) ≫ (α_ _ _ _).hom ≫
        assocInv y₁ y₂ (z ⊗ T) ◁ (assocUnit y₁ y₂ (z ⊗ T)).inv =
      (λ_ (assocInv y₁ y₂ (z ⊗ T))).hom ≫ (ρ_ (assocInv y₁ y₂ (z ⊗ T))).inv :=
    CategoryTheory.Bicategory.Equivalence.right_triangle_inv ((assocEquiv B).app (y₁, y₂, z ⊗ T))
  have nat : (tensorFun B).map₂ (𝟙 P ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 y₂) ×ₘ ((tensorFun B).mapId (z, T)).inv)) ▷
        assocInv y₁ y₂ (z ⊗ T) ≫ (assocInvNat P (𝟙 y₂) (𝟙 z ⊗ₘ 𝟙 T)).hom =
      (assocInvNat P (𝟙 y₂) (𝟙 (z ⊗ T))).hom ≫
        assocInv y₁ y₂ (z ⊗ T) ◁ (tensorFun B).map₂ (𝟙 (P ⊗ₘ 𝟙 y₂) ×ₘ ((tensorFun B).mapId (z, T)).inv) := by
    have h := assocInvNat_natural (𝟙 P) (𝟙 (𝟙 y₂)) ((tensorFun B).mapId (z, T)).inv
    rw [map₂_mkHom_id_id] at h
    exact h
  ext
  simp only [boxOverTE, slotBoxLower, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.right_iso, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, tensorIdRight, tlWhisk, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]
  rw [nat]
  calc _ = 𝟙 ((P ⊗ₘ 𝟙 (y₂ ⊗ (z ⊗ T))) ≫ assocInv y₁ y₂ (z ⊗ T)) ⊗≫
          ((P ⊗ₘ 𝟙 (y₂ ⊗ (z ⊗ T))) ◁ (assocCounit y₁ y₂ (z ⊗ T)).inv ≫
            (tensorFun B).map₂ (𝟙 P ×ₘ ((tensorFun B).mapId (y₂, z ⊗ T)).inv) ▷
              (assocInv y₁ y₂ (z ⊗ T) ≫ assoc y₁ y₂ (z ⊗ T))) ▷ assocInv y₁ y₂ (z ⊗ T) ⊗≫
          ((assocInvNat P (𝟙 y₂) (𝟙 (z ⊗ T))).hom ▷ (assoc y₁ y₂ (z ⊗ T) ≫ assocInv y₁ y₂ (z ⊗ T)) ≫
            (assocInv y₁ y₂ (z ⊗ T) ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 (z ⊗ T))) ◁ (assocUnit y₁ y₂ (z ⊗ T)).inv) ⊗≫
          assocInv y₁ y₂ (z ⊗ T) ◁ (tensorFun B).map₂ (𝟙 (P ⊗ₘ 𝟙 y₂) ×ₘ ((tensorFun B).mapId (z, T)).inv) := by
        bicategory
    _ = 𝟙 ((P ⊗ₘ 𝟙 (y₂ ⊗ (z ⊗ T))) ≫ assocInv y₁ y₂ (z ⊗ T)) ⊗≫
          ((tensorFun B).map₂ (𝟙 P ×ₘ ((tensorFun B).mapId (y₂, z ⊗ T)).inv) ▷ 𝟙 _ ≫
            (P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 (z ⊗ T))) ◁ (assocCounit y₁ y₂ (z ⊗ T)).inv) ▷ assocInv y₁ y₂ (z ⊗ T) ⊗≫
          (((P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 (z ⊗ T))) ≫ assocInv y₁ y₂ (z ⊗ T)) ◁ (assocUnit y₁ y₂ (z ⊗ T)).inv ≫
            (assocInvNat P (𝟙 y₂) (𝟙 (z ⊗ T))).hom ▷ 𝟙 _) ⊗≫
          assocInv y₁ y₂ (z ⊗ T) ◁ (tensorFun B).map₂ (𝟙 (P ⊗ₘ 𝟙 y₂) ×ₘ ((tensorFun B).mapId (z, T)).inv) := by
        rw [whisker_exchange, ← whisker_exchange (assocInvNat P (𝟙 y₂) (𝟙 (z ⊗ T))).hom (assocUnit y₁ y₂ (z ⊗ T)).inv]
        rfl
    _ = (tensorFun B).map₂ (𝟙 P ×ₘ ((tensorFun B).mapId (y₂, z ⊗ T)).inv) ▷ assocInv y₁ y₂ (z ⊗ T) ⊗≫
          (P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((assocCounit y₁ y₂ (z ⊗ T)).inv ▷ assocInv y₁ y₂ (z ⊗ T) ≫ (α_ _ _ _).hom ≫
            assocInv y₁ y₂ (z ⊗ T) ◁ (assocUnit y₁ y₂ (z ⊗ T)).inv) ⊗≫
          (assocInvNat P (𝟙 y₂) (𝟙 (z ⊗ T))).hom ⊗≫
          assocInv y₁ y₂ (z ⊗ T) ◁ (tensorFun B).map₂ (𝟙 (P ⊗ₘ 𝟙 y₂) ×ₘ ((tensorFun B).mapId (z, T)).inv) := by
        bicategory
    _ = (tensorFun B).map₂ (𝟙 P ×ₘ ((tensorFun B).mapId (y₂, z ⊗ T)).inv) ▷ assocInv y₁ y₂ (z ⊗ T) ⊗≫
          (P ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 (z ⊗ T))) ◁ ((λ_ (assocInv y₁ y₂ (z ⊗ T))).hom ≫ (ρ_ (assocInv y₁ y₂ (z ⊗ T))).inv) ⊗≫
          (assocInvNat P (𝟙 y₂) (𝟙 (z ⊗ T))).hom ⊗≫
          assocInv y₁ y₂ (z ⊗ T) ◁ (tensorFun B).map₂ (𝟙 (P ⊗ₘ 𝟙 y₂) ×ₘ ((tensorFun B).mapId (z, T)).inv) := by
        rw [t]
    _ = _ := by bicategory

/-- The last letter of `boxOverT` is `a` transported along `(P, U, U_T)` with the unit constraint of `⊗` on its way out
(the box's rest `U_{y₂} ⊗ U_T` merged to `U_{y₂ ⊗ T}`): the slot's unit against `slotBoxLower`'s counit by the triangle
identity, `assocUnit_isModif` relating `a`'s and `a•`'s transports, one interchange. -/
theorem boxOverTE'_eq {y₁ y₂ : B} (P : y₁ ⟶ y₁) (T : B) :
    boxOverTE' P T = assocNat P (𝟙 y₂) (𝟙 T) ≪≫ whiskerLeftIso (assoc y₁ y₂ T) (tensorIdRight P y₂ T) := by
  have t : (assocUnit y₁ y₂ T).hom ▷ assoc y₁ y₂ T ⊗≫ assoc y₁ y₂ T ◁ (assocCounit y₁ y₂ T).hom =
      (λ_ (assoc y₁ y₂ T)).hom ≫ (ρ_ (assoc y₁ y₂ T)).inv :=
    ((assocEquiv B).app (y₁, y₂, T)).left_triangle_hom
  have u := assocUnit_isModif P (𝟙 y₂) (𝟙 T)
  unfold IsModif at u
  simp only [compNat_hom, idNat_hom, Category.assoc] at u
  have u' : (assocUnit y₁ y₂ T).hom ▷ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ◁ (assocUnit y₁ y₂ T).hom ≫ (α_ _ _ _).inv ≫
        (assocNat P (𝟙 y₂) (𝟙 T)).hom ▷ assocInv y₁ y₂ T ≫ (α_ _ _ _).hom ≫
        assoc y₁ y₂ T ◁ (assocInvNat P (𝟙 y₂) (𝟙 T)).hom ≫ (α_ _ _ _).inv := by
    rw [u, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  ext
  simp only [boxOverTE', slotBoxLower, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.right_iso, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]
  calc _ = 𝟙 (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ⊗≫
          ((assocUnit y₁ y₂ T).hom ▷ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T)) ▷ assoc y₁ y₂ T ⊗≫
          assoc y₁ y₂ T ◁ ((assocInvNat P (𝟙 y₂) (𝟙 T)).inv ▷ assoc y₁ y₂ T) ⊗≫
          assoc y₁ y₂ T ◁ (((tensorIdRight P y₂ T).hom ▷ assocInv y₁ y₂ T) ▷ assoc y₁ y₂ T) ⊗≫
          assoc y₁ y₂ T ◁ ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ◁ (assocCounit y₁ y₂ T).hom) ⊗≫
          𝟙 (assoc y₁ y₂ T ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) := by
        bicategory
    _ = 𝟙 (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ⊗≫
          ((λ_ _).hom ≫ (ρ_ _).inv ≫ ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ◁ (assocUnit y₁ y₂ T).hom ≫ (α_ _ _ _).inv ≫
            (assocNat P (𝟙 y₂) (𝟙 T)).hom ▷ assocInv y₁ y₂ T ≫ (α_ _ _ _).hom ≫
            assoc y₁ y₂ T ◁ (assocInvNat P (𝟙 y₂) (𝟙 T)).hom ≫ (α_ _ _ _).inv) ▷ assoc y₁ y₂ T ⊗≫
          assoc y₁ y₂ T ◁ ((assocInvNat P (𝟙 y₂) (𝟙 T)).inv ▷ assoc y₁ y₂ T) ⊗≫
          assoc y₁ y₂ T ◁ (((tensorIdRight P y₂ T).hom ▷ assocInv y₁ y₂ T) ▷ assoc y₁ y₂ T) ⊗≫
          assoc y₁ y₂ T ◁ ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ◁ (assocCounit y₁ y₂ T).hom) ⊗≫
          𝟙 (assoc y₁ y₂ T ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) := by
        rw [u']
    _ = 𝟙 (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ⊗≫
          (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ◁ (assocUnit y₁ y₂ T).hom) ▷ assoc y₁ y₂ T ⊗≫
          ((assocNat P (𝟙 y₂) (𝟙 T)).hom ▷ assocInv y₁ y₂ T) ▷ assoc y₁ y₂ T ⊗≫
          assoc y₁ y₂ T ◁ (((assocInvNat P (𝟙 y₂) (𝟙 T)).hom ≫ (assocInvNat P (𝟙 y₂) (𝟙 T)).inv) ▷ assoc y₁ y₂ T) ⊗≫
          assoc y₁ y₂ T ◁ (((tensorIdRight P y₂ T).hom ▷ assocInv y₁ y₂ T) ▷ assoc y₁ y₂ T) ⊗≫
          assoc y₁ y₂ T ◁ ((P ⊗ₘ 𝟙 (y₂ ⊗ T)) ◁ (assocCounit y₁ y₂ T).hom) ⊗≫
          𝟙 (assoc y₁ y₂ T ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) := by
        bicategory
    _ = 𝟙 (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ⊗≫
          (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ◁ (assocUnit y₁ y₂ T).hom) ▷ assoc y₁ y₂ T ⊗≫
          (((assocNat P (𝟙 y₂) (𝟙 T)).hom ≫ assoc y₁ y₂ T ◁ (tensorIdRight P y₂ T).hom) ▷
              (assocInv y₁ y₂ T ≫ assoc y₁ y₂ T) ≫
            (assoc y₁ y₂ T ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) ◁ (assocCounit y₁ y₂ T).hom) ⊗≫
          𝟙 (assoc y₁ y₂ T ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) := by
        rw [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
        bicategory
    _ = 𝟙 (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ⊗≫
          (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ◁ (assocUnit y₁ y₂ T).hom) ▷ assoc y₁ y₂ T ⊗≫
          ((((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ◁ (assocCounit y₁ y₂ T).hom ≫
            ((assocNat P (𝟙 y₂) (𝟙 T)).hom ≫ assoc y₁ y₂ T ◁ (tensorIdRight P y₂ T).hom) ▷ 𝟙 _) ⊗≫
          𝟙 (assoc y₁ y₂ T ≫ (P ⊗ₘ 𝟙 (y₂ ⊗ T))) := by
        rw [← whisker_exchange ((assocNat P (𝟙 y₂) (𝟙 T)).hom ≫ assoc y₁ y₂ T ◁ (tensorIdRight P y₂ T).hom)
          (assocCounit y₁ y₂ T).hom]
    _ = 𝟙 (((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T) ⊗≫
          ((P ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T) ◁ ((assocUnit y₁ y₂ T).hom ▷ assoc y₁ y₂ T ⊗≫ assoc y₁ y₂ T ◁ (assocCounit y₁ y₂ T).hom) ⊗≫
          ((assocNat P (𝟙 y₂) (𝟙 T)).hom ≫ assoc y₁ y₂ T ◁ (tensorIdRight P y₂ T).hom) := by
        bicategory
    _ = _ := by rw [t]; bicategory

/-- The box's rest `U_{y₂ ⊗ (z ⊗ T)}` split letterwise (`ι⁻¹`, `U ⊗ ι⁻¹`, `U ⊗ (U ⊗ μ⁻¹)`) and the tail merged back
(`U ⊗ (U ⊗ μ)`) is the split to `U_{y₂} ⊗ (U_z ⊗ U_T)`. -/
theorem boxMergeL_eq {y₁ y₂ : B} (P : y₁ ⟶ y₁) (z : B) {T : B} {t : T ⟶ T} (μ : t ≅ 𝟙 T) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (y₂, z ⊗ T)).symm ≪≫
        tlWhisk y₂ (((tensorFun B).mapId (z, T)).symm ≪≫ tlWhisk z μ.symm))) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (tlWhisk y₂ (tlWhisk z μ))) =
    (tensorIdRight P y₂ (z ⊗ T)).symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (tlWhisk y₂ ((tensorFun B).mapId (z, T)).symm)) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, tlWhisk, tensorIdRight]
  rw [map₂_id_mkHom_comp, Category.assoc, map₂_id_mkHom_comp, Category.assoc, map₂_id_mkHom_comp, Iso.inv_hom_id,
    map₂_mkHom_id_id]
  erw [Category.comp_id]
  rw [map₂_id_mkHom_comp]

/-- The box's rest `U_{y₂ ⊗ T}` split letterwise (`ι⁻¹`, `U ⊗ μ⁻¹`) and the tail merged back (`U ⊗ μ`) is `ι⁻¹`. -/
theorem boxMergeR_eq {y₁ y₂ : B} (P : y₁ ⟶ y₁) {T : B} {t : T ⟶ T} (μ : t ≅ 𝟙 T) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (y₂, T)).symm ≪≫ tlWhisk y₂ μ.symm)) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (tlWhisk y₂ μ)) = (tensorIdRight P y₂ T).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, tlWhisk, tensorIdRight]
  rw [map₂_id_mkHom_comp, Category.assoc, map₂_id_mkHom_comp, Iso.inv_hom_id, map₂_mkHom_id_id]
  erw [Category.comp_id]

/-- **`boxOverT` in the shape of the generated bridges**: the library's box-across-crossing cell `boxOverT P z T`
(Fuse.lean) is the bare crossing word `sinkCrossR` of the sink brick at the box `P ⊗ U_{y₂}`, letterwise tail `t`
(`μ : t ≅ U_T` its merge), with the nesting transports `a•_{(P,U,U_z ⊗ t)}`, `a_{(P,U,t)}` and the merges of the box's rest
on its way in and out — G4's cell shape `whiskerLeftIso _ (merge) ≪≫ (chain).symm ≪≫ whiskerRightIso (merge).symm _`
(`boxOverT_eq_core`, `boxOverTE_eq`, `boxOverTE'_eq`, the merges `boxMergeL_eq`, `boxMergeR_eq`). -/
theorem boxOverT_eq_sinkCrossR {y₁ y₂ : B} (P : y₁ ⟶ y₁) (z : B) {T : B} {t : T ⟶ T} (μ : t ≅ 𝟙 T) :
    boxOverT P z T =
      (whiskerLeftIso _ (tlWhisk z ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P)
            (((tensorFun B).mapId (y₂, T)).symm ≪≫ tlWhisk y₂ μ.symm)))) ≪≫
          (sinkCrossR (P ⊗ₘ 𝟙 y₂) t (assocInvNat P (𝟙 y₂) (𝟙 z ⊗ₘ t)) (assocNat P (𝟙 y₂) t)).symm ≪≫
          whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (y₂, z ⊗ T)).symm ≪≫
            tlWhisk y₂ (((tensorFun B).mapId (z, T)).symm ≪≫ tlWhisk z μ.symm)))).symm _).symm := by
  rw [sinkCrossR_gen_eq, boxOverT_eq_core, boxOverTE_eq, boxOverTE'_eq]
  have e1 : whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (y₂, z ⊗ T)).symm ≪≫
          tlWhisk y₂ (((tensorFun B).mapId (z, T)).symm ≪≫ tlWhisk z μ.symm)))) (assocInv y₁ y₂ (z ⊗ T)) ≪≫
        (assocInvNat P (𝟙 y₂) (𝟙 z ⊗ₘ t) ≪≫ whiskerLeftIso (assocInv y₁ y₂ (z ⊗ T))
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (P ⊗ₘ 𝟙 y₂)) (tlWhisk z μ)))) =
      whiskerRightIso ((tensorIdRight P y₂ (z ⊗ T)).symm ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (tlWhisk y₂ ((tensorFun B).mapId (z, T)).symm)))
        (assocInv y₁ y₂ (z ⊗ T)) ≪≫ assocInvNat P (𝟙 y₂) (𝟙 z ⊗ₘ 𝟙 T) := by
    rw [← assocInvNat_conj₃, ← Iso.trans_assoc, ← whiskerRightIso_trans', boxMergeL_eq]
  have c := assocNat_conj₃ P (𝟙 y₂) μ
  have c' : assocNat P (𝟙 y₂) t =
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (P ⊗ₘ 𝟙 y₂)) μ)) (assoc y₁ y₂ T) ≪≫
          assocNat P (𝟙 y₂) (𝟙 T)) ≪≫
        whiskerLeftIso (assoc y₁ y₂ T) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (tlWhisk y₂ μ))).symm := by
    rw [c, Iso.trans_assoc, ← whiskerLeftIso_symm_eq, Iso.self_symm_id, Iso.trans_refl]
  have e2 : (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (P ⊗ₘ 𝟙 y₂)) μ)).symm (assoc y₁ y₂ T) ≪≫
          assocNat P (𝟙 y₂) t) ≪≫
        whiskerLeftIso (assoc y₁ y₂ T) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P)
          (((tensorFun B).mapId (y₂, T)).symm ≪≫ tlWhisk y₂ μ.symm))).symm =
      assocNat P (𝟙 y₂) (𝟙 T) ≪≫ whiskerLeftIso (assoc y₁ y₂ T) (tensorIdRight P y₂ T) := by
    rw [c']
    simp only [Iso.trans_assoc]
    rw [← Iso.trans_assoc (whiskerRightIso _ (assoc y₁ y₂ T)), ← whiskerRightIso_trans', Iso.symm_self_id,
      whiskerRightIso_refl', Iso.refl_trans, ← whiskerLeftIso_trans', ← Iso.trans_symm, boxMergeR_eq, Iso.symm_symm_eq]
  rw [e1, e2]

end BoxOverT

section WalkForms

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

attribute [reassoc] front_cell_comm

/-- `swap_rest_of` with both sides written with the whiskerings distributed (the normal form of
`simp only [whiskerLeft_comp, Category.assoc]`), for rewriting inside a walk goal in that form. -/
theorem swap_rest_of' {X R' R'' R₁ P Q Q' Q₁ T : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (MonoidalBicategory.squarePaste C₁' C₂').hom =
      (MonoidalBicategory.squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) :
    (α_ _ _ _).inv ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom ≫ F₁' ◁ (α_ _ _ _).inv ≫ F₁' ◁ (C₂'.hom ▷ rest) ≫
        F₁' ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ C₁'.hom ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom =
      F₁ ◁ (α_ _ _ _).inv ≫ F₁ ◁ (C₂.hom ▷ rest) ≫ F₁ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫
        (α_ _ _ _).hom ≫ S ◁ (α_ _ _ _).inv ≫ S ◁ (DD.hom ▷ rest) ≫ S ◁ (α_ _ _ _).hom := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using swap_rest_of H rest

end WalkForms

end MonoidalBicategory

end Cattrace
